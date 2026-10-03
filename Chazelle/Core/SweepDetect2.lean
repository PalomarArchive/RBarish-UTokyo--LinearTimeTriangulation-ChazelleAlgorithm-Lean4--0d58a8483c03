module

public import Chazelle.Core.SweepDetect
public import Chazelle.Core.SweepQuery

/-!
# The sweep (WP-D), part 14: detection shots (decision rule, soundness and completeness)

Gap S3 of the design (§10.r).  The sweep shoots, in the model of a chain `C` (the chain `C₁`),
from a point `a` of the domain (an endpoint of a candidate chord of `S₂`) at the arcs of a region
of `S₁`.  A hit at `w = rayPt a σ τ` is **genuine** (`Genuine`) if the ray stays in the domain
before `w` and `w` is off the domain: then `w` is the first point of the walk hit from `a`.  The
RAM decides genuineness from the **arrival position** of the hit (`Arrival`: the walk position of
`w` whose left sector contains the ray arriving at `w`):

* **non-cut key** inside an arc of the shot region: accept (`genuine_of_arc`);
* **cut walk vertex**, no chord of `S₁` along the arriving ray: accept if the shot at the arcs of
  the region of the arc beginning at the vertex (the arriving ray turns counterclockwise from the
  next walk edge) or ending there (clockwise from the previous edge) hits first at `w`
  (`genuine_of_after`, `genuine_of_before`);
* **a chord `e` of `S₁` along the arriving ray**: accept iff `a ∈ e` (`genuine_of_chord`,
  `mem_chord_of_genuine`).

Completeness: a genuine hit is the first hit on any list of subarcs containing it
(`firstHit_of_genuine`); it has an arrival position (`arrival_exists`); if no chord lies along the
arriving ray, a cut key inside a walk edge is impossible (`not_cut_of_edge`), and at a cut walk
vertex the chords avoid the ray and one of the two turning conditions holds
(`vertex_cases_of_genuine`).
-/

namespace Chazelle.Core

@[expose] public section

open Set Filter Topology Metric
open Chazelle.Chain (SideAttach sideInArc sidePt sideLeft sideLeftOf sideCross freeIn regionsIn
  IsHChordIn)
open Chazelle.Visibility (rayPt rayPt_fst rayPt_snd hseg)
open Chazelle.Geometry (lerp point_ext)

namespace Sweep

/-- **A genuine hit**: the ray from `a` stays in the domain of `C` before the parameter `τ` and is
off the domain at `τ`. -/
def Genuine (C : Chain) (a : Point) (σ τ : ℝ) : Prop :=
  0 < τ ∧ (∀ s, 0 < s → s < τ → rayPt a σ s ∈ C.dom) ∧ rayPt a σ τ ∉ C.dom

/-- **An arrival position** of the ray in direction `σ` at the point `w`: a walk position of `w`
whose left sector contains the points just before `w` on the ray. -/
def Arrival (W : Polygon) (w : Point) (σ : ℝ) (p : ℕ) (t : ℝ) : Prop :=
  p < W.n ∧ 0 ≤ t ∧ t < 1 ∧ sidePt W p t = w ∧ sideLeft W p t (rayPt w (-σ) 1)

/-- A genuine hit is the first hit of the chain. -/
theorem genuine_iff (C : Chain) {a : Point} (ha : a.2 ≤ C.top.2) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    {τ : ℝ} : Genuine C a σ τ ↔ Merge.FreeAt C a σ ∧ C.hitParam a σ = τ := by
  constructor
  · rintro ⟨h0, hin, hout⟩
    have hfree : Merge.FreeAt C a σ := by
      filter_upwards [Ioo_mem_nhdsGT h0] with s hs
      exact hin s hs.1 hs.2
    refine ⟨hfree, ?_⟩
    obtain ⟨hT, hTD, hTdom⟩ := Merge.hit_of_freeAt C ha hσ hfree
    rcases lt_trichotomy (C.hitParam a σ) τ with h | h | h
    · exact absurd (hin _ hT h) hTD
    · exact h
    · exact absurd (hTdom τ h0 h) hout
  · rintro ⟨hfree, rfl⟩
    obtain ⟨hT, hTD, hTdom⟩ := Merge.hit_of_freeAt C ha hσ hfree
    exact ⟨hT, hTdom, hTD⟩

/-- The backward ray from `rayPt a σ τ` near `0` is the ray from `a` near `τ`. -/
theorem eventually_lt_of_back {a : Point} {σ τ : ℝ} {U : Set Point}
    (h : ∀ᶠ s in 𝓝[>] (0 : ℝ), rayPt (rayPt a σ τ) (-σ) s ∈ U) :
    ∀ᶠ s in 𝓝[<] τ, rayPt a σ s ∈ U := by
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 h
  have hu' : (0 : ℝ) < u := hu
  filter_upwards [Ioo_mem_nhdsLT (show τ - u < τ by linarith)] with s hs
  have := hsub (show τ - s ∈ Ioo (0 : ℝ) u from ⟨by linarith [hs.2], by linarith [hs.1]⟩)
  rw [Set.mem_setOf_eq, rayPt_back, show τ - (τ - s) = s by ring] at this
  exact this

section ChainModel

variable (C : Chain)

/-! ## Soundness -/

/-- **Soundness, region form**: a first hit on the arcs of `U` reached from inside `U` is
genuine. -/
theorem genuine_of_firstHit_region (hP : C.P.Simple) {Q : Polygon} {F : Set (Set Point)}
    (hFam : (chainModel C).ChordFamily Q F) {U : Set Point}
    (hU : U ∈ (chainModel C).regions F) {a : Point} (ha : a.2 ≤ C.top.2) {σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) (L : List (ℝ × ℝ))
    (hL : ∀ x y, (chainModel C).IsArc F U x y → (x, y) ∈ L) {τ : ℝ}
    (hhit : FirstHit (⋃ ab ∈ L, (chainModel C).arcSet ab.1 ab.2) a σ τ)
    (harr : ∀ᶠ s in 𝓝[<] τ, rayPt a σ s ∈ U) : Genuine C a σ τ := by
  have hU' : U ∈ regionsIn C.dom F := hU
  refine ⟨hhit.1, fun s h0 h1 => (Chazelle.Chain.regionsIn_subset hU'
    (ray_in_region_of_firstHit C hP hFam hU ha hσ L hL hhit harr s h0 h1)).1, ?_⟩
  have hw := hhit.2.1
  simp only [mem_iUnion] at hw
  obtain ⟨ab, -, hab⟩ := hw
  exact arcSet_subset_compl_dom C hP _ _ hab

/-- **Soundness at a non-cut key**: the arrival position lies inside an arc of the shot region. -/
theorem genuine_of_arc (hP : C.P.Simple) {Q : Polygon} {F : Set (Set Point)}
    (hFam : (chainModel C).ChordFamily Q F) {U : Set Point}
    (hU : U ∈ (chainModel C).regions F) {a : Point} (ha : a.2 ≤ C.top.2) {σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) (L : List (ℝ × ℝ))
    (hL : ∀ x y, (chainModel C).IsArc F U x y → (x, y) ∈ L) {τ : ℝ}
    (hhit : FirstHit (⋃ ab ∈ L, (chainModel C).arcSet ab.1 ab.2) a σ τ) {p : ℕ} {t : ℝ}
    (hA : Arrival (chainModel C).W (rayPt a σ τ) σ p t) {x y : ℝ}
    (harc : (chainModel C).IsArc F U x y) (hin : sideInArc x y (p + t)) : Genuine C a σ τ := by
  have hGM : GoodModel (chainModel C) := Or.inl ⟨C, hP, rfl⟩
  have hnσ : -σ = 1 ∨ -σ = -1 := by rcases hσ with rfl | rfl <;> norm_num
  obtain ⟨hp, ht, ht1, hpt, hsec⟩ := hA
  have h := ray_mem_region_of_arc hGM hFam hU hp ht ht1 harc hin hnσ (by rw [hpt]; exact hsec)
  rw [hpt] at h
  exact genuine_of_firstHit_region C hP hFam hU ha hσ L hL hhit (eventually_lt_of_back h)

/-- **Soundness at a cut walk vertex, arriving ray counterclockwise from the next walk edge**: the
shot at the arcs of the region of the arc beginning at the vertex hits first at `w`. -/
theorem genuine_of_after (hP : C.P.Simple) {Q : Polygon} {F : Set (Set Point)}
    (hFam : (chainModel C).ChordFamily Q F) {U : Set Point}
    (hU : U ∈ (chainModel C).regions F) {a : Point} (ha : a.2 ≤ C.top.2) {σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) (L : List (ℝ × ℝ))
    (hL : ∀ x y, (chainModel C).IsArc F U x y → (x, y) ∈ L) {τ : ℝ}
    (hhit : FirstHit (⋃ ab ∈ L, (chainModel C).arcSet ab.1 ab.2) a σ τ) {p : ℕ}
    (hA : Arrival (chainModel C).W (rayPt a σ τ) σ p 0) {b : ℝ}
    (harc : (chainModel C).IsArc F U (p + 0) b) {c : Set Point} (hc : c ∈ F)
    (hAc : SideAttach (chainModel C).W c p 0)
    (hnot : ∀ c ∈ F, SideAttach (chainModel C).W c p 0 →
      ∀ᶠ s in 𝓝[>] (0 : ℝ), rayPt (rayPt a σ τ) (-σ) s ∉ c)
    (hcross : 0 < sideCross ((chainModel C).W.vtx ((p + 1) % (chainModel C).W.n) -
      (chainModel C).W.vtx p) ((-σ, 0) : Point)) : Genuine C a σ τ := by
  have hGM : GoodModel (chainModel C) := Or.inl ⟨C, hP, rfl⟩
  have hnσ : -σ = 1 ∨ -σ = -1 := by rcases hσ with rfl | rfl <;> norm_num
  obtain ⟨hp, -, -, hpt, hsec⟩ := hA
  have h := ray_mem_region_after hGM hFam hU hp harc hc hAc hnσ (by rw [hpt]; exact hsec)
    (by rw [hpt]; exact hnot) hcross
  rw [hpt] at h
  exact genuine_of_firstHit_region C hP hFam hU ha hσ L hL hhit (eventually_lt_of_back h)

/-- **Soundness at a cut walk vertex, arriving ray clockwise from the previous walk edge**: the
shot at the arcs of the region of the arc ending at the vertex hits first at `w`. -/
theorem genuine_of_before (hP : C.P.Simple) {Q : Polygon} {F : Set (Set Point)}
    (hFam : (chainModel C).ChordFamily Q F) {U : Set Point}
    (hU : U ∈ (chainModel C).regions F) {a : Point} (ha : a.2 ≤ C.top.2) {σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) (L : List (ℝ × ℝ))
    (hL : ∀ x y, (chainModel C).IsArc F U x y → (x, y) ∈ L) {τ : ℝ}
    (hhit : FirstHit (⋃ ab ∈ L, (chainModel C).arcSet ab.1 ab.2) a σ τ) {p : ℕ} (hp1 : 1 ≤ p)
    (hA : Arrival (chainModel C).W (rayPt a σ τ) σ p 0) {x : ℝ}
    (harc : (chainModel C).IsArc F U x (p + 0)) {c : Set Point} (hc : c ∈ F)
    (hAc : SideAttach (chainModel C).W c p 0)
    (hnot : ∀ c ∈ F, SideAttach (chainModel C).W c p 0 →
      ∀ᶠ s in 𝓝[>] (0 : ℝ), rayPt (rayPt a σ τ) (-σ) s ∉ c)
    (hcross : 0 < sideCross ((-σ, 0) : Point) ((chainModel C).W.vtx
      ((p + (chainModel C).W.n - 1) % (chainModel C).W.n) - (chainModel C).W.vtx p)) :
    Genuine C a σ τ := by
  have hGM : GoodModel (chainModel C) := Or.inl ⟨C, hP, rfl⟩
  have hnσ : -σ = 1 ∨ -σ = -1 := by rcases hσ with rfl | rfl <;> norm_num
  obtain ⟨hp, -, -, hpt, hsec⟩ := hA
  have h := ray_mem_region_before hGM hFam hU hp hp1 harc hc hAc hnσ (by rw [hpt]; exact hsec)
    (by rw [hpt]; exact hnot) hcross
  rw [hpt] at h
  exact genuine_of_firstHit_region C hP hFam hU ha hσ L hL hhit (eventually_lt_of_back h)

/-- **Soundness along a chord**: if `a` (in the domain) and the hit point `w` (off the domain) lie
on one admissible chord, the hit is genuine. -/
theorem genuine_of_chord {e : Set Point} (he : e ∈ Merge.augChords C) {a : Point}
    (haD : a ∈ C.dom) (hae : a ∈ e) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {τ : ℝ} (hτ : 0 < τ)
    (hwe : rayPt a σ τ ∈ e) (hwD : rayPt a σ τ ∉ C.dom) : Genuine C a σ τ := by
  obtain ⟨y, l, r, hH, -, rfl, -, -⟩ := Merge.augChords_spec he
  obtain ⟨hay, hal, har⟩ := hae
  obtain ⟨hwy, hwl, hwr⟩ := hwe
  simp only [rayPt_fst, rayPt_snd] at hwy hwl hwr
  have hapt : a = ((a.1, y) : Point) := Prod.ext rfl hay
  have hal' : l < a.1 := by
    rcases hal.lt_or_eq with h | h
    · exact h
    · exfalso; apply hH.left_not; rw [h, ← hapt]; exact haD
  have har' : a.1 < r := by
    rcases har.lt_or_eq with h | h
    · exact h
    · exfalso; apply hH.right_not; rw [← h, ← hapt]; exact haD
  refine ⟨hτ, fun s h0 h1 => ?_, hwD⟩
  have e : rayPt a σ s = ((a.1 + σ * s, y) : Point) := by
    apply point_ext <;> simp [rayPt, hay]
  rw [e]
  apply hH.open_mem
  · rcases hσ with rfl | rfl <;> nlinarith
  · rcases hσ with rfl | rfl <;> nlinarith

/-! ## Completeness -/

/-- **A genuine hit is the first hit** on every set off the domain containing its point. -/
theorem firstHit_of_genuine {a : Point} {σ τ : ℝ} (hg : Genuine C a σ τ) {A : Set Point}
    (hA : A ⊆ C.domᶜ) (hw : rayPt a σ τ ∈ A) : FirstHit A a σ τ :=
  ⟨hg.1, hw, fun t' h1 h2 hm => hA hm (hg.2.1 t' h1 h2)⟩

/-- A genuine hit is the first hit on every union of subarcs containing its point. -/
theorem firstHit_arcs_of_genuine (hP : C.P.Simple) {a : Point} {σ τ : ℝ}
    (hg : Genuine C a σ τ) (L : List (ℝ × ℝ))
    (hw : rayPt a σ τ ∈ ⋃ ab ∈ L, (chainModel C).arcSet ab.1 ab.2) :
    FirstHit (⋃ ab ∈ L, (chainModel C).arcSet ab.1 ab.2) a σ τ := by
  refine firstHit_of_genuine C hg (fun x hx => ?_) hw
  simp only [mem_iUnion] at hx
  obtain ⟨ab, -, hab⟩ := hx
  exact arcSet_subset_compl_dom C hP _ _ hab

/-- **Completeness along a chord**: if the ray arriving at a genuine hit runs along an admissible
chord, the origin lies on that chord. -/
theorem mem_chord_of_genuine {e : Set Point} (he : e ∈ Merge.augChords C) {a : Point}
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {τ : ℝ} (hg : Genuine C a σ τ)
    (hev : ∀ᶠ s in 𝓝[>] (0 : ℝ), rayPt (rayPt a σ τ) (-σ) s ∈ e) : a ∈ e := by
  obtain ⟨y, l, r, hH, -, rfl, -, -⟩ := Merge.augChords_spec he
  obtain ⟨hτ, hin, hout⟩ := hg
  have hlr := hH.lt
  -- the points of the ray just before `w`
  have hpt : ∀ s, rayPt (rayPt a σ τ) (-σ) s = ((a.1 + σ * (τ - s), a.2) : Point) := by
    intro s; apply point_ext <;> simp [rayPt] <;> ring
  obtain ⟨s₁, hs₁, hs₁0⟩ := (hev.and self_mem_nhdsWithin).exists
  have hs₁0' : (0 : ℝ) < s₁ := hs₁0
  rw [hpt] at hs₁
  obtain ⟨hy, -, -⟩ := hs₁
  simp only at hy
  -- `w = (a.1 + σ τ, y)` is an end of the chord
  have hwend : ∀ ε > 0, ∃ s, 0 < s ∧ s < ε ∧ l ≤ a.1 + σ * (τ - s) ∧ a.1 + σ * (τ - s) ≤ r := by
    intro ε hε
    obtain ⟨s, hs, hs'⟩ := (hev.and (Ioo_mem_nhdsGT hε)).exists
    rw [hpt] at hs
    exact ⟨s, hs'.1, hs'.2, hs.2.1, hs.2.2⟩
  have hwpt : rayPt a σ τ = ((a.1 + σ * τ, y) : Point) := by
    apply point_ext <;> simp [rayPt, hy]
  have hapt : a = ((a.1, y) : Point) := Prod.ext rfl hy
  refine ⟨hy, ?_, ?_⟩ <;> rcases hσ with rfl | rfl
  · -- σ = 1: the hit is the right end `r`
    by_contra hal
    push Not at hal
    have hwr : a.1 + 1 * τ = r := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with h | h
      · have hwl : l < a.1 + 1 * τ := by
          obtain ⟨s, hs0, -, hsl, -⟩ := hwend 1 one_pos
          nlinarith
        exact hout (by rw [hwpt]; exact hH.open_mem _ hwl h)
      · obtain ⟨s, hs0, hsε, -, hsr⟩ := hwend (a.1 + 1 * τ - r) (by linarith)
        nlinarith
    have hq := hin (τ - (r - l)) (by linarith) (by linarith)
    apply hH.left_not
    have : rayPt a 1 (τ - (r - l)) = ((l, y) : Point) := by
      apply point_ext <;> simp [rayPt, hy] <;> linarith
    rw [← this]; exact hq
  · obtain ⟨s, hs0, hsε, hsl, -⟩ := hwend τ hτ
    nlinarith
  · obtain ⟨s, hs0, hsε, -, hsr⟩ := hwend τ hτ
    nlinarith
  · -- σ = -1: the hit is the left end `l`
    by_contra har
    push Not at har
    have hwl : a.1 + -1 * τ = l := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with h | h
      · obtain ⟨s, hs0, hsε, hsl, -⟩ := hwend (l - (a.1 + -1 * τ)) (by linarith)
        nlinarith
      · have hwr : a.1 + -1 * τ < r := by
          obtain ⟨s, hs0, -, -, hsr⟩ := hwend 1 one_pos
          nlinarith
        exact hout (by rw [hwpt]; exact hH.open_mem _ h hwr)
    have hq := hin (τ - (r - l)) (by linarith) (by linarith)
    apply hH.right_not
    have : rayPt a (-1) (τ - (r - l)) = ((r, y) : Point) := by
      apply point_ext <;> simp [rayPt, hy] <;> linarith
    rw [← this]; exact hq

/-- **A genuine hit has an arrival position.** -/
theorem arrival_exists (hP : C.P.Simple) {a : Point} (ha : a.2 ≤ C.top.2) {σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) {τ : ℝ} (hg : Genuine C a σ τ) :
    ∃ p t, Arrival (chainModel C).W (rayPt a σ τ) σ p t := by
  obtain ⟨hT, hdom, hwD⟩ := hg
  set T := τ
  set w := rayPt a σ T with hw
  have hback : ∀ s, rayPt w (-σ) s = rayPt a σ (T - s) := fun s => rayPt_back a σ T s
  have hzR : |a.2| < C.radius := by
    have := C.dom_subset_box (hdom (T / 2) (by linarith) (by linarith))
    simpa [rayPt] using this.2
  have he : w ∈ C.set ∨ (|w.1| = C.radius ∧ |w.2| < C.radius) := by
    rcases (Merge.not_mem_dom_iff C (p := w) (by simpa [hw] using ha)).1 hwD with h | h
    · right
      refine ⟨le_antisymm ?_ ?_, by simpa [hw] using hzR⟩
      · by_contra hgt
        push Not at hgt
        set ε := min (T / 2) ((|w.1| - C.radius) / 2) with hε
        have hε0 : 0 < ε := lt_min (by linarith) (by linarith)
        have hεT : ε < T := lt_of_le_of_lt (min_le_left _ _) (by linarith)
        have hbox := C.dom_subset_box (hdom (T - ε) (by linarith) (by linarith))
        have h1 : |(rayPt a σ (T - ε)).1| < C.radius := hbox.1
        have h2 : |w.1| ≤ |(rayPt a σ (T - ε)).1| + ε := by
          have e : w.1 = (rayPt a σ (T - ε)).1 + σ * ε := by simp [hw, rayPt]; ring
          rw [e]
          refine (abs_add_le _ _).trans ?_
          rcases hσ with rfl | rfl <;> simp [abs_of_pos hε0]
        have h3 : ε ≤ (|w.1| - C.radius) / 2 := min_le_right _ _
        linarith
      · by_contra hlt
        push Not at hlt
        exact h ⟨hlt, by simpa [hw] using hzR⟩
    · exact Or.inl h
  have hT2 : (0 : ℝ) < T / 2 := by linarith
  have hee : w ≠ rayPt w (-σ) (T / 2) := by
    intro h
    have := congrArg Prod.fst h
    simp only [rayPt_fst] at this
    rcases hσ with rfl | rfl <;> linarith
  have hopen : ∀ s ∈ Ioo (0 : ℝ) 1, lerp w (rayPt w (-σ) (T / 2)) s ∈ C.dom := by
    intro s hs
    have e : lerp w (rayPt w (-σ) (T / 2)) s = rayPt a σ (T - s * (T / 2)) := by
      apply point_ext <;> simp [lerp, rayPt, hw] <;> ring
    rw [e]
    exact hdom _ (by nlinarith [hs.2]) (by nlinarith [hs.1])
  obtain ⟨p, t, hp, ht, ht1, hpt, hl⟩ :=
    C.sideSees_chordEnd hP C.sideBeta hee (by simp [rayPt]) hopen he
  refine ⟨p, t, hp, ht, ht1, hpt, ?_⟩
  have hl' : sideLeft (chainModel C).W p t (rayPt (sidePt (chainModel C).W p t) (-σ) (T / 2)) := by
    rw [show sidePt (chainModel C).W p t = w from hpt]; exact hl
  have := (sideLeft_rayPt_iff _ p t (-σ) hT2 one_pos).1 hl'
  rw [show sidePt (chainModel C).W p t = w from hpt] at this
  exact this

/-! ## The arriving ray at a cut key -/

/-- A horizontal ray from `w` either starts along an admissible chord or eventually avoids it. -/
theorem ray_chord_dichotomy {e : Set Point} (he : e ∈ Merge.augChords C) (w : Point) {τ : ℝ}
    (hτ : τ = 1 ∨ τ = -1) :
    (∀ᶠ s in 𝓝[>] (0 : ℝ), rayPt w τ s ∈ e) ∨ (∀ᶠ s in 𝓝[>] (0 : ℝ), rayPt w τ s ∉ e) := by
  obtain ⟨y, l, r, hH, -, rfl, -, -⟩ := Merge.augChords_spec he
  have hlr := hH.lt
  by_cases hy : w.2 = y
  swap
  · right
    exact Filter.Eventually.of_forall fun s hs => hy (by simpa [rayPt] using hs.1)
  rcases hτ with rfl | rfl
  · by_cases h1 : w.1 < l
    · right
      filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < l - w.1 by linarith)] with s hs hm
      have := hm.2.1; simp [rayPt] at this; linarith [hs.2]
    · by_cases h2 : w.1 < r
      · left
        filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < r - w.1 by linarith)] with s hs
        refine ⟨by simp [rayPt, hy], ?_, ?_⟩ <;> simp [rayPt] <;> linarith [hs.1, hs.2]
      · right
        filter_upwards [self_mem_nhdsWithin] with s hs hm
        have := hm.2.2; simp [rayPt] at this
        have hs' : (0 : ℝ) < s := hs
        linarith
  · by_cases h1 : r < w.1
    · right
      filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < w.1 - r by linarith)] with s hs hm
      have := hm.2.2; simp [rayPt] at this; linarith [hs.2]
    · by_cases h2 : l < w.1
      · left
        filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < w.1 - l by linarith)] with s hs
        refine ⟨by simp [rayPt, hy], ?_, ?_⟩ <;> simp [rayPt] <;> linarith [hs.1, hs.2]
      · right
        filter_upwards [self_mem_nhdsWithin] with s hs hm
        have := hm.2.1; simp [rayPt] at this
        have hs' : (0 : ℝ) < s := hs
        linarith

/-- The determinant of a walk edge against a horizontal shift of one of its points. -/
theorem det_lerp_shift (u v : Point) (t α : ℝ) :
    det u v ((lerp u v t).1 + α, (lerp u v t).2) = -α * (v.2 - u.2) := by
  simp only [det, Geometry.lerp_fst, Geometry.lerp_snd]; ring

/-- **No cut inside a walk edge under an arriving ray off the chords**: at an arrival position
inside a walk edge, if no chord of the family lies along the arriving ray, the key is not a
cut (a chord attached inside an edge leaves it in the only horizontal direction of the left
half-plane, which is the direction of the arriving ray reversed). -/
theorem not_cut_of_edge (hP : C.P.Simple) {Q : Polygon} {F : Set (Set Point)}
    (hFam : (chainModel C).ChordFamily Q F) {w : Point} {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {p : ℕ}
    {t : ℝ} (hA : Arrival (chainModel C).W w σ p t) (ht0 : 0 < t)
    (hno : ∀ e ∈ F, ¬ ∀ᶠ s in 𝓝[>] (0 : ℝ), rayPt w (-σ) s ∈ e) :
    ¬ (chainModel C).IsCut F (p + t) := by
  have hM : WalkAx (chainModel C) := FactsChain.walkAx C hP
  obtain ⟨hp, -, ht1, hpt, hsec⟩ := hA
  rintro ⟨c, hcF, p', t', hAc, hkey⟩
  obtain ⟨hp', ht'0, ht'1, hc', r₀, hr₀, hnear⟩ := hAc
  obtain ⟨rfl, rfl⟩ := Chazelle.Chain.sideKey_inj ht0.le ht1 ht'0 ht'1 hkey
  have hcA : c ∈ Merge.augChords C := hFam.2.1 hcF
  obtain ⟨y, l, r, hH, -, hceq, -, -⟩ := Merge.augChords_spec hcA
  subst hceq
  rw [hpt] at hc' hnear
  obtain ⟨hwy, hwl, hwr⟩ := hc'
  have hwD : w ∉ C.dom := by
    rw [← hpt]; exact hM.trace p hp t ht0.le ht1.le
  have hne := hM.nd p hp
  set u := (chainModel C).W.vtx p with hu
  set v := (chainModel C).W.vtx ((p + 1) % (chainModel C).W.n) with hv
  have hwlerp : w = lerp u v t := hpt.symm
  have hedge : ∀ x, sideLeft (chainModel C).W p t x ↔ 0 < det u v x :=
    fun x => Chazelle.Chain.sideLeft_edge hne ⟨ht0, ht1⟩ x
  have hshift : ∀ α, det u v ((w.1 + α, w.2) : Point) = -α * (v.2 - u.2) := by
    intro α; rw [hwlerp]; exact det_lerp_shift u v t α
  -- the arriving ray reversed is in the left half-plane
  have h1 : 0 < σ * (v.2 - u.2) := by
    have := (hedge _).1 hsec
    have e : rayPt w (-σ) 1 = ((w.1 + -σ, w.2) : Point) := by
      apply point_ext <;> simp [rayPt]
    rw [e, hshift] at this; linarith
  have hlr := hH.lt
  set δ := min r₀ (r - l) / 2 with hδ
  have hδ0 : 0 < δ := by
    have : 0 < min r₀ (r - l) := lt_min hr₀ (by linarith)
    linarith
  have hδr : δ < r₀ := by have := min_le_left r₀ (r - l); linarith
  have hδl : δ < r - l := by have := min_le_right r₀ (r - l); linarith
  have hdist : ∀ α, |α| = δ → dist ((w.1 + α, w.2) : Point) w < r₀ := by
    intro α hα
    rw [Prod.dist_eq]
    simp only [sub_self, dist_self, Real.dist_eq, add_sub_cancel_left]
    rw [hα, max_eq_left hδ0.le]; exact hδr
  have hno' := fun e he => hno e he
  -- `w` is an end of the chord
  rcases hwl.lt_or_eq with hl | hl
  · rcases hwr.lt_or_eq with hr | hr
    · exact hwD (by rw [show w = ((w.1, y) : Point) from Prod.ext rfl hwy]; exact hH.open_mem _ hl hr)
    · -- `w` is the right end: the chord leaves it to the left
      have hx : sideLeft (chainModel C).W p t ((w.1 + -δ, w.2) : Point) :=
        hnear _ ⟨by simpa using hwy, by linarith, by linarith⟩
          (fun h => by have := congrArg Prod.fst h; simp at this; linarith)
          (hdist _ (by rw [abs_neg, abs_of_pos hδ0]))
      rw [hedge, hshift] at hx
      have hσ1 : σ = 1 := by
        rcases hσ with rfl | rfl
        · rfl
        · nlinarith
      subst hσ1
      apply hno' _ hcF
      filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < r - l by linarith)] with s hs
      refine ⟨by simp [rayPt, hwy], ?_, ?_⟩ <;> simp [rayPt] <;> linarith [hs.1, hs.2]
  · -- `w` is the left end: the chord leaves it to the right
    have hx : sideLeft (chainModel C).W p t ((w.1 + δ, w.2) : Point) :=
      hnear _ ⟨by simpa using hwy, by linarith, by linarith⟩
        (fun h => by have := congrArg Prod.fst h; simp at this; linarith)
        (hdist _ (abs_of_pos hδ0))
    rw [hedge, hshift] at hx
    have hσ1 : σ = -1 := by
      rcases hσ with rfl | rfl
      · nlinarith
      · rfl
    subst hσ1
    apply hno' _ hcF
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < r - l by linarith)] with s hs
    refine ⟨by simp [rayPt, hwy], ?_, ?_⟩ <;> simp [rayPt] <;> linarith [hs.1, hs.2]

/-- **The cases at a cut walk vertex**: at the arrival position `(p, 0)` of a genuine hit, if no
chord of the family lies along the arriving ray, the chords attached there avoid the ray (so the
soundness lemmas `genuine_of_after`, `genuine_of_before` apply), `p ≥ 1`, and the arriving ray
turns counterclockwise from the next walk edge or clockwise from the previous one. -/
theorem vertex_cases_of_genuine (hP : C.P.Simple) {Q : Polygon} {F : Set (Set Point)}
    (hFam : (chainModel C).ChordFamily Q F) {a : Point} {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {τ : ℝ}
    (hg : Genuine C a σ τ) {p : ℕ} (hA : Arrival (chainModel C).W (rayPt a σ τ) σ p 0)
    (hcut : (chainModel C).IsCut F ((p : ℝ) + 0))
    (hno : ∀ e ∈ F, ¬ ∀ᶠ s in 𝓝[>] (0 : ℝ), rayPt (rayPt a σ τ) (-σ) s ∈ e) :
    (∀ c ∈ F, SideAttach (chainModel C).W c p 0 →
      ∀ᶠ s in 𝓝[>] (0 : ℝ), rayPt (rayPt a σ τ) (-σ) s ∉ c) ∧ 1 ≤ p ∧
      (0 < sideCross ((chainModel C).W.vtx ((p + 1) % (chainModel C).W.n) -
          (chainModel C).W.vtx p) ((-σ, 0) : Point) ∨
        0 < sideCross ((-σ, 0) : Point) ((chainModel C).W.vtx
          ((p + (chainModel C).W.n - 1) % (chainModel C).W.n) - (chainModel C).W.vtx p)) := by
  have hM : WalkAx (chainModel C) := FactsChain.walkAx C hP
  have hF : F ⊆ (chainModel C).Adm := hFam.2.1
  have hfin : F.Finite := hFam.1
  have hnσ : -σ = 1 ∨ -σ = -1 := by rcases hσ with rfl | rfl <;> norm_num
  obtain ⟨hp, -, -, hpt, hsec⟩ := hA
  set w := rayPt a σ τ with hw
  have hnot : ∀ c ∈ F, ∀ᶠ s in 𝓝[>] (0 : ℝ), rayPt w (-σ) s ∉ c := by
    intro c hc
    rcases ray_chord_dichotomy C (hF hc) w hnσ with h | h
    · exact absurd h (hno c hc)
    · exact h
  -- `p ≥ 1`: the walk vertex `0` is the top of the slit, above every ray below the box top
  have hp1 : 1 ≤ p := by
    by_contra h0
    have hp0 : p = 0 := by omega
    subst hp0
    obtain ⟨hτ, hdom, -⟩ := hg
    have hzR : |a.2| < C.radius := by
      have := C.dom_subset_box (hdom (τ / 2) (by linarith) (by linarith))
      simpa [rayPt] using this.2
    have h0 : sidePt (chainModel C).W 0 0 = C.slitTop := by
      rw [Chazelle.Chain.sidePt_zero]; rfl
    have := congrArg Prod.snd (hpt.symm.trans h0)
    simp only [hw, rayPt_snd, Chain.slitTop] at this
    rw [this] at hzR
    have hR := C.radius_pos
    rw [abs_of_pos hR] at hzR
    exact lt_irrefl _ hzR
  refine ⟨fun c hc _ => hnot c hc, hp1, ?_⟩
  -- the arriving ray reversed lies in a region
  obtain ⟨r₀, hr₀, hsf⟩ := sector_free hM hF hfin hp le_rfl one_pos
  have hsec' : ∀ s > 0, sideLeft (chainModel C).W p 0 (rayPt w (-σ) s) := by
    intro s hs
    have h1 : sideLeft (chainModel C).W p 0 (rayPt (sidePt (chainModel C).W p 0) (-σ) 1) := by
      rw [hpt]; exact hsec
    have := (sideLeft_rayPt_iff _ p 0 (-σ) one_pos hs).1 h1
    rwa [hpt] at this
  have hall : ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ c ∈ F, rayPt w (-σ) s ∉ c :=
    (hfin.eventually_all).2 hnot
  obtain ⟨δ, hδ, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1
    (hall.and (Ioo_mem_nhdsGT hr₀))
  have hδ0 : (0 : ℝ) < δ := hδ
  have hfree : ∀ s ∈ Ioo (0 : ℝ) δ, rayPt w (-σ) s ∈ freeIn C.dom F := by
    intro s hs
    obtain ⟨hc, hs'⟩ := hsub hs
    have hball : rayPt w (-σ) s ∈ ball (sidePt (chainModel C).W p 0) r₀ := by
      rw [hpt, mem_ball, dist_rayPt _ hnσ hs.1.le]; exact hs'.2
    refine ⟨(hsf _ hball (hsec' s hs.1)).1, ?_⟩
    rintro ⟨c, hcF, hxc⟩
    exact hc c hcF hxc
  set z := rayPt w (-σ) (δ / 2) with hz
  have hzfree : z ∈ freeIn C.dom F := hfree _ ⟨by linarith, by linarith⟩
  set U := connectedComponentIn (freeIn C.dom F) z with hU
  have hUreg : U ∈ (chainModel C).regions F := Chazelle.Chain.mem_regionsIn hzfree
  have hconn : IsPreconnected ((fun s => rayPt w (-σ) s) '' Ioo (0 : ℝ) δ) :=
    isPreconnected_Ioo.image _ (by unfold rayPt; fun_prop)
  have hsubU : (fun s => rayPt w (-σ) s) '' Ioo (0 : ℝ) δ ⊆ U :=
    hconn.subset_connectedComponentIn ⟨δ / 2, ⟨by linarith, by linarith⟩, rfl⟩
      (by rintro _ ⟨s, hs, rfl⟩; exact hfree s hs)
  have happ : ∀ᶠ s in 𝓝[>] (0 : ℝ), rayPt (sidePt (chainModel C).W p 0) (-σ) s ∈ U := by
    filter_upwards [Ioo_mem_nhdsGT hδ0] with s hs
    rw [hpt]; exact hsubU ⟨s, hs, rfl⟩
  have hsecv : ∀ s > 0, sideLeft (chainModel C).W p 0
      (rayPt (sidePt (chainModel C).W p 0) (-σ) s) := by
    intro s hs; rw [hpt]; exact hsec' s hs
  exact ((approach_vertex hM hF hfin hUreg hp hp1 hnσ hsecv happ).2 hcut).1

end ChainModel

end Sweep

end

end Chazelle.Core
