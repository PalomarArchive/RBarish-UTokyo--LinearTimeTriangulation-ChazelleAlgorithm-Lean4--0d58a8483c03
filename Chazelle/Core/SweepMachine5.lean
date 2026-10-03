module

public import Chazelle.Core.SweepMachine4

/-!
# The sweep (WP-D), part 21: the abstract machine, the acceptance test of a detection shot

The RAM decides whether a hit of a detection shot (in the model of a chain `C`, at the arcs of the
window region `U`) is genuine by the test `Accept` of design §9.3, computed from the arrival
position `(p, t)` of the hit (primitive `arrivalPos`), the turning tests at a walk vertex
(`turnNext`, `turnPrev`), an abscissa test, and at most one more shot (at the arcs of the region
of the arc beginning or ending at the vertex).  `ArcList M F U L`: the list `L` of key pairs is the
list of the arcs of `U` (read from the region record).

* `accept_sound`: an accepted hit is genuine;
* `accept_complete`: a genuine hit whose arrival key lies in an arc of `U` (open, or its end), with
  the lists of the neighbouring regions available, is accepted.
-/

namespace Chazelle.Core

@[expose] public section

open Set Filter Topology Metric
open Chazelle.Chain (SideAttach sideInArc sidePt sideLeft sideCross freeIn regionsIn)
open Chazelle.Visibility (rayPt rayPt_fst rayPt_snd)
open Chazelle.Geometry (point_ext)
open WalkEmbed

namespace Sweep

/-- The list `L` of key pairs is exactly the list of the arcs of `U`. -/
def ArcList (M : Model) (F : Set (Set Point)) (U : Set Point) (L : List (ℝ × ℝ)) : Prop :=
  (∀ x y, M.IsArc F U x y → (x, y) ∈ L) ∧ ∀ ab ∈ L, M.IsArc F U ab.1 ab.2

/-- **The acceptance test of a detection hit** (design §9.3): `(p, t)` is the arrival position of
the hit at the parameter `τ` of the ray from `a` in direction `σ`, `U` the window region with arc
list `L`. -/
def Accept (C : Chain) (F : Set (Set Point)) (U : Set Point) (L : List (ℝ × ℝ)) (a : Point)
    (σ τ : ℝ) (p : ℕ) (t : ℝ) : Prop :=
  -- a chord of the family along the arriving ray, through the origin
  (∃ e ∈ F, SideAttach (chainModel C).W e p t ∧
      (∀ᶠ s in 𝓝[>] (0 : ℝ), rayPt (rayPt a σ τ) (-σ) s ∈ e) ∧ a ∈ e) ∨
  -- a non-cut key inside an arc of the window region, first hit on its arcs
  (FirstHit (⋃ ab ∈ L, (chainModel C).arcSet ab.1 ab.2) a σ τ ∧
    ∃ x y, (chainModel C).IsArc F U x y ∧ sideInArc x y (p + t)) ∨
  -- a cut walk vertex: the chords avoid the ray; first hit on the arcs of the region on the
  -- turning side
  (t = 0 ∧ ∃ c ∈ F, SideAttach (chainModel C).W c p 0 ∧
    (∀ c ∈ F, SideAttach (chainModel C).W c p 0 →
      ∀ᶠ s in 𝓝[>] (0 : ℝ), rayPt (rayPt a σ τ) (-σ) s ∉ c) ∧
    ((0 < sideCross ((chainModel C).W.vtx ((p + 1) % (chainModel C).W.n) -
          (chainModel C).W.vtx p) ((-σ, 0) : Point) ∧
        ∃ U' ∈ (chainModel C).regions F, ∃ L' b, ArcList (chainModel C) F U' L' ∧
          (chainModel C).IsArc F U' (p + 0) b ∧
          FirstHit (⋃ ab ∈ L', (chainModel C).arcSet ab.1 ab.2) a σ τ) ∨
      (0 < sideCross ((-σ, 0) : Point) ((chainModel C).W.vtx
          ((p + (chainModel C).W.n - 1) % (chainModel C).W.n) - (chainModel C).W.vtx p) ∧ 1 ≤ p ∧
        ∃ U' ∈ (chainModel C).regions F, ∃ L' x, ArcList (chainModel C) F U' L' ∧
          (chainModel C).IsArc F U' x (p + 0) ∧
          FirstHit (⋃ ab ∈ L', (chainModel C).arcSet ab.1 ab.2) a σ τ)))

section ChainModel

variable (C : Chain)

/-- **A chord along a ray leaving a walk position is attached there**: if the ray from the point of
the position `(p, t)` in direction `τ'` starts in the left sector and along an admissible chord,
the chord is attached at `(p, t)`. -/
theorem sideAttach_of_along (hP : C.P.Simple) {e : Set Point} (he : e ∈ Merge.augChords C)
    {p : ℕ} {t : ℝ} (hp : p < (chainModel C).W.n) (ht : 0 ≤ t) (ht1 : t < 1) {τ' : ℝ}
    (hτ' : τ' = 1 ∨ τ' = -1)
    (hsec : sideLeft (chainModel C).W p t (rayPt (sidePt (chainModel C).W p t) τ' 1))
    (hev : ∀ᶠ s in 𝓝[>] (0 : ℝ), rayPt (sidePt (chainModel C).W p t) τ' s ∈ e) :
    SideAttach (chainModel C).W e p t := by
  have hM : WalkAx (chainModel C) := FactsChain.walkAx C hP
  set z := sidePt (chainModel C).W p t with hz
  have hzD : z ∉ C.dom := hM.trace p hp t ht ht1.le
  have hsec' : ∀ s > 0, sideLeft (chainModel C).W p t (rayPt z τ' s) :=
    fun s hs => (sideLeft_rayPt_iff _ p t τ' one_pos hs).1 hsec
  obtain ⟨y, l, r, hH, -, rfl, -, -⟩ := Merge.augChords_spec he
  have hlr := hH.lt
  obtain ⟨s₁, hs₁, hs₁0⟩ := (hev.and self_mem_nhdsWithin).exists
  have hs₁0' : (0 : ℝ) < s₁ := hs₁0
  have hzy : z.2 = y := by simpa [rayPt] using hs₁.1
  have hzpt : ((z.1, y) : Point) = z := Prod.ext rfl hzy.symm
  refine ⟨hp, ht, ht1, ?_, 1, one_pos, fun x hx hxz _ => ?_⟩
  · rcases hτ' with rfl | rfl
    · have hzl : l ≤ z.1 := by
        by_contra h
        push Not at h
        obtain ⟨s, hs, hs'⟩ :=
          (hev.and (Ioo_mem_nhdsGT (show (0 : ℝ) < l - z.1 by linarith))).exists
        have := hs.2.1; simp [rayPt] at this; linarith [hs'.2]
      have hzr : z.1 ≤ r := by
        have := hs₁.2.2; simp [rayPt] at this; linarith
      exact ⟨hzy, hzl, hzr⟩
    · have hzr : z.1 ≤ r := by
        by_contra h
        push Not at h
        obtain ⟨s, hs, hs'⟩ :=
          (hev.and (Ioo_mem_nhdsGT (show (0 : ℝ) < z.1 - r by linarith))).exists
        have := hs.2.2; simp [rayPt] at this; linarith [hs'.2]
      have hzl : l ≤ z.1 := by
        have := hs₁.2.1; simp [rayPt] at this; linarith
      exact ⟨hzy, hzl, hzr⟩
  · obtain ⟨hxy, hxl, hxr⟩ := hx
    rcases hτ' with rfl | rfl
    · have hzl : z.1 = l := by
        have h1 : l ≤ z.1 := by
          by_contra h
          push Not at h
          obtain ⟨s, hs, hs'⟩ :=
            (hev.and (Ioo_mem_nhdsGT (show (0 : ℝ) < l - z.1 by linarith))).exists
          have := hs.2.1; simp [rayPt] at this; linarith [hs'.2]
        have h2 : z.1 < r := by
          have := hs₁.2.2; simp [rayPt] at this; linarith
        rcases h1.lt_or_eq with h | h
        · exact absurd (by rw [← hzpt]; exact hH.open_mem _ h h2) hzD
        · exact h.symm
      have hxl' : l < x.1 := by
        rcases hxl.lt_or_eq with h | h
        · exact h
        · exfalso; apply hxz; exact Prod.ext (by rw [← h, hzl]) (by rw [hxy, hzy])
      have e : x = rayPt z 1 (x.1 - l) :=
        point_ext (by simp [rayPt, hzl]) (by simp [rayPt, hxy, hzy])
      rw [e]; exact hsec' _ (by linarith)
    · have hzr : z.1 = r := by
        have h1 : z.1 ≤ r := by
          by_contra h
          push Not at h
          obtain ⟨s, hs, hs'⟩ :=
            (hev.and (Ioo_mem_nhdsGT (show (0 : ℝ) < z.1 - r by linarith))).exists
          have := hs.2.2; simp [rayPt] at this; linarith [hs'.2]
        have h2 : l < z.1 := by
          have := hs₁.2.1; simp [rayPt] at this; linarith
        rcases h1.lt_or_eq with h | h
        · exact absurd (by rw [← hzpt]; exact hH.open_mem _ h2 h) hzD
        · exact h
      have hxr' : x.1 < r := by
        rcases hxr.lt_or_eq with h | h
        · exact h
        · exfalso; apply hxz; exact Prod.ext (by rw [h, hzr]) (by rw [hxy, hzy])
      have e : x = rayPt z (-1) (r - x.1) :=
        point_ext (by simp [rayPt, hzr]) (by simp [rayPt, hxy, hzy])
      rw [e]; exact hsec' _ (by linarith)

/-- **An accepted hit is genuine.** -/
theorem accept_sound (hP : C.P.Simple) {Q : Polygon} {F : Set (Set Point)}
    (hFam : (chainModel C).ChordFamily Q F) {U : Set Point}
    (hU : U ∈ (chainModel C).regions F) {L : List (ℝ × ℝ)} (hL : ArcList (chainModel C) F U L)
    {a : Point} (ha : a.2 ≤ C.top.2) (haD : a ∈ C.dom) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {τ : ℝ}
    (hτ : 0 < τ) {p : ℕ} {t : ℝ} (hA : Arrival (chainModel C).W (rayPt a σ τ) σ p t)
    (hacc : Accept C F U L a σ τ p t) : Genuine C a σ τ := by
  have hM : WalkAx (chainModel C) := FactsChain.walkAx C hP
  rcases hacc with ⟨e, he, hAe, -, hae⟩ | ⟨hhit, x, y, harc, hin⟩ |
    ⟨rfl, c, hc, hAc, hnot, ⟨hcr, U', hU', L', b, hL', harc, hhit⟩ | ⟨hcr, hp1, U', hU', L', x, hL', harc, hhit⟩⟩
  · have hwe : rayPt a σ τ ∈ e := by rw [← hA.2.2.2.1]; exact hAe.2.2.2.1
    have hwD : rayPt a σ τ ∉ C.dom := by
      rw [← hA.2.2.2.1]; exact hM.trace p hA.1 t hA.2.1 hA.2.2.1.le
    exact genuine_of_chord C (hFam.2.1 he) haD hae hσ hτ hwe hwD
  · exact genuine_of_arc C hP hFam hU ha hσ L hL.1 hhit hA harc hin
  · exact genuine_of_after C hP hFam hU' ha hσ L' hL'.1 hhit hA harc hc hAc hnot hcr
  · exact genuine_of_before C hP hFam hU' ha hσ L' hL'.1 hhit hp1 hA harc hc hAc hnot hcr

/-- **A genuine hit in the window is accepted**: the hit is genuine, `(p, t)` is its arrival
position, and its key is inside an arc of the window region `U` or is the end of an arc of `U`;
the arc lists of all regions are available (`Lof`). -/
theorem accept_complete (hP : C.P.Simple) {Q : Polygon} {F : Set (Set Point)}
    (hFam : (chainModel C).ChordFamily Q F) {U : Set Point} {L : List (ℝ × ℝ)}
    (hL : ArcList (chainModel C) F U L) (Lof : Set Point → List (ℝ × ℝ))
    (hLof : ∀ U' ∈ (chainModel C).regions F, ArcList (chainModel C) F U' (Lof U'))
    {a : Point} {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {τ : ℝ}
    (hg : Genuine C a σ τ) {p : ℕ} {t : ℝ}
    (hA : Arrival (chainModel C).W (rayPt a σ τ) σ p t) {x y : ℝ}
    (harc : (chainModel C).IsArc F U x y)
    (hin : sideInArc x y (p + t) ∨ ((p : ℝ) + t = y ∧ F.Nonempty)) :
    Accept C F U L a σ τ p t := by
  have hM : WalkAx (chainModel C) := FactsChain.walkAx C hP
  have hF : F ⊆ (chainModel C).Adm := hFam.2.1
  have hfin : F.Finite := hFam.1
  obtain ⟨hp, ht0, ht1, hpt, hsec⟩ := hA
  have hA' : Arrival (chainModel C).W (rayPt a σ τ) σ p t := ⟨hp, ht0, ht1, hpt, hsec⟩
  have hnσ : -σ = 1 ∨ -σ = -1 := by rcases hσ with rfl | rfl <;> norm_num
  -- the hit point is on the arcs of every region having an arc containing or ending at its key
  have hmemL : ∀ (L' : List (ℝ × ℝ)) (x' y' : ℝ), (x', y') ∈ L' →
      (sideInArc x' y' (p + t) ∨ (p : ℝ) + t = x' ∨ (p : ℝ) + t = y') →
      rayPt a σ τ ∈ ⋃ ab ∈ L', (chainModel C).arcSet ab.1 ab.2 := by
    intro L' x' y' hmem h
    simp only [mem_iUnion]
    exact ⟨(x', y'), hmem, by rw [← hpt]; exact mem_arcSet_of_key hp ht0 ht1.le h⟩
  by_cases hch : ∃ e ∈ F, ∀ᶠ s in 𝓝[>] (0 : ℝ), rayPt (rayPt a σ τ) (-σ) s ∈ e
  · -- a chord along the arriving ray: it is attached at the arrival position, and contains `a`
    obtain ⟨e, he, hev⟩ := hch
    left
    refine ⟨e, he, sideAttach_of_along C hP (hF he) hp ht0 ht1 hnσ (by rw [hpt]; exact hsec)
      (by rw [hpt]; exact hev), hev, mem_chord_of_genuine C (hF he) hσ hg hev⟩
  · have hno : ∀ e ∈ F, ¬ ∀ᶠ s in 𝓝[>] (0 : ℝ), rayPt (rayPt a σ τ) (-σ) s ∈ e :=
      fun e he h => hch ⟨e, he, h⟩
    by_cases hcut : (chainModel C).IsCut F (p + t)
    · right; right
      rcases ht0.lt_or_eq with ht0' | ht0'
      · exact absurd hcut (not_cut_of_edge C hP hFam hσ hA' ht0' hno)
      · subst ht0'
        obtain ⟨hnot, hp1, hcr⟩ := vertex_cases_of_genuine C hP hFam hσ hg hA' hcut hno
        obtain ⟨c, hc, p', t', hAc, hkey⟩ := hcut
        obtain ⟨rfl, rfl⟩ := Chazelle.Chain.sideKey_inj le_rfl one_pos hAc.2.1 hAc.2.2.1 hkey
        obtain ⟨U₁, V₁, l₁, r₁, hU₁, hV₁, -, harcU, harcV, -⟩ := hM.attach_face hF hfin hc hAc
        refine ⟨rfl, c, hc, hAc, hnot, ?_⟩
        rcases hcr with hcr | hcr
        · left
          refine ⟨hcr, U₁, hU₁, Lof U₁, r₁, hLof U₁ hU₁, harcU, ?_⟩
          exact firstHit_arcs_of_genuine C hP hg _
            (hmemL _ _ _ ((hLof U₁ hU₁).1 _ _ harcU) (Or.inr (Or.inl rfl)))
        · right
          refine ⟨hcr, hp1, V₁, hV₁, Lof V₁, l₁, hLof V₁ hV₁, harcV, ?_⟩
          exact firstHit_arcs_of_genuine C hP hg _
            (hmemL _ _ _ ((hLof V₁ hV₁).1 _ _ harcV) (Or.inr (Or.inr rfl)))
    · right; left
      have hin' : sideInArc x y (p + t) := by
        rcases hin with h | ⟨h, hne⟩
        · exact h
        · exact absurd (by rw [h]; exact (WalkAx.arc_cuts hne harc).2.1) hcut
      exact ⟨firstHit_arcs_of_genuine C hP hg _ (hmemL L x y (hL.1 x y harc) (Or.inl hin')),
        x, y, harc, hin'⟩

end ChainModel

end Sweep

end

end Chazelle.Core
