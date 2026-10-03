module

public import Chazelle.Core.SweepEvent
public import Chazelle.Core.FactsTie

/-!
# The sweep (WP-D), part 8: chains of chords (lemma (E) without uniqueness)

At a walk vertex two chords of an admissible family can be attached at one position (a *tie*,
`FactsTie`): one goes east, one goes west, and one region lies on the same side of both (the
*middle* region, which faces no walk position near the vertex).  A region of `F₂⁺` above a fused
chord can therefore be a middle region at the `C₂` end of that chord, and its label must be found
further along the chain of collinear chords through the tie.

* `SideOf`: the region containing the points just on one side (`ρ = 1`: above, `ρ = -1`: below)
  of every point of a chord in the domain.
* `off_step`, `chord_bound`: the arithmetic of offsets behind the planarity argument: the
  positions facing a region on one side of a chord lie beyond the chord in walk order.
* `local_step`: at a position of the right stretch, the side of a fused chord is faced (and then
  carries a label), or the position is a tie whose other chord continues the chain.
* `half_walk`: walking along the chain in one direction gives a label or a bound.
* `label_side_gen` (**lemma (E)**): the labels of the region on the side `ρ` of a fused chord
  `e ⊆ c ∈ S₂` attached in the right stretch are the region on the side `ρ` of `c`.
-/

namespace Chazelle.Core

@[expose] public section

open Set Filter Topology Metric
open Chazelle.Chain (SideAttach sideInArc sidePt sidePrev sideNext sideLeft freeIn regionsIn
  sideKey_inj)
open Chazelle.Visibility (rayPt rayPt_fst rayPt_snd)
open Chazelle.Jordan (offset)
open Chazelle.Geometry (lerp)
open WalkEmbed

namespace Sweep

/-! ## Sides of a chord -/

/-- `U` contains the points just on the side `ρ` (`1`: above, `-1`: below) of every point of the
chord `c` in the domain. -/
def SideOf (M : Model) (ρ : ℝ) (c U : Set Point) : Prop :=
  ∀ z ∈ c, z ∈ M.D → ∀ᶠ δ in 𝓝[>] (0 : ℝ), ((z.1, z.2 + ρ * δ) : Point) ∈ U

theorem sideOf_one_iff {M : Model} {c U : Set Point} : SideOf M 1 c U ↔ M.AboveOf c U := by
  unfold SideOf Model.AboveOf; simp

theorem sideOf_neg_one_iff {M : Model} {c U : Set Point} :
    SideOf M (-1) c U ↔ M.BelowOf c U := by
  unfold SideOf Model.BelowOf; simp [sub_eq_add_neg]

/-- Two regions on the same side of a chord (with a point in the domain) are equal. -/
theorem sideOf_eq {M : Model} {F : Set (Set Point)} {ρ : ℝ} {c U U' : Set Point}
    (hU : U ∈ M.regions F) (hU' : U' ∈ M.regions F) (h : SideOf M ρ c U) (h' : SideOf M ρ c U')
    {z : Point} (hz : z ∈ c) (hzD : z ∈ M.D) : U = U' :=
  region_eq_of_side hU hU' (h z hz hzD) (h' z hz hzD)

/-- A region on the side `ρ` of a horizontal chord contains the points just left of the chord
directed so that `ρ` is on its left. -/
theorem left_of_side {M : Model} {ρ : ℝ} (hρ : ρ = 1 ∨ ρ = -1) {c U : Set Point}
    (h : SideOf M ρ c U) {a b : Point} (hab : a.2 = b.2) (hmid : lerp a b (1 / 2) ∈ c)
    (hmidD : lerp a b (1 / 2) ∈ M.D) (hpos : 0 < ρ * (b.1 - a.1)) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), offset a b (1 / 2) δ ∈ U := by
  have hρρ : ρ * ρ = 1 := by rcases hρ with rfl | rfl <;> norm_num
  refine (eventually_mul_pos (h _ hmid hmidD) hpos).mono fun δ hδ => ?_
  rw [offset_mid_ab hab]
  convert hδ using 3
  linear_combination (-(δ * (b.1 - a.1))) * hρρ

/-! ## Offsets along a chain -/

/-- Offsets of a key outside a closed cyclic arc. -/
theorem off_not_arc {n g a b x : ℝ} (hg : 0 ≤ g) (hgn : g < n) (ha0 : 0 ≤ a) (han : a < n)
    (hb0 : 0 ≤ b) (hbn : b < n) (hx0 : 0 ≤ x) (hxn : x < n) (hab : a ≠ b) (hxa : x ≠ a)
    (hxb : x ≠ b) (h : ¬ sideInArc a b x) :
    (off n g a < off n g b → off n g x < off n g a ∨ off n g b < off n g x) ∧
    (off n g b < off n g a → off n g b < off n g x ∧ off n g x < off n g a) := by
  have hne : ∀ {u w : ℝ}, 0 ≤ u → u < n → 0 ≤ w → w < n → u ≠ w → off n g u ≠ off n g w :=
    fun hu hun hw hwn huw h => huw (off_inj hg hgn hu hun hw hwn h)
  refine ⟨fun hlt => ?_, fun hlt => ?_⟩
  · rw [sideInArc_iff_off hg hgn ha0 han hb0 hbn hx0 hxn hlt] at h
    push Not at h
    have h1 := hne hx0 hxn ha0 han hxa
    have h2 := hne hx0 hxn hb0 hbn hxb
    by_contra hc
    push Not at hc
    exact h2 (le_antisymm hc.2 (h (lt_of_le_of_ne hc.1 (Ne.symm h1))))
  · rw [Chazelle.Chain.sideInArc_swap hab hxa hxb, not_not,
      sideInArc_iff_off hg hgn hb0 hbn ha0 han hx0 hxn hlt] at h
    exact h

/-- **One step along a chain** (arithmetic).  With `θ = 1`, the key `x` is outside the closed
arc from the far end `F` to the near end `N`; with `θ = -1`, outside the arc from `N` to `F`.
If `x` is in the stretch `(0, L)`, the near end is in the stretch and `x` is beyond the far end
(or the far end is outside the stretch), then `x` is beyond the near end. -/
theorem off_step {L oF oN ox θ : ℝ} (hθ : θ = 1 ∨ θ = -1)
    (h1 : θ = 1 → (oF < oN → ox < oF ∨ oN < ox) ∧ (oN < oF → oN < ox ∧ ox < oF))
    (h2 : θ = -1 → (oN < oF → ox < oN ∨ oF < ox) ∧ (oF < oN → oF < ox ∧ ox < oN))
    (hNF : oN ≠ oF) (hx0 : 0 < ox) (hxL : ox < L) (hN0 : 0 < oN) (hNL : oN < L)
    (hpre : 0 < θ * (ox - oF) ∨ L ≤ oF ∨ oF ≤ 0) : 0 < θ * (ox - oN) := by
  rcases hθ with rfl | rfl
  · obtain ⟨h1a, h1b⟩ := h1 rfl
    rcases lt_or_gt_of_ne hNF with h | h
    · have := h1b h
      rcases hpre with hp | hp | hp <;> nlinarith
    · rcases h1a h with h' | h'
      · rcases hpre with hp | hp | hp <;> nlinarith
      · linarith
  · obtain ⟨h2a, h2b⟩ := h2 rfl
    rcases lt_or_gt_of_ne hNF with h | h
    · rcases h2a h with h' | h'
      · linarith
      · rcases hpre with hp | hp | hp <;> nlinarith
    · have := h2b h
      rcases hpre with hp | hp | hp <;> nlinarith

/-! ## Faced sides and middle regions at an attachment -/

/-- The faced side of a chord at an attachment: if the chord goes in direction `dir` from the
point of the position, the side `-dir` is faced just after and the side `dir` just before. -/
def FacedSide (M : Model) (p : ℕ) (t ρ dir : ℝ) (U : Set Point) : Prop :=
  (ρ * dir = -1 → AfterFaces M p t U) ∧ (ρ * dir = 1 → BeforeFaces M p t U)

/-- A point of an attached admissible chord in the domain. -/
theorem exists_mem_dom {M : Model} (hM : WalkAx M) {c : Set Point} (hc : c ∈ M.Adm) {p : ℕ}
    {t : ℝ} (hA : SideAttach M.W c p t) : ∃ z ∈ c, z ∈ M.D := by
  obtain ⟨e, -, -, hce, hopen, -⟩ := hM.attach_other_end hc hA
  refine ⟨lerp (sidePt M.W p t) e (1 / 2), ?_, hopen _ ⟨by norm_num, by norm_num⟩⟩
  rw [hce]
  exact Geometry.lerp_mem_segment _ _ (by norm_num) (by norm_num)

/-- An attached admissible chord is not vertical: it does not lie on both sides of the point of
its attachment. -/
theorem dir_not_both {M : Model} (hM : WalkAx M) {c : Set Point} (hc : c ∈ M.Adm) {p : ℕ}
    {t : ℝ} (hA : SideAttach M.W c p t) (h1 : ∀ z ∈ c, (sidePt M.W p t).1 ≤ z.1)
    (h2 : ∀ z ∈ c, z.1 ≤ (sidePt M.W p t).1) : False := by
  obtain ⟨w, hwne, hwy, hce, -⟩ := hM.attach_other_end hc hA
  have hw : w ∈ c := by rw [hce]; exact Geometry.right_mem_segment _ _
  exact hwne (Geometry.point_ext (le_antisymm (h2 w hw) (h1 w hw)) hwy)

/-- **The regions at an attachment.**  For a chord `e` of a chord family of a good model,
attached at `(p, t)` and going in direction `dir` from its point, and the region `U` on its side
`ρ`:
* if no other chord of the family is attached there, `U` is faced on the side given by
  `FacedSide`;
* if another chord `e'` is attached there (a tie: `t = 0`), then according to the direction of the
  leaving walk edge either `U` is faced as above, or `U` is the middle region, on the same side of
  `e'` (above both chords when the leaving edge goes down, below both when it goes up). -/
theorem faced_or_middle {M : Model} {Q : Polygon} {F : Set (Set Point)} (hGM : GoodModel M)
    (hFam : M.ChordFamily Q F) {e : Set Point} (he : e ∈ F) {p : ℕ} {t : ℝ}
    (hA : SideAttach M.W e p t) {ρ : ℝ} (hρ : ρ = 1 ∨ ρ = -1) {U : Set Point}
    (hU : U ∈ M.regions F) (hS : SideOf M ρ e U) {dir : ℝ}
    (hdir : (dir = 1 ∧ ∀ z ∈ e, (sidePt M.W p t).1 ≤ z.1) ∨
      (dir = -1 ∧ ∀ z ∈ e, z.1 ≤ (sidePt M.W p t).1)) :
    ((∀ e' ∈ F, SideAttach M.W e' p t → e' = e) → FacedSide M p t ρ dir U) ∧
    (∀ e' ∈ F, e' ≠ e → SideAttach M.W e' p t → t = 0 ∧ (M.wb p).2 ≠ (M.wa p).2 ∧
      ((M.wb p).2 < (M.wa p).2 → (ρ = 1 → SideOf M ρ e' U) ∧ (ρ = -1 → FacedSide M p t ρ dir U)) ∧
      ((M.wa p).2 < (M.wb p).2 → (ρ = -1 → SideOf M ρ e' U) ∧ (ρ = 1 → FacedSide M p t ρ dir U))) := by
  have hM := walkAx_of_goodModel hGM
  have hF : F ⊆ M.Adm := hFam.2.1
  have hfin : F.Finite := hFam.1
  obtain ⟨z₀, hz₀, hz₀D⟩ := exists_mem_dom hM (hF he) hA
  have hn0 : 0 < M.W.n := by have := hA.1; omega
  refine ⟨fun huniq => ?_, fun e' he' hne hA' => ?_⟩
  · -- a unique attachment: `UpSideSpec`
    obtain ⟨U', V', hU', hV', -, ⟨δ, hδ, hfac⟩, hleft, hright⟩ :=
      upSide M Q F hGM hFam e he p t hA huniq
    have hpt : Geometry.lerp (M.wa p) (M.wb p) t = sidePt M.W p t := rfl
    rw [hpt] at hleft hright
    have hafter : AfterFaces M p t U' := ⟨δ, hδ, fun s h0 h1 h2 =>
      (hfac p (t + s) hA.1 (by linarith [hA.2.1]) h2).1 (Or.inl ⟨by push_cast; linarith,
        by push_cast; linarith⟩)⟩
    have hbefore : BeforeFaces M p t V' := by
      refine ⟨min δ 1, lt_min hδ one_pos, fun ht s h0 h1 h2 => ?_, fun ht s h0 h1 => ?_⟩
      · have h1' : s < δ := lt_of_lt_of_le h1 (min_le_left _ _)
        exact (hfac p (t - s) hA.1 (by linarith) (by linarith [hA.2.2.1])).2
          (Or.inl ⟨by push_cast; linarith, by push_cast; linarith⟩)
      subst ht
      have h1' : s < δ := lt_of_lt_of_le h1 (min_le_left _ _)
      have h1'' : s < 1 := lt_of_lt_of_le h1 (min_le_right _ _)
      have hs1 : 1 - s < 1 := by linarith
      refine (hfac _ (1 - s) (Nat.mod_lt _ hn0) (by linarith) hs1).2 ?_
      rcases Nat.eq_zero_or_pos p with hp0 | hp0
      · subst hp0
        right
        rw [show (0 + M.W.n - 1) % M.W.n = M.W.n - 1 by
          rw [Nat.mod_eq_of_lt (show 0 + M.W.n - 1 < M.W.n by omega)]; omega,
          Nat.cast_sub (by omega)]
        push_cast
        constructor <;> linarith
      · left
        rw [prev_mod hA.1 hp0, Nat.cast_sub (by omega)]
        push_cast
        constructor <;> linarith
    rcases hdir with ⟨rfl, hd⟩ | ⟨rfl, hd⟩
    · obtain ⟨hb, ha⟩ := hleft hd
      refine ⟨fun h => ?_, fun h => ?_⟩
      · have hρ' : ρ = -1 := by linarith
        subst hρ'
        rw [sideOf_eq hU hU' hS (sideOf_neg_one_iff.2 hb) hz₀ hz₀D]; exact hafter
      · have hρ' : ρ = 1 := by linarith
        subst hρ'
        rw [sideOf_eq hU hV' hS (sideOf_one_iff.2 ha) hz₀ hz₀D]; exact hbefore
    · obtain ⟨ha, hb⟩ := hright hd
      refine ⟨fun h => ?_, fun h => ?_⟩
      · have hρ' : ρ = 1 := by linarith
        subst hρ'
        rw [sideOf_eq hU hU' hS (sideOf_one_iff.2 ha) hz₀ hz₀D]; exact hafter
      · have hρ' : ρ = -1 := by linarith
        subst hρ'
        rw [sideOf_eq hU hV' hS (sideOf_neg_one_iff.2 hb) hz₀ hz₀D]; exact hbefore
  · -- a tie
    have hne' : e ≠ e' := Ne.symm hne
    have hnot2 : ∀ {c : Set Point}, c ∈ F → SideAttach M.W c p t →
        (∀ z ∈ c, (sidePt M.W p t).1 ≤ z.1) → (∀ z ∈ c, z.1 ≤ (sidePt M.W p t).1) → False :=
      fun hc hAc h1 h2 => dir_not_both hM (hF hc) hAc h1 h2
    obtain ⟨ce, cw, hce, hcw, hAe, hAw, hE, hW, hrole⟩ : ∃ ce cw, ce ∈ F ∧ cw ∈ F ∧
        SideAttach M.W ce p t ∧ SideAttach M.W cw p t ∧
        (∀ z ∈ ce, (sidePt M.W p t).1 ≤ z.1) ∧ (∀ z ∈ cw, z.1 ≤ (sidePt M.W p t).1) ∧
        ((dir = 1 ∧ ce = e ∧ cw = e') ∨ (dir = -1 ∧ cw = e ∧ ce = e')) := by
      rcases hM.tie_pair hF he he' hne' hA hA' with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · refine ⟨e, e', he, he', hA, hA', h1, h2, Or.inl ⟨?_, rfl, rfl⟩⟩
        rcases hdir with ⟨h, -⟩ | ⟨-, h⟩
        · exact h
        · exact (hnot2 he hA h1 h).elim
      · refine ⟨e', e, he', he, hA', hA, h2, h1, Or.inr ⟨?_, rfl, rfl⟩⟩
        rcases hdir with ⟨-, h⟩ | ⟨h, -⟩
        · exact (hnot2 he hA h h1).elim
        · exact h
    obtain ⟨ht0, hhor, -⟩ := hM.tie_shape hF hce hcw hAe hAw hE hW
    refine ⟨ht0, hhor, fun hdown => ?_, fun hup => ?_⟩
    · obtain ⟨-, U₁, V₁, R, hU₁, hV₁, hR, hbU, hbV, haRe, haRw, ⟨δ₁, hδ₁, hf₁⟩,
        ⟨δ₂, hδ₂, hf₂⟩, -⟩ := hM.tie_down hF hfin hce hcw hAe hAw hE hW hdown
      subst ht0
      refine ⟨fun hρ1 => ?_, fun hρ1 => ?_⟩
      · subst hρ1
        have hUR : U = R := by
          rcases hrole with ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩
          · exact sideOf_eq hU hR hS (sideOf_one_iff.2 haRe) hz₀ hz₀D
          · exact sideOf_eq hU hR hS (sideOf_one_iff.2 haRw) hz₀ hz₀D
        rw [hUR]
        rcases hrole with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩
        · exact sideOf_one_iff.2 haRw
        · exact sideOf_one_iff.2 haRe
      · subst hρ1
        rcases hrole with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩
        · refine ⟨fun _ => ?_, fun h => by norm_num at h⟩
          rw [sideOf_eq hU hU₁ hS (sideOf_neg_one_iff.2 hbU) hz₀ hz₀D]
          exact ⟨δ₁, hδ₁, fun s h0 h1 _ => by rw [zero_add]; exact hf₁ s h0 h1⟩
        · refine ⟨fun h => by norm_num at h, fun _ => ?_⟩
          rw [sideOf_eq hU hV₁ hS (sideOf_neg_one_iff.2 hbV) hz₀ hz₀D]
          exact ⟨δ₂, hδ₂, fun h => absurd h (lt_irrefl 0), fun _ s h0 h1 =>
            hf₂ (1 - s) (by linarith) (by linarith)⟩
    · obtain ⟨-, U₁, V₁, R, hU₁, hV₁, hR, haU, haV, hbRe, hbRw, ⟨δ₁, hδ₁, hf₁⟩,
        ⟨δ₂, hδ₂, hf₂⟩, -⟩ := hM.tie_up hF hfin hce hcw hAe hAw hE hW hup
      subst ht0
      refine ⟨fun hρ1 => ?_, fun hρ1 => ?_⟩
      · subst hρ1
        have hUR : U = R := by
          rcases hrole with ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩
          · exact sideOf_eq hU hR hS (sideOf_neg_one_iff.2 hbRe) hz₀ hz₀D
          · exact sideOf_eq hU hR hS (sideOf_neg_one_iff.2 hbRw) hz₀ hz₀D
        rw [hUR]
        rcases hrole with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩
        · exact sideOf_neg_one_iff.2 hbRw
        · exact sideOf_neg_one_iff.2 hbRe
      · subst hρ1
        rcases hrole with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩
        · refine ⟨fun h => by norm_num at h, fun _ => ?_⟩
          rw [sideOf_eq hU hV₁ hS (sideOf_one_iff.2 haV) hz₀ hz₀D]
          exact ⟨δ₂, hδ₂, fun h => absurd h (lt_irrefl 0), fun _ s h0 h1 =>
            hf₂ (1 - s) (by linarith) (by linarith)⟩
        · refine ⟨fun _ => ?_, fun h => by norm_num at h⟩
          rw [sideOf_eq hU hU₁ hS (sideOf_one_iff.2 haU) hz₀ hz₀D]
          exact ⟨δ₁, hδ₁, fun s h0 h1 _ => by rw [zero_add]; exact hf₁ s h0 h1⟩

/-! ## Bounds along a chain -/

/-- The positions inside walk edges, not cuts, facing `G`, with offset (from `g`) in `(0, L)`, lie
beyond the offset `o` in the direction `θ`. -/
def Bound (M : Model) (F : Set (Set Point)) (G : Set Point) (g L θ o : ℝ) : Prop :=
  ∀ (p : ℕ) (t : ℝ), p < M.W.n → t ∈ Ioo (0 : ℝ) 1 → ¬ M.IsCut F (p + t) → M.Faces p t G →
    0 < off M.W.n g (p + t) → off M.W.n g (p + t) < L → 0 < θ * (off M.W.n g (p + t) - o)

/-- **The bound across one chord.**  Let `f ∈ F` be attached at a near position `N` and a far
position `Fr` (distinct points), `G` on its side `ρ`, oriented by `θ` (`G` is on the left of `f`
directed from `Fr` to `N` if `θ = 1`, from `N` to `Fr` if `θ = -1`).  If the near offset is in
`(0, L)` and every position facing `G` is beyond the far offset (or the far offset is outside
`(0, L)`), then every position facing `G` is beyond the near offset. -/
theorem chord_bound {M : Model} (hM : WalkAx M) {F : Set (Set Point)} (hF : F ⊆ M.Adm)
    {f : Set Point} (hf : f ∈ F) {pn pf : ℕ} {tn tf : ℝ} (hN : SideAttach M.W f pn tn)
    (hFr : SideAttach M.W f pf tf) (hNF : sidePt M.W pn tn ≠ sidePt M.W pf tf) {ρ : ℝ}
    (hρ : ρ = 1 ∨ ρ = -1) {G : Set Point} (hG : G ∈ M.regions F) (hS : SideOf M ρ f G)
    {θ : ℝ} (hθ : θ = 1 ∨ θ = -1)
    (hori : 0 < θ * ρ * ((sidePt M.W pn tn).1 - (sidePt M.W pf tf).1)) {g L : ℝ}
    (hg0 : 0 ≤ g) (hgn : g < M.W.n) (hN0 : 0 < off M.W.n g (pn + tn))
    (hNL : off M.W.n g (pn + tn) < L)
    (hpre : ∀ (p : ℕ) (t : ℝ), p < M.W.n → t ∈ Ioo (0 : ℝ) 1 → ¬ M.IsCut F (p + t) →
      M.Faces p t G → 0 < off M.W.n g (p + t) → off M.W.n g (p + t) < L →
      0 < θ * (off M.W.n g (p + t) - off M.W.n g (pf + tf)) ∨ L ≤ off M.W.n g (pf + tf) ∨
        off M.W.n g (pf + tf) ≤ 0) :
    Bound M F G g L θ (off M.W.n g (pn + tn)) := by
  intro p t hp ht hnc hfG h0 hL
  obtain ⟨kN0, kNn⟩ := Corr.key_mem hN.1 hN.2.1 hN.2.2.1
  obtain ⟨kF0, kFn⟩ := Corr.key_mem hFr.1 hFr.2.1 hFr.2.2.1
  obtain ⟨kx0, kxn⟩ := Corr.key_mem hp ht.1.le ht.2
  have hkNF : (pn : ℝ) + tn ≠ pf + tf := WalkAx.key_ne_of_pt_ne hN hFr hNF
  have hxN : (p : ℝ) + t ≠ pn + tn := fun h => hnc ⟨f, hf, pn, tn, hN, h⟩
  have hxF : (p : ℝ) + t ≠ pf + tf := fun h => hnc ⟨f, hf, pf, tf, hFr, h⟩
  have hoNF : off M.W.n g (pn + tn) ≠ off M.W.n g (pf + tf) :=
    fun h => hkNF (off_inj hg0 hgn kN0 kNn kF0 kFn h)
  obtain ⟨hfseg, hy, hopen, -, -⟩ := hM.attach_seg (hF hf) hN hFr hNF
  have hmid : lerp (sidePt M.W pn tn) (sidePt M.W pf tf) (1 / 2) ∈ f := by
    rw [hfseg]; exact Geometry.lerp_mem_segment _ _ (by norm_num) (by norm_num)
  have hmidD := hopen (1 / 2) ⟨by norm_num, by norm_num⟩
  have hsym : lerp (sidePt M.W pf tf) (sidePt M.W pn tn) (1 / 2) =
      lerp (sidePt M.W pn tn) (sidePt M.W pf tf) (1 / 2) := by
    apply Geometry.point_ext <;> simp [Geometry.lerp] <;> ring
  refine off_step hθ (fun hθ1 => ?_) (fun hθ1 => ?_) hoNF h0 hL hN0 hNL
    (hpre p t hp ht hnc hfG h0 hL)
  · subst hθ1
    have hleft := left_of_side hρ hS (a := sidePt M.W pf tf) (b := sidePt M.W pn tn) hy.symm
      (by rw [hsym]; exact hmid) (by rw [hsym]; exact hmidD) (by linarith)
    have hnot : ¬ sideInArc (pf + tf) (pn + tn) (p + t) := fun hin =>
      hM.not_left_of_after hF hf hFr hN (Ne.symm hNF) hG hp ht hin hfG hleft
    have := off_not_arc hg0 hgn kF0 kFn kN0 kNn kx0 kxn (Ne.symm hkNF) hxF hxN hnot
    exact this
  · subst hθ1
    have hleft := left_of_side hρ hS (a := sidePt M.W pn tn) (b := sidePt M.W pf tf) hy hmid
      hmidD (by linarith)
    have hnot : ¬ sideInArc (pn + tn) (pf + tf) (p + t) := fun hin =>
      hM.not_left_of_after hF hf hN hFr hNF hG hp ht hin hfG hleft
    exact off_not_arc hg0 hgn kN0 kNn kF0 kFn kx0 kxn hkNF hxN hxF hnot

/-! ## Junction facts for the chains -/

section JunctionFacts

variable (J : Merge.Junction)

/-- **`RLabel` from the positions just after a position of the right stretch.** -/
theorem rlabel_after (hP : J.P.Simple) {S₂ : Set (Set Point)}
    (hS₂ : S₂ ⊆ Merge.augChords J.right) (hS₂f : S₂.Finite) {d : ℕ} (hd : d < rL1 J + rL2 J)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) {G V : Set Point}
    (hW : AfterFaces (chainModel J.whole)
      ((6 + tpos J.whole J.m₁ + d) % (chainModel J.whole).W.n) t G)
    (hW₂ : AfterFaces (chainModel J.right)
      ((6 + tpos J.right 0 + dq (rL1 J) (rδ J) d) % (chainModel J.right).W.n) t V) :
    RLabel J S₂ G V := by
  have hC := corr_right0 J hP hS₂ hS₂f
  obtain ⟨δ, hδ, h1⟩ := hW
  obtain ⟨δ₂, hδ₂, h2⟩ := hW₂
  obtain ⟨s, hnc, hs⟩ := ((eventually_not_cut_after hC.hM hC.hF hC.hfin
    ((((6 + tpos J.whole J.m₁ + d) % (chainModel J.whole).W.n : ℕ) : ℝ) + t)).and
    (Ioo_mem_nhdsGT (show (0 : ℝ) < min (min δ δ₂) (1 - t) from
      lt_min (lt_min hδ hδ₂) (by linarith)))).exists
  have hs1 : s < δ := lt_of_lt_of_le hs.2 ((min_le_left _ _).trans (min_le_left _ _))
  have hs2 : s < δ₂ := lt_of_lt_of_le hs.2 ((min_le_left _ _).trans (min_le_right _ _))
  have hs3 : t + s < 1 := by linarith [lt_of_lt_of_le hs.2 (min_le_right _ _)]
  refine ⟨d, hd, t + s, ⟨by linarith [hs.1], hs3⟩, ?_, h1 s hs.1 hs1 hs3, h2 s hs.1 hs2 hs3⟩
  rw [← add_assoc]; exact hnc

/-- **`RLabel` from the positions just before a position of the right stretch.** -/
theorem rlabel_before (hP : J.P.Simple) {S₂ : Set (Set Point)}
    (hS₂ : S₂ ⊆ Merge.augChords J.right) (hS₂f : S₂.Finite) {d : ℕ} (hd : d < rL1 J + rL2 J)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) (hsec : t = 0 → d ≠ 0 ∧ d ≠ rL1 J) {G V : Set Point}
    (hW : BeforeFaces (chainModel J.whole)
      ((6 + tpos J.whole J.m₁ + d) % (chainModel J.whole).W.n) t G)
    (hW₂ : BeforeFaces (chainModel J.right)
      ((6 + tpos J.right 0 + dq (rL1 J) (rδ J) d) % (chainModel J.right).W.n) t V) :
    RLabel J S₂ G V := by
  have hC := corr_right0 J hP hS₂ hS₂f
  obtain ⟨δ, hδ, h1a, h1b⟩ := hW
  obtain ⟨δ₂, hδ₂, h2a, h2b⟩ := hW₂
  rcases ht0.lt_or_eq with htpos | ht00
  · obtain ⟨s, hnc, hs⟩ := ((eventually_not_cut_before hC.hM hC.hF hC.hfin
      ((((6 + tpos J.whole J.m₁ + d) % (chainModel J.whole).W.n : ℕ) : ℝ) + t)).and
      (Ioo_mem_nhdsGT (show (0 : ℝ) < min (min δ δ₂) t from
        lt_min (lt_min hδ hδ₂) htpos))).exists
    have hs1 : s < δ := lt_of_lt_of_le hs.2 ((min_le_left _ _).trans (min_le_left _ _))
    have hs2 : s < δ₂ := lt_of_lt_of_le hs.2 ((min_le_left _ _).trans (min_le_right _ _))
    have hs3 : s < t := lt_of_lt_of_le hs.2 (min_le_right _ _)
    refine ⟨d, hd, t - s, ⟨by linarith, by linarith [hs.1]⟩, ?_, h1a htpos s hs.1 hs1 hs3,
      h2a htpos s hs.1 hs2 hs3⟩
    rw [show ((((6 + tpos J.whole J.m₁ + d) % (chainModel J.whole).W.n : ℕ) : ℝ) + (t - s)) =
      (((6 + tpos J.whole J.m₁ + d) % (chainModel J.whole).W.n : ℕ) : ℝ) + t - s by ring]
    exact hnc
  · subst ht00
    obtain ⟨hd0, -⟩ := hsec rfl
    have hn0 : 0 < (chainModel J.whole).W.n := hC.n_pos
    have hn₂ : 0 < (chainModel J.right).W.n := hC.n₂_pos
    set P := (6 + tpos J.whole J.m₁ + d) % (chainModel J.whole).W.n with hPdef
    set P' := (P + (chainModel J.whole).W.n - 1) % (chainModel J.whole).W.n with hP'def
    have hPm : (6 + tpos J.whole J.m₁ + (d - 1)) % (chainModel J.whole).W.n = P' := by
      rw [hP'def, hPdef, mod_pred_mod hn0 _ (show 1 ≤ d by omega)]
    have hdq0 : 1 ≤ dq (rL1 J) (rδ J) d := by unfold dq; split_ifs <;> omega
    have hdq1 : dq (rL1 J) (rδ J) (d - 1) = dq (rL1 J) (rδ J) d - 1 := by
      have := (hsec rfl).2; unfold dq; split_ifs <;> omega
    have hPm₂ : (6 + tpos J.right 0 + dq (rL1 J) (rδ J) (d - 1)) % (chainModel J.right).W.n =
        ((6 + tpos J.right 0 + dq (rL1 J) (rδ J) d) % (chainModel J.right).W.n +
          (chainModel J.right).W.n - 1) % (chainModel J.right).W.n := by
      rw [hdq1, mod_pred_mod hn₂ _ hdq0]
    obtain ⟨s, hnc, hs⟩ := ((eventually_not_cut_before hC.hM hC.hF hC.hfin
      (((P' : ℕ) : ℝ) + 1)).and
      (Ioo_mem_nhdsGT (show (0 : ℝ) < min (min δ δ₂) 1 from
        lt_min (lt_min hδ hδ₂) one_pos))).exists
    have hs1 : s < δ := lt_of_lt_of_le hs.2 ((min_le_left _ _).trans (min_le_left _ _))
    have hs2 : s < δ₂ := lt_of_lt_of_le hs.2 ((min_le_left _ _).trans (min_le_right _ _))
    have hs3 : s < 1 := lt_of_lt_of_le hs.2 (min_le_right _ _)
    refine ⟨d - 1, by omega, 1 - s, ⟨by linarith, by linarith [hs.1]⟩, ?_, ?_, ?_⟩
    · rw [hPm, show ((P' : ℕ) : ℝ) + (1 - s) = ((P' : ℕ) : ℝ) + 1 - s by ring]; exact hnc
    · rw [hPm]; exact h1b rfl s hs.1 hs1
    · rw [hPm₂]; exact h2b rfl s hs.1 hs2

/-- **The shared vertex is outside the right stretch** (in offsets). -/
theorem off_shared_out (hP : J.P.Simple) {S₂ : Set (Set Point)}
    (hS₂ : S₂ ⊆ Merge.augChords J.right) (hS₂f : S₂.Finite) {p : ℕ}
    (hp : p < (chainModel J.whole).W.n) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1)
    (hv : sidePt (chainModel J.whole).W p t = J.shared) :
    ¬ (0 < off (chainModel J.whole).W.n ((6 + tpos J.whole J.m₁ : ℕ) : ℝ) (p + t) ∧
      off (chainModel J.whole).W.n ((6 + tpos J.whole J.m₁ : ℕ) : ℝ) (p + t) <
        ((rL1 J + rL2 J : ℕ) : ℝ)) := by
  rintro ⟨h0, hL⟩
  have hC := corr_right0 J hP hS₂ hS₂f
  obtain ⟨hpd, hoff⟩ := hC.decomp hp ht0 ht1
  set d := dOf (chainModel J.whole).W.n (6 + tpos J.whole J.m₁) p with hddef
  rw [hoff] at h0 hL
  have hdL : d < rL1 J + rL2 J := by
    have : (d : ℝ) < ((rL1 J + rL2 J : ℕ) : ℝ) := by linarith
    exact_mod_cast this
  have hpt := hC.sidePt_eq hdL t
  rw [hpd] at hpt
  rw [hpt] at hv
  apply hC.noV _ (Nat.mod_lt _ hC.n₂_pos) t ht0 ht1
  · rw [hC.off_M₂ hdL ht0 ht1]
    have : d ≤ dq (rL1 J) (rδ J) d := by unfold dq; split_ifs <;> omega
    have : (d : ℝ) ≤ dq (rL1 J) (rδ J) d := by exact_mod_cast this
    linarith
  · rw [hC.off_M₂ hdL ht0 ht1]
    have h1 : dq (rL1 J) (rδ J) d + 1 ≤ rL1 J + rδ J + rL2 J := by
      have := hC.dq_lt hdL; have := hC.hL₂; unfold dq at *; split_ifs at * <;> omega
    have h2 : ((dq (rL1 J) (rδ J) d : ℕ) : ℝ) + 1 ≤ ((rL1 J + rδ J + rL2 J : ℕ) : ℝ) := by
      exact_mod_cast h1
    push_cast at h2 ⊢
    linarith
  · rw [hv]; exact (right_vtx0 J).symm

/-- **In case G the points of the right stretch are points of `C₂`.** -/
theorem pt_mem_right_set (hP : J.P.Simple) {S₂ : Set (Set Point)}
    (hS₂ : S₂ ⊆ Merge.augChords J.right) (hS₂f : S₂.Finite) (hδ : 0 < rδ J) {d : ℕ}
    (hd : d < rL1 J + rL2 J) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    sidePt (chainModel J.whole).W ((6 + tpos J.whole J.m₁ + d) % (chainModel J.whole).W.n) t ∈
      J.right.set := by
  have hC := corr_right0 J hP hS₂ hS₂f
  rw [hC.sidePt_eq hd t]
  have hn₂ := cm_n J.right
  have hτ' := tpos_lt J.right 0
  have hm2 : J.right.m = J.m₂ := rfl
  have hG : rL1 J = 2 * J.right.m - tpos J.right 0 ∧ rδ J = 7 ∧
      rL2 J = 2 * J.m₂ - (2 * J.right.m - tpos J.right 0) := by
    unfold rL1 rδ rL2 at *; split_ifs at * <;> first | omega | exact ⟨rfl, rfl, rfl⟩
  obtain ⟨h1, h2, h3⟩ := hG
  obtain ⟨i, hi, hq⟩ : ∃ i, i < 2 * J.right.m ∧
      (6 + tpos J.right 0 + dq (rL1 J) (rδ J) d) % (chainModel J.right).W.n = i + 6 := by
    unfold dq
    rw [hn₂, h1, h2]
    split_ifs with hdl
    · exact ⟨tpos J.right 0 + d, by omega, by rw [Nat.mod_eq_of_lt (by omega)]; ring⟩
    · refine ⟨d - (2 * J.right.m - tpos J.right 0), by omega, ?_⟩
      rw [show 6 + tpos J.right 0 + (d + 7) = (d - (2 * J.right.m - tpos J.right 0) + 6) +
        (2 * J.right.m + 7) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  rw [hq]
  exact J.right.sideWalk_tour_pt_mem _ hi.le (fun h => by omega) ht0 ht1

/-- **A chord of `S₂` containing a chord of `F₂⁺` attached at a position of the right stretch is
attached at the corresponding position of the walk of `C₂`.** -/
theorem attach_counterpart (hP : J.P.Simple) {S₂ : Set (Set Point)}
    (hS₂ : S₂ ⊆ Merge.augChords J.right) (hS₂f : S₂.Finite) {d : ℕ} (hd : d < rL1 J + rL2 J)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) (hsec : t = 0 → d ≠ 0 ∧ d ≠ rL1 J)
    {f c : Set Point} (hf : f ∈ F₂plus J S₂) (hc : c ∈ S₂) (hfc : f ⊆ c)
    (hfA : SideAttach (chainModel J.whole).W f
      ((6 + tpos J.whole J.m₁ + d) % (chainModel J.whole).W.n) t) :
    SideAttach (chainModel J.right).W c
      ((6 + tpos J.right 0 + dq (rL1 J) (rδ J) d) % (chainModel J.right).W.n) t := by
  have hC := corr_right0 J hP hS₂ hS₂f
  set w := sidePt (chainModel J.whole).W ((6 + tpos J.whole J.m₁ + d) %
    (chainModel J.whole).W.n) t with hwdef
  have hw₂ := (hC.sidePt_eq hd t).symm
  rw [← hwdef] at hw₂
  have hwD₂ : w ∉ J.right.dom := by
    rw [← hw₂]; exact hC.hM₂.trace _ (Nat.mod_lt _ hC.n₂_pos) t ht0 ht1.le
  obtain ⟨y, a, b, hH, -, hcdef, -, -⟩ := Merge.augChords_spec (hS₂ hc)
  obtain ⟨y₁, a₁, b₁, hH₁, -, hfdef⟩ := F₂plus_subset J hS₂ hf
  have hwf : w ∈ f := hfA.2.2.2.1
  have hwc : w ∈ c := hfc hwf
  obtain ⟨rf, hrf, hlf⟩ := hfA.2.2.2.2
  have hsecEq := hC.sideLeft_eq hd hsec
  have hab₁ := hH₁.lt
  refine ⟨Nat.mod_lt _ hC.n₂_pos, ht0, ht1, by rw [hw₂]; exact hwc, min rf (b₁ - a₁),
    lt_min hrf (by linarith), fun x hx hxne hxd => ?_⟩
  rw [hw₂] at hxne hxd
  rw [← hsecEq]
  refine hlf x ?_ hxne (lt_of_lt_of_le hxd (min_le_left _ _))
  have hxd' : dist x w < b₁ - a₁ := lt_of_lt_of_le hxd (min_le_right _ _)
  have hx1 : |x.1 - w.1| < b₁ - a₁ := by
    have := (le_max_left _ _).trans_lt (show max (dist x.1 w.1) (dist x.2 w.2) < b₁ - a₁ by
      rw [← Prod.dist_eq]; exact hxd')
    rwa [Real.dist_eq] at this
  rw [hfdef] at hwf hfc ⊢
  rw [hcdef] at hwc hfc hx
  obtain ⟨hwy₁, hwa₁, hwb₁⟩ := hwf
  obtain ⟨hwy, hwa, hwb⟩ := hwc
  obtain ⟨hxy, hxa, hxb⟩ := hx
  obtain ⟨hy1, ha1, -⟩ : ((a₁, y₁) : Point) ∈ Visibility.hseg y a b := hfc ⟨rfl, le_rfl, hab₁.le⟩
  obtain ⟨-, -, hb1⟩ : ((b₁, y₁) : Point) ∈ Visibility.hseg y a b := hfc ⟨rfl, hab₁.le, le_rfl⟩
  simp only at hy1 ha1 hb1
  -- `w` is an endpoint of `c`
  have hwend : w.1 = a ∨ w.1 = b := by
    rcases hwa.lt_or_eq with h1 | h1
    · rcases hwb.lt_or_eq with h2 | h2
      · exact absurd (show w ∈ J.right.dom by
          rw [show w = (w.1, y) from Prod.ext rfl hwy]; exact hH.open_mem w.1 h1 h2) hwD₂
      · exact Or.inr h2
    · exact Or.inl h1.symm
  refine ⟨by rw [hxy, ← hy1], ?_, ?_⟩ <;> rcases hwend with h | h <;>
    rw [abs_lt] at hx1 <;> linarith [hx1.1, hx1.2]

/-- **No tie at the top of `C₂`** on the right stretch: two chords of `F₂⁺` are never attached at
one position of the right stretch whose point is the top of `C₂` (the corresponding position of
the walk of `C₂` is next to the slit). -/
theorem no_tie_at_top (hP : J.P.Simple) {S₂ : Set (Set Point)}
    (hS₂ : S₂ ⊆ Merge.augChords J.right) (hS₂f : S₂.Finite) {d : ℕ} (hd : d < rL1 J + rL2 J)
    (hsec : d ≠ 0 ∧ d ≠ rL1 J) {e e' : Set Point} (he : e ∈ F₂plus J S₂)
    (he' : e' ∈ F₂plus J S₂) (hne : e ≠ e')
    (hA : SideAttach (chainModel J.whole).W e
      ((6 + tpos J.whole J.m₁ + d) % (chainModel J.whole).W.n) 0)
    (hA' : SideAttach (chainModel J.whole).W e'
      ((6 + tpos J.whole J.m₁ + d) % (chainModel J.whole).W.n) 0)
    (htop : sidePt (chainModel J.whole).W
      ((6 + tpos J.whole J.m₁ + d) % (chainModel J.whole).W.n) 0 = J.right.top) : False := by
  have hC := corr_right0 J hP hS₂ hS₂f
  have hM := hC.hM
  have hF := hC.hF
  set W := (chainModel J.whole).W with hWdef
  set W₂ := (chainModel J.right).W with hW₂def
  set P := (6 + tpos J.whole J.m₁ + d) % W.n with hPdef
  set P₂ := (6 + tpos J.right 0 + dq (rL1 J) (rδ J) d) % W₂.n with hP₂def
  have hsec' : (0 : ℝ) = 0 → d ≠ 0 ∧ d ≠ rL1 J := fun _ => hsec
  -- east and west chords
  obtain ⟨ce, cw, hce, hcw, hAe, hAw, hE, hW⟩ : ∃ ce cw, ce ∈ F₂plus J S₂ ∧ cw ∈ F₂plus J S₂ ∧
      SideAttach W ce P 0 ∧ SideAttach W cw P 0 ∧ (∀ z ∈ ce, (sidePt W P 0).1 ≤ z.1) ∧
      (∀ z ∈ cw, z.1 ≤ (sidePt W P 0).1) := by
    rcases hM.tie_pair hF he he' hne hA hA' with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨e, e', he, he', hA, hA', h1, h2⟩
    · exact ⟨e', e, he', he, hA', hA, h2, h1⟩
  obtain ⟨-, s₁, s₂, hs₁, hs₂, hsE, hsW⟩ := hM.tie_setup (hF hce) (hF hcw) hAe hAw hE hW
  obtain ⟨-, hhor, -⟩ := hM.tie_shape hF hce hcw hAe hAw hE hW
  have hv : (chainModel J.whole).wa P = J.right.top := by
    rw [← htop, Chazelle.Chain.sidePt_zero]; rfl
  have hv₂ : W₂.vtx P₂ = J.right.top := by
    have := hC.sidePt_eq hd 0
    rw [Chazelle.Chain.sidePt_zero, Chazelle.Chain.sidePt_zero] at this
    rw [← this, ← htop, Chazelle.Chain.sidePt_zero]
  have hnext : (chainModel J.whole).wb P = W₂.vtx ((P₂ + 1) % W₂.n) := hC.sideNext_eq hd
  have hprev : W.vtx ((P + W.n - 1) % W.n) = W₂.vtx ((P₂ + W₂.n - 1) % W₂.n) := by
    have := hC.sidePrev_eq hd (t := 0) hsec'
    unfold sidePrev at this
    rwa [if_pos rfl, if_pos rfl] at this
  -- the position of the walk of `C₂` at its top is a tour vertex
  have hP₂n : P₂ < W₂.n := Nat.mod_lt _ hC.n₂_pos
  obtain ⟨-, i, hi, hP₂i, -⟩ := pos_eq_vertex J.right hP J.right.sideBeta hP₂n le_rfl
    zero_lt_one J.right.topIdx_le (by rw [Chazelle.Chain.sidePt_zero]; exact hv₂)
  have hn₂ : W₂.n = 2 * J.right.m + 7 := cm_n J.right
  have hm1 := J.right.one_le
  rcases lt_or_gt_of_ne hhor with hdown | hup
  · -- the leaving edge goes down: the upward direction is in the sector
    have hB2 : ((chainModel J.whole).wb P - (chainModel J.whole).wa P).2 < 0 := by
      simp only [Prod.snd_sub]; linarith
    obtain ⟨-, hX⟩ := Tie.ccw_down hs₂ hB2 hsW
    have hup : ∀ ε > (0 : ℝ), sideLeft W₂ P₂ 0 ((J.right.top.1, J.right.top.2 + ε) : Point) := by
      intro ε hε
      rw [← hC.sideLeft_eq hd hsec', Chazelle.Chain.sideLeft_zero]
      unfold Chazelle.Chain.sideLeftOf
      have key := hX (((J.right.top.1, J.right.top.2 + ε) : Point) - (chainModel J.whole).wa P)
        (Or.inr (Or.inl (by rw [hv]; simp only [Prod.snd_sub]; linarith)))
      rw [hv] at key
      have hvP : (chainModel J.whole).W.vtx
          ((6 + tpos J.whole J.m₁ + d) % (chainModel J.whole).W.n) = J.right.top := hv
      rw [hvP]
      exact key
    obtain ⟨r, hr, hsf⟩ := sector_free hC.hM₂ hC.hS hC.hSfin hP₂n le_rfl zero_lt_one
    rw [Chazelle.Chain.sidePt_zero, hv₂] at hsf
    have hR := J.right.top_snd_lt_radius
    set ε := min (r / 2) ((J.right.radius - J.right.top.2) / 2) with hε
    have hε0 : 0 < ε := lt_min (by linarith) (by linarith)
    have hxD := (hsf _ (by
      rw [mem_ball, Prod.dist_eq]
      simp only [Real.dist_eq, sub_self, abs_zero, add_sub_cancel_left, abs_of_pos hε0]
      rw [max_eq_right hε0.le]
      exact lt_of_le_of_lt (min_le_left _ _) (by linarith)) (hup ε hε0)).1
    apply hxD.2
    right
    show _ ∈ Chazelle.segment _ _
    rw [Geometry.mem_segment_iff_lerp]
    refine ⟨ε / (J.right.radius - J.right.top.2), by positivity, ?_, ?_⟩
    · rw [div_le_one (by linarith)]; linarith [min_le_right (r / 2) ((J.right.radius - J.right.top.2) / 2)]
    · apply Geometry.point_ext
      · simp [Geometry.lerp, Chain.slitTop]
      · simp only [Geometry.lerp_snd, Chain.slitTop]
        rw [div_mul_cancel₀ _ (by linarith)]
  · -- the leaving edge goes up: both neighbours would be above the top
    have hB2 : 0 < ((chainModel J.whole).wb P - (chainModel J.whole).wa P).2 := by
      simp only [Prod.snd_sub]; linarith
    obtain ⟨hA2, -⟩ := Tie.ccw_up hs₁ hB2 hsE
    rw [hnext, hv] at hB2
    rw [hprev, show (chainModel J.whole).wa P = W.vtx P from rfl] at hA2
    have hvP : W.vtx P = J.right.top := hv
    rw [hvP] at hA2
    simp only [Prod.snd_sub] at hB2 hA2
    rw [hP₂i] at hB2 hA2
    rcases lt_or_eq_of_le hi with hi' | hi'
    · have e1 : (i + 6 + 1) % W₂.n = (i + 1) + 6 := by
        rw [hn₂, show i + 6 + 1 = (i + 1) + 6 by ring]; exact Nat.mod_eq_of_lt (by omega)
      rw [e1, hW₂def, cm_W, J.right.sideWalk_vtx_tour _ (by omega)] at hB2
      have := J.right.vertex_snd_le_top (J.right.sideIdx_le J.right.sideBeta (i + 1))
      unfold Chain.sideTour at hB2
      linarith
    · have e1 : (i + 6 + W₂.n - 1) % W₂.n = (i - 1) + 6 := by
        rw [hn₂, show i + 6 + (2 * J.right.m + 7) - 1 = (i - 1 + 6) + (2 * J.right.m + 7) by
          omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [e1, hW₂def, cm_W, J.right.sideWalk_vtx_tour _ (by omega)] at hA2
      have := J.right.vertex_snd_le_top (J.right.sideIdx_le J.right.sideBeta (i - 1))
      unfold Chain.sideTour at hA2
      linarith

/-- A point of a segment off a set containing its open part, other than its start, is its end. -/
theorem seg_end {D : Set Point} {a b z : Point} (hz : z ∈ Chazelle.segment a b) (hzD : z ∉ D)
    (hopen : ∀ s ∈ Ioo (0 : ℝ) 1, lerp a b s ∈ D) (hza : z ≠ a) : z = b := by
  obtain ⟨s, hs0, hs1, rfl⟩ := Geometry.mem_segment_iff_lerp.1 hz
  rcases hs0.lt_or_eq with hs0 | hs0
  · rcases hs1.lt_or_eq with hs1 | hs1
    · exact absurd (hopen s ⟨hs0, hs1⟩) hzD
    · rw [hs1, Geometry.lerp_one]
  · exact absurd (by rw [← hs0, Geometry.lerp_zero]) hza

/-- Two chords of `S₂` containing one chord of `F₂⁺` are equal. -/
theorem s2_eq_of_sub {S₂ : Set (Set Point)} (hS₂ : S₂ ⊆ Merge.augChords J.right)
    {c c' e : Set Point} (hc : c ∈ S₂) (hc' : c' ∈ S₂) (he : e ∈ Merge.augChords J.whole)
    (hec : e ⊆ c) (hec' : e ⊆ c') : c = c' := by
  obtain ⟨y₁, a₁, b₁, hH₁, -, rfl⟩ := he
  obtain ⟨y, a, b, hH, -, hcdef, -, -⟩ := Merge.augChords_spec (hS₂ hc)
  obtain ⟨y', a', b', hH', -, hc'def, -, -⟩ := Merge.augChords_spec (hS₂ hc')
  have hab := hH₁.lt
  have hm : (((a₁ + b₁) / 2, y₁) : Point) ∈ Visibility.hseg y₁ a₁ b₁ :=
    ⟨rfl, by simp only; linarith, by simp only; linarith⟩
  have hmc := hec hm
  have hmc' := hec' hm
  rw [hcdef] at hmc hec ⊢
  rw [hc'def] at hmc' hec' ⊢
  have hl := hec (show ((a₁, y₁) : Point) ∈ Visibility.hseg y₁ a₁ b₁ from ⟨rfl, le_rfl, hab.le⟩)
  have hr := hec (show ((b₁, y₁) : Point) ∈ Visibility.hseg y₁ a₁ b₁ from ⟨rfl, hab.le, le_rfl⟩)
  rcases Chain.hchordIn_inter hH hH' hmc hmc' with ⟨rfl, rfl, rfl⟩ | ⟨h1, -⟩
  · rfl
  · exfalso
    obtain ⟨-, hl1, -⟩ := hl
    obtain ⟨-, -, hr1⟩ := hr
    simp only at hl1 hr1
    rcases h1 with h1 | h1 <;> have := congrArg Prod.fst h1 <;> simp only at this <;> linarith

/-- The vertices of the walk of a chain model at a height strictly between the bottom and the top
of the box are chain vertices. -/
theorem vtx_mem_set_of_height (C : Chain) {p : ℕ} (hp : p < (chainModel C).W.n)
    (hy : |((chainModel C).W.vtx p).2| < C.radius) : (chainModel C).W.vtx p ∈ C.set := by
  obtain ⟨h0, h1, h2, h3, h4, h5, -⟩ := C.sidePt_box C.sideBeta 0
  have hR := C.radius_pos
  rcases C.sideWalk_pos_cases C.sideBeta hp le_rfl with (hp5 | ⟨-, h⟩) | ⟨i, hi, rfl, -⟩
  · exfalso
    have hv : ∀ q : ℕ, (chainModel C).W.vtx q = sidePt (C.sideWalk C.sideBeta) q 0 :=
      fun q => (Chazelle.Chain.sidePt_zero _ _).symm
    interval_cases p <;> rw [hv] at hy
    · rw [h0] at hy; simp [abs_of_pos hR] at hy
    · rw [h1] at hy; simp [abs_of_pos hR] at hy
    · rw [h2] at hy; simp [abs_of_pos hR] at hy
    · rw [h3] at hy; simp [abs_of_pos hR] at hy
    · rw [h4] at hy; simp [abs_of_pos hR] at hy
    · rw [h5] at hy; simp [abs_of_pos hR] at hy
  · exact absurd h (lt_irrefl 0)
  · have := C.sideWalk_tour_pt_mem C.sideBeta hi (fun _ => rfl) le_rfl zero_lt_one
    rwa [Chazelle.Chain.sidePt_zero] at this

end JunctionFacts

/-! ## The local step at a position of the right stretch -/

section Local

variable (J : Merge.Junction)

/-- **The local step.**  Let `f ∈ F₂⁺`, contained in `c ∈ S₂`, be attached at a position `A` of
the right stretch, let `G` (a region of `F₂⁺`) be on the side `ρ` of `f` and `V` (a region of
`S₂`) on the side `ρ` of `c`.  Then either `V` is a label of `G` (the side `ρ` of `f` is faced
near `A`, in both walks), or `A` is a tie of `F₂⁺` whose middle region is `G`: a second chord
`f'` is attached at `A`, `G` is on its side `ρ` too, and either `f'` lies in a chord `c'` of `S₂`
with `V` on its side `ρ`, or the other end of `f'` is the shared vertex. -/
theorem local_step (hP : J.P.Simple) (hT2 : TopStrict J.right) {Q : Polygon}
    {S₂ : Set (Set Point)} (hS₂ : (chainModel J.right).ChordFamily Q S₂)
    (hF : (chainModel J.whole).ChordFamily Q (F₂plus J S₂)) {d : ℕ} (hd : d < rL1 J + rL2 J)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) (hsec : t = 0 → d ≠ 0 ∧ d ≠ rL1 J)
    {f c : Set Point} (hf : f ∈ F₂plus J S₂) (hc : c ∈ S₂) (hfc : f ⊆ c)
    (hfA : SideAttach (chainModel J.whole).W f
      ((6 + tpos J.whole J.m₁ + d) % (chainModel J.whole).W.n) t)
    {ρ : ℝ} (hρ : ρ = 1 ∨ ρ = -1) {G V : Set Point}
    (hG : G ∈ (chainModel J.whole).regions (F₂plus J S₂))
    (hV : V ∈ (chainModel J.right).regions S₂) (hGs : SideOf (chainModel J.whole) ρ f G)
    (hVs : SideOf (chainModel J.right) ρ c V) :
    RLabel J S₂ G V ∨ (t = 0 ∧ ∃ f' ∈ F₂plus J S₂, f' ≠ f ∧
      SideAttach (chainModel J.whole).W f' ((6 + tpos J.whole J.m₁ + d) %
        (chainModel J.whole).W.n) 0 ∧ SideOf (chainModel J.whole) ρ f' G ∧
      ((∃ c' ∈ S₂, f' ⊆ c' ∧ SideOf (chainModel J.right) ρ c' V) ∨
        ∀ (p' : ℕ) (t' : ℝ), SideAttach (chainModel J.whole).W f' p' t' →
          sidePt (chainModel J.whole).W p' t' ≠ sidePt (chainModel J.whole).W
            ((6 + tpos J.whole J.m₁ + d) % (chainModel J.whole).W.n) 0 →
          sidePt (chainModel J.whole).W p' t' = J.shared)) := by
  have hC := corr_right0 J hP hS₂.2.1 hS₂.1
  have hM := hC.hM
  have hM₂ := hC.hM₂
  have hFs : F₂plus J S₂ ⊆ (chainModel J.whole).Adm := hC.hF
  have hSs : S₂ ⊆ (chainModel J.right).Adm := hC.hS
  set W := (chainModel J.whole).W with hWdef
  set W₂ := (chainModel J.right).W with hW₂def
  set P := (6 + tpos J.whole J.m₁ + d) % W.n with hPdef
  set P₂ := (6 + tpos J.right 0 + dq (rL1 J) (rδ J) d) % W₂.n with hP₂def
  have hcA : SideAttach W₂ c P₂ t :=
    attach_counterpart J hP hS₂.2.1 hS₂.1 hd ht0 ht1 hsec hf hc hfc hfA
  have hw₂ : sidePt W₂ P₂ t = sidePt W P t := (hC.sidePt_eq hd t).symm
  have hGM : GoodModel (chainModel J.whole) := Or.inl ⟨J.whole, hP, rfl⟩
  have hGM₂ : GoodModel (chainModel J.right) := Or.inl ⟨J.right, hP, rfl⟩
  -- the common direction of `f` and `c`
  obtain ⟨dir, hdirF, hdirC⟩ : ∃ dir : ℝ,
      ((dir = 1 ∧ ∀ z ∈ f, (sidePt W P t).1 ≤ z.1) ∨ (dir = -1 ∧ ∀ z ∈ f, z.1 ≤ (sidePt W P t).1)) ∧
      ((dir = 1 ∧ ∀ z ∈ c, (sidePt W₂ P₂ t).1 ≤ z.1) ∨
        (dir = -1 ∧ ∀ z ∈ c, z.1 ≤ (sidePt W₂ P₂ t).1)) := by
    rw [hw₂]
    rcases hM₂.attach_dir (hSs hc) hcA with h | h <;> rw [hw₂] at h
    · exact ⟨1, Or.inl ⟨rfl, fun z hz => h z (hfc hz)⟩, Or.inl ⟨rfl, h⟩⟩
    · exact ⟨-1, Or.inr ⟨rfl, fun z hz => h z (hfc hz)⟩, Or.inr ⟨rfl, h⟩⟩
  obtain ⟨FW1, FW2⟩ := faced_or_middle hGM hF hf hfA hρ hG hGs hdirF
  obtain ⟨FV1, FV2⟩ := faced_or_middle hGM₂ hS₂ hc hcA hρ hV hVs hdirC
  -- facing on the same side gives the label
  have hRL : FacedSide (chainModel J.whole) P t ρ dir G →
      FacedSide (chainModel J.right) P₂ t ρ dir V → RLabel J S₂ G V := by
    intro h1 h2
    have hρd : ρ * dir = -1 ∨ ρ * dir = 1 := by
      rcases hρ with rfl | rfl <;> rcases hdirF with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> norm_num
    rcases hρd with h | h
    · exact rlabel_after J hP hS₂.2.1 hS₂.1 hd ht0 ht1 (h1.1 h) (h2.1 h)
    · exact rlabel_before J hP hS₂.2.1 hS₂.1 hd ht0 ht1 hsec (h1.2 h) (h2.2 h)
  -- the walk vertices around the position agree
  by_cases htie : ∃ f' ∈ F₂plus J S₂, f' ≠ f ∧ SideAttach W f' P t
  swap
  · -- no tie
    push Not at htie
    have huW : ∀ e' ∈ F₂plus J S₂, SideAttach W e' P t → e' = f := by
      intro e' he' hA'
      by_contra hne
      exact htie e' he' hne hA'
    have huW₂ : ∀ c' ∈ S₂, SideAttach W₂ c' P₂ t → c' = c := by
      intro c' hc' hA'
      obtain ⟨e'', he'', hec'', -, hA''⟩ := hC.transfer hd ht0 ht1 hsec hc' hA'
      have := huW e'' he'' hA''
      subst this
      exact s2_eq_of_sub J hS₂.2.1 hc' hc (F₂plus_subset J hS₂.2.1 he'') hec'' hfc
    exact Or.inl (hRL (FW1 huW) (FV1 huW₂))
  -- a tie
  obtain ⟨f', hf', hne, hA'⟩ := htie
  obtain ⟨ht00, hhor, hdn, hup⟩ := FW2 f' hf' hne hA'
  subst ht00
  have hsec0 := hsec rfl
  have hwa : (chainModel J.right).wa P₂ = (chainModel J.whole).wa P := by
    have := hC.sidePt_eq hd 0
    rw [Chazelle.Chain.sidePt_zero, Chazelle.Chain.sidePt_zero] at this
    exact this.symm
  have hwb : (chainModel J.right).wb P₂ = (chainModel J.whole).wb P := (hC.sideNext_eq hd).symm
  -- the faced case in `W₂`
  have hfaced₂ : ((chainModel J.whole).wb P).2 < ((chainModel J.whole).wa P).2 → ρ = -1 →
      FacedSide (chainModel J.right) P₂ 0 ρ dir V := by
    intro hdown hρ1
    by_cases htie₂ : ∃ c'' ∈ S₂, c'' ≠ c ∧ SideAttach W₂ c'' P₂ 0
    · obtain ⟨c'', hc'', hne'', hA''⟩ := htie₂
      obtain ⟨-, -, h1, -⟩ := FV2 c'' hc'' hne'' hA''
      exact (h1 (by rw [hwa, hwb]; exact hdown)).2 hρ1
    · push Not at htie₂
      exact FV1 fun c'' hc'' hA'' => by_contra fun h => htie₂ c'' hc'' h hA''
  have hfaced₂' : ((chainModel J.whole).wa P).2 < ((chainModel J.whole).wb P).2 → ρ = 1 →
      FacedSide (chainModel J.right) P₂ 0 ρ dir V := by
    intro hupd hρ1
    by_cases htie₂ : ∃ c'' ∈ S₂, c'' ≠ c ∧ SideAttach W₂ c'' P₂ 0
    · obtain ⟨c'', hc'', hne'', hA''⟩ := htie₂
      obtain ⟨-, -, -, h1⟩ := FV2 c'' hc'' hne'' hA''
      exact (h1 (by rw [hwa, hwb]; exact hupd)).2 hρ1
    · push Not at htie₂
      exact FV1 fun c'' hc'' hA'' => by_contra fun h => htie₂ c'' hc'' h hA''
  -- the middle case in `W₂`, for a partner inside a chord of `S₂`
  have hmid₂ : ∀ c' ∈ S₂, f' ⊆ c' →
      (((chainModel J.whole).wb P).2 < ((chainModel J.whole).wa P).2 → ρ = 1 →
        SideOf (chainModel J.right) ρ c' V) ∧
      (((chainModel J.whole).wa P).2 < ((chainModel J.whole).wb P).2 → ρ = -1 →
        SideOf (chainModel J.right) ρ c' V) := by
    intro c' hc' hfc'
    have hc'A : SideAttach W₂ c' P₂ 0 :=
      attach_counterpart J hP hS₂.2.1 hS₂.1 hd le_rfl zero_lt_one hsec hf' hc' hfc' hA'
    have hc'c : c' ≠ c := by
      rintro rfl
      rcases hdirC with ⟨-, hc1⟩ | ⟨-, hc1⟩ <;> rw [hw₂] at hc1
      · exact hne (hM.attach_east_unique hFs hf' hf hA' hfA (fun z hz => hc1 z (hfc' hz))
          (fun z hz => hc1 z (hfc hz)))
      · exact hne (hM.attach_west_unique hFs hf' hf hA' hfA (fun z hz => hc1 z (hfc' hz))
          (fun z hz => hc1 z (hfc hz)))
    obtain ⟨-, -, h1, h2⟩ := FV2 c' hc' hc'c hc'A
    exact ⟨fun hd' hρ1 => (h1 (by rw [hwa, hwb]; exact hd')).1 hρ1,
      fun hu' hρ1 => (h2 (by rw [hwa, hwb]; exact hu')).1 hρ1⟩
  -- the partner: inside a chord of `S₂`, or a shared chord (a top chord is impossible)
  have hpartner : (∃ c' ∈ S₂, f' ⊆ c') ∨
      ∀ (p' : ℕ) (t' : ℝ), SideAttach W f' p' t' → sidePt W p' t' ≠ sidePt W P 0 →
        sidePt W p' t' = J.shared := by
    have hwP : sidePt W P 0 ∉ J.whole.dom :=
      hM.trace _ (Nat.mod_lt _ hC.n_pos) 0 le_rfl zero_le_one
    have hwv : sidePt W P 0 ≠ J.shared := by
      intro h
      apply off_shared_out J hP hS₂.2.1 hS₂.1 (Nat.mod_lt _ hC.n_pos) le_rfl zero_lt_one h
      have e := hC.off_M hd (t := 0) le_rfl zero_lt_one
      rw [e]
      have h1 : (1 : ℝ) ≤ d := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hsec0.1
      have h2 : (d : ℝ) < ((rL1 J + rL2 J : ℕ) : ℝ) := by exact_mod_cast hd
      constructor <;> linarith
    rcases id hf' with hfus | htop
    · rcases hfus with (⟨c₀, hc₀, -, rfl⟩ | ⟨c₀, hc₀, -, rfl⟩) | hsh
      · have hc₀' : c₀ ∈ S₂ := by simpa using hc₀
        exact Or.inl ⟨c₀, hc₀', J.shoot_lend_subset (Or.inr (hS₂.2.1 hc₀'))⟩
      · have hc₀' : c₀ ∈ S₂ := by simpa using hc₀
        exact Or.inl ⟨c₀, hc₀', J.shoot_rend_subset (Or.inr (hS₂.2.1 hc₀'))⟩
      · right
        obtain ⟨σ, hσ, hfree, rfl⟩ := hsh
        intro p' t' hB hne'
        obtain ⟨e₀, -, -, hce₀, hopen₀, -, hoth⟩ := hM.attach_other_end (hFs hf') hA'
        rw [hoth p' t' hB hne']
        symm
        have hvm : J.shared ∈ J.whole.chordSet J.m₁ σ := by
          rw [← Merge.Junction.whole_vertex_m₁]
          exact Geometry.left_mem_segment _ _
        rw [hce₀] at hvm
        refine seg_end hvm (fun hD => J.whole.not_mem_set_of_mem_dom hD ?_) hopen₀ hwv.symm
        rw [← Merge.Junction.whole_vertex_m₁]
        exact J.whole.vertex_mem_set (by simp only [Merge.Junction.whole_m]; omega)
    · exfalso
      obtain ⟨σ, hσ, hfree, rfl⟩ := htop
      have hvert : J.whole.vertex (J.m₁ + J.right.topIdx) = J.right.top :=
        Merge.Junction.whole_vertex_add J _
      have hwy : (sidePt W P 0).2 = J.right.top.2 := by
        have := hA'.2.2.2.1
        rw [Chain.chordSet_eq_hseg] at this
        rw [this.1, hvert]
      have hvtx : sidePt W P 0 = W₂.vtx P₂ := by
        rw [Chazelle.Chain.sidePt_zero]; exact hwa.symm
      have hmem : W₂.vtx P₂ ∈ J.right.set := by
        refine vtx_mem_set_of_height J.right (Nat.mod_lt _ hC.n₂_pos) ?_
        rw [← hvtx, hwy]
        have hb := J.right.abs_le_coordBound_of_mem_set J.right.top_mem_set
        exact lt_of_le_of_lt hb.2 J.right.coordBound_lt_radius
      have hwtop : sidePt W P 0 = J.right.top := by
        rw [hvtx]; exact hT2 _ hmem (by rw [← hvtx, hwy])
      exact no_tie_at_top J hP hS₂.2.1 hS₂.1 hd hsec0 hf hf' hne.symm hfA hA' hwtop
  rcases lt_or_gt_of_ne hhor with hdown | hupd
  · rcases hρ with rfl | rfl
    · refine Or.inr ⟨rfl, f', hf', hne, hA', (hdn hdown).1 rfl, ?_⟩
      rcases hpartner with ⟨c', hc', hfc'⟩ | hsh
      · exact Or.inl ⟨c', hc', hfc', (hmid₂ c' hc' hfc').1 hdown rfl⟩
      · exact Or.inr hsh
    · exact Or.inl (hRL ((hdn hdown).2 rfl) (hfaced₂ hdown rfl))
  · rcases hρ with rfl | rfl
    · exact Or.inl (hRL ((hup hupd).2 rfl) (hfaced₂' hupd rfl))
    · refine Or.inr ⟨rfl, f', hf', hne, hA', (hup hupd).1 rfl, ?_⟩
      rcases hpartner with ⟨c', hc', hfc'⟩ | hsh
      · exact Or.inl ⟨c', hc', hfc', (hmid₂ c' hc' hfc').2 hupd rfl⟩
      · exact Or.inr hsh

end Local

/-! ## Walking along a chain -/

section Walk

variable (J : Merge.Junction)

/-- The chords of `F` with a point beyond `q` in the direction of decreasing `κ x`. -/
def beyond (F : Set (Set Point)) (κ : ℝ) (q : Point) : Set (Set Point) :=
  {h | h ∈ F ∧ ∃ z ∈ h, 0 < κ * (q.1 - z.1)}

/-- **The far end of a chord of the chain is not the split vertex** (the top of `C₂` in case G). -/
theorem far_ne_split (hP : J.P.Simple) (hT2 : TopStrict J.right) {S₂ : Set (Set Point)}
    (hS₂ : S₂ ⊆ Merge.augChords J.right) (hS₂f : S₂.Finite) {d d' : ℕ}
    (hd : d < rL1 J + rL2 J) (hd' : d' < rL1 J + rL2 J) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1)
    {f : Set Point} (hf : f ∈ F₂plus J S₂)
    (hN : SideAttach (chainModel J.whole).W f
      ((6 + tpos J.whole J.m₁ + d) % (chainModel J.whole).W.n) t)
    (hFr : SideAttach (chainModel J.whole).W f
      ((6 + tpos J.whole J.m₁ + d') % (chainModel J.whole).W.n) 0)
    (hNF : sidePt (chainModel J.whole).W ((6 + tpos J.whole J.m₁ + d) %
      (chainModel J.whole).W.n) t ≠ sidePt (chainModel J.whole).W
        ((6 + tpos J.whole J.m₁ + d') % (chainModel J.whole).W.n) 0) : d' ≠ rL1 J := by
  intro hdL
  have hC := corr_right0 J hP hS₂ hS₂f
  have hδ : 0 < rδ J := by
    by_contra h0
    have := hC.hδ (by omega)
    omega
  have hfar : sidePt (chainModel J.whole).W ((6 + tpos J.whole J.m₁ + d') %
      (chainModel J.whole).W.n) 0 = J.right.top := by
    rw [Chazelle.Chain.sidePt_zero, hdL]
    have := hC.A2 0 (Nat.zero_le _)
    rw [add_zero, add_zero] at this
    rw [this, show 6 + tpos J.right 0 + rL1 J + rδ J = 6 + tpos J.right 0 + (rL1 J + rδ J) by
      ring]
    exact right_split_top J hδ
  have hnear := pt_mem_right_set J hP hS₂ hS₂f hδ hd ht0 ht1
  obtain ⟨-, hy, -⟩ := hC.hM.attach_seg (hC.hF hf) hN hFr hNF
  rw [hfar] at hy hNF
  exact hNF (hT2 _ hnear hy)

/-- Opposite directions of the two chords of a tie. -/
theorem tie_opposite {M : Model} (hM : WalkAx M) {F : Set (Set Point)} (hF : F ⊆ M.Adm)
    {f f' : Set Point} (hf : f ∈ F) (hf' : f' ∈ F) (hne : f' ≠ f) {p : ℕ} {t : ℝ}
    (hA : SideAttach M.W f p t) (hA' : SideAttach M.W f' p t) {a b : Point} (ha : a ∈ f)
    (hb : b ∈ f') (ha1 : a.1 ≠ (sidePt M.W p t).1) (hb1 : b.1 ≠ (sidePt M.W p t).1) :
    (a.1 - (sidePt M.W p t).1) * (b.1 - (sidePt M.W p t).1) < 0 := by
  rcases hM.attach_dir (hF hf) hA with h | h <;> rcases hM.attach_dir (hF hf') hA' with h' | h'
  · exact absurd (hM.attach_east_unique hF hf' hf hA' hA h' h) hne
  · have := lt_of_le_of_ne (h a ha) (Ne.symm ha1)
    have := lt_of_le_of_ne (h' b hb) hb1
    nlinarith
  · have := lt_of_le_of_ne (h a ha) ha1
    have := lt_of_le_of_ne (h' b hb) (Ne.symm hb1)
    nlinarith
  · exact absurd (hM.attach_west_unique hF hf' hf hA' hA h' h) hne

/-- **Walking along a chain** from a position of the right stretch.  Let `f ∈ F₂⁺` be attached
at the near position `(d, t)` of the right stretch and at a far position, `G` on its side `ρ`,
oriented by `θ`, and let `f` lie in a chord `c` of `S₂` with `V` on its side `ρ`.  Then either
`V` is a label of `G`, or every position facing `G` in the right stretch lies beyond the near
offset in the direction `θ`. -/
theorem half_walk (hP : J.P.Simple) (hT2 : TopStrict J.right) {Q : Polygon}
    {S₂ : Set (Set Point)} (hS₂ : (chainModel J.right).ChordFamily Q S₂)
    (hF : (chainModel J.whole).ChordFamily Q (F₂plus J S₂)) {ρ θ : ℝ} (hρ : ρ = 1 ∨ ρ = -1)
    (hθ : θ = 1 ∨ θ = -1) {G V : Set Point}
    (hG : G ∈ (chainModel J.whole).regions (F₂plus J S₂))
    (hV : V ∈ (chainModel J.right).regions S₂) :
    ∀ (N d : ℕ) (t : ℝ) (f : Set Point) (pf : ℕ) (tf : ℝ),
      (beyond (F₂plus J S₂) (θ * ρ) (sidePt (chainModel J.whole).W pf tf)).ncard ≤ N →
      d < rL1 J + rL2 J → 0 ≤ t → t < 1 → (t = 0 → d ≠ 0) → f ∈ F₂plus J S₂ →
      SideAttach (chainModel J.whole).W f
        ((6 + tpos J.whole J.m₁ + d) % (chainModel J.whole).W.n) t →
      SideAttach (chainModel J.whole).W f pf tf →
      sidePt (chainModel J.whole).W ((6 + tpos J.whole J.m₁ + d) % (chainModel J.whole).W.n) t ≠
        sidePt (chainModel J.whole).W pf tf →
      SideOf (chainModel J.whole) ρ f G →
      0 < θ * ρ * ((sidePt (chainModel J.whole).W
        ((6 + tpos J.whole J.m₁ + d) % (chainModel J.whole).W.n) t).1 -
          (sidePt (chainModel J.whole).W pf tf).1) →
      (∃ c ∈ S₂, f ⊆ c ∧ SideOf (chainModel J.right) ρ c V) →
      RLabel J S₂ G V ∨ Bound (chainModel J.whole) (F₂plus J S₂) G
        ((6 + tpos J.whole J.m₁ : ℕ) : ℝ) ((rL1 J + rL2 J : ℕ) : ℝ) θ
        (off (chainModel J.whole).W.n ((6 + tpos J.whole J.m₁ : ℕ) : ℝ)
          ((((6 + tpos J.whole J.m₁ + d) % (chainModel J.whole).W.n : ℕ) : ℝ) + t)) := by
  have hC := corr_right0 J hP hS₂.2.1 hS₂.1
  have hM := hC.hM
  have hFs : F₂plus J S₂ ⊆ (chainModel J.whole).Adm := hC.hF
  have hg0 : (0 : ℝ) ≤ ((6 + tpos J.whole J.m₁ : ℕ) : ℝ) := Nat.cast_nonneg _
  have hgn : ((6 + tpos J.whole J.m₁ : ℕ) : ℝ) < (chainModel J.whole).W.n := by
    exact_mod_cast hC.hg
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro d t f pf tf hN hd ht0 ht1 hd0 hf hfA hfF hNF hS hori htrack
  set W := (chainModel J.whole).W with hWdef
  set g := 6 + tpos J.whole J.m₁ with hgdef
  set L := rL1 J + rL2 J with hLdef
  have hoN : off W.n (g : ℝ) ((((g + d) % W.n : ℕ) : ℝ) + t) = d + t := hC.off_M hd ht0 ht1
  have hN0 : 0 < off W.n (g : ℝ) ((((g + d) % W.n : ℕ) : ℝ) + t) := by
    rw [hoN]
    rcases ht0.lt_or_eq with h | h
    · have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
      linarith
    · have := hd0 h.symm
      have : (1 : ℝ) ≤ d := by exact_mod_cast Nat.one_le_iff_ne_zero.2 this
      linarith
  have hNL : off W.n (g : ℝ) ((((g + d) % W.n : ℕ) : ℝ) + t) < ((L : ℕ) : ℝ) := by
    rw [hoN]
    have : (d : ℝ) + 1 ≤ ((L : ℕ) : ℝ) := by exact_mod_cast hd
    linarith
  -- the bound through `f`, given a bound (or nothing) at the far end
  have hthrough : (∀ (p : ℕ) (t' : ℝ), p < W.n → t' ∈ Ioo (0 : ℝ) 1 →
      ¬ (chainModel J.whole).IsCut (F₂plus J S₂) (p + t') → (chainModel J.whole).Faces p t' G →
      0 < off W.n (g : ℝ) (p + t') → off W.n (g : ℝ) (p + t') < ((L : ℕ) : ℝ) →
      0 < θ * (off W.n (g : ℝ) (p + t') - off W.n (g : ℝ) (pf + tf)) ∨
        ((L : ℕ) : ℝ) ≤ off W.n (g : ℝ) (pf + tf) ∨ off W.n (g : ℝ) (pf + tf) ≤ 0) →
      Bound (chainModel J.whole) (F₂plus J S₂) G (g : ℝ) ((L : ℕ) : ℝ) θ
        (off W.n (g : ℝ) ((((g + d) % W.n : ℕ) : ℝ) + t)) :=
    fun hpre => chord_bound hM hFs hf hfA hfF hNF hρ hG hS hθ hori hg0 hgn hN0 hNL hpre
  obtain ⟨kF0, kFn⟩ := Corr.key_mem hfF.1 hfF.2.1 hfF.2.2.1
  by_cases hin : 0 < off W.n (g : ℝ) (pf + tf) ∧ off W.n (g : ℝ) (pf + tf) < ((L : ℕ) : ℝ)
  swap
  · right
    refine hthrough fun _ _ _ _ _ _ _ _ => Or.inr ?_
    by_contra hc
    push Not at hc
    exact hin ⟨hc.2, hc.1⟩
  -- the far end is in the right stretch
  obtain ⟨hpf, hoF⟩ := hC.decomp hfF.1 hfF.2.1 hfF.2.2.1
  set d' := dOf W.n g pf with hd'def
  have hd' : d' < L := by
    have h := hin.2
    rw [hoF] at h
    have : (d' : ℝ) < ((L : ℕ) : ℝ) := by linarith [hfF.2.1]
    exact_mod_cast this
  have hin1 := hin.1
  rw [hoF] at hin1
  clear_value d'
  subst hpf
  have hsec' : tf = 0 → d' ≠ 0 ∧ d' ≠ rL1 J := by
    intro htf
    subst htf
    refine ⟨fun h => ?_, far_ne_split J hP hT2 hS₂.2.1 hS₂.1 hd hd' ht0 ht1 hf hfA hfF hNF⟩
    rw [h] at hin1
    simp at hin1
  obtain ⟨c, hc, hfc, hVs⟩ := htrack
  rcases local_step J hP hT2 hS₂ hF hd' hfF.2.1 hfF.2.2.1 hsec' hf hc hfc hfF hρ hG hV hS hVs
    with hRL | ⟨htf0, f', hf', hne, hA', hS', hpart⟩
  · exact Or.inl hRL
  subst htf0
  -- the other end of the partner
  obtain ⟨pb, tb, hB, hBne⟩ := hM.other_attach (hFs hf') hA'
  set Pf := sidePt W ((g + d') % W.n) 0 with hPfdef
  set Pn := sidePt W ((g + d) % W.n) t with hPndef
  set Bp := sidePt W pb tb with hBpdef
  -- orientation of the partner
  obtain ⟨-, hyf, -⟩ := hM.attach_seg (hFs hf) hfA hfF hNF
  obtain ⟨-, hyf', -⟩ := hM.attach_seg (hFs hf') hA' hB (Ne.symm hBne)
  have hPn1 : Pn.1 ≠ Pf.1 := fun h => hNF (Geometry.point_ext h hyf)
  have hB1 : Bp.1 ≠ Pf.1 := fun h => hBne (Geometry.point_ext h hyf'.symm)
  have hopp := tie_opposite hM hFs hf hf' hne hfF hA' hfA.2.2.2.1 hB.2.2.2.1 hPn1 hB1
  have hθρ : θ * ρ * θ * ρ = 1 := by
    rcases hθ with rfl | rfl <;> rcases hρ with rfl | rfl <;> norm_num
  have hori' : 0 < θ * ρ * (Pf.1 - Bp.1) := by
    have h1 : 0 < θ * ρ * (Pn.1 - Pf.1) := hori
    nlinarith [mul_pos h1 h1]
  -- the bound at the far end
  have hfar : RLabel J S₂ G V ∨ Bound (chainModel J.whole) (F₂plus J S₂) G (g : ℝ)
      ((L : ℕ) : ℝ) θ (off W.n (g : ℝ) ((((g + d') % W.n : ℕ) : ℝ) + 0)) := by
    rcases hpart with ⟨c', hc', hfc', hVs'⟩ | hsh
    · -- recursion along the partner
      have hlt : (beyond (F₂plus J S₂) (θ * ρ) Bp).ncard <
          (beyond (F₂plus J S₂) (θ * ρ) Pf).ncard := by
        refine Set.ncard_lt_ncard ?_ (hF.1.subset fun h hh => hh.1)
        refine ⟨fun h ⟨hh, z, hz, hz'⟩ => ⟨hh, z, hz, ?_⟩, fun hsub => ?_⟩
        · have e : θ * ρ * (Pf.1 - z.1) = θ * ρ * (Pf.1 - Bp.1) + θ * ρ * (Bp.1 - z.1) := by
            ring
          rw [e]
          exact add_pos hori' hz'
        · obtain ⟨-, z, hz, hz'⟩ := hsub ⟨hf', Bp, hB.2.2.2.1, hori'⟩
          obtain ⟨hseg', -, -, -, -⟩ := hM.attach_seg (hFs hf') hA' hB (Ne.symm hBne)
          rw [hseg'] at hz
          obtain ⟨s, hs0, hs1, rfl⟩ := Geometry.mem_segment_iff_lerp.1 hz
          simp only [Geometry.lerp_fst] at hz'
          have : θ * ρ * (Bp.1 - (Pf.1 + s * (Bp.1 - Pf.1))) =
              (1 - s) * (θ * ρ * (Bp.1 - Pf.1)) := by ring
          nlinarith
      exact ih _ (lt_of_lt_of_le hlt hN) d' 0 f' pb tb le_rfl hd' le_rfl zero_lt_one
        (fun _ => (hsec' rfl).1) hf' hA' hB (Ne.symm hBne) hS' hori' ⟨c', hc', hfc', hVs'⟩
    · -- the partner ends at the shared vertex
      right
      have hBout := off_shared_out J hP hS₂.2.1 hS₂.1 hB.1 hB.2.1 hB.2.2.1
        (hsh pb tb hB hBne)
      have hoF0 := hC.off_M hd' (t := 0) le_rfl zero_lt_one
      refine chord_bound hM hFs hf' hA' hB (Ne.symm hBne) hρ hG hS' hθ hori' hg0 hgn ?_ ?_
        fun _ _ _ _ _ _ _ _ => Or.inr ?_
      · rw [hoF0]
        have : (1 : ℝ) ≤ d' := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (hsec' rfl).1
        linarith
      · rw [hoF0]
        have : (d' : ℝ) + 1 ≤ ((L : ℕ) : ℝ) := by exact_mod_cast hd'
        linarith
      · by_contra hc
        push Not at hc
        exact hBout ⟨hc.2, hc.1⟩
  rcases hfar with hRL | hbd
  · exact Or.inl hRL
  right
  exact hthrough fun p t' hp ht' hnc hfG h0 hL => Or.inl (hbd p t' hp ht' hnc hfG h0 hL)

/-- **The bound from one chord of a tie.**  Let `f ∈ F₂⁺` be attached at the position `A = (d, 0)`
of the right stretch (`d ≠ 0`) and at a far point `B`, with `G` on its side `ρ` and orientation
`θ`.  If `f` lies in a chord of `S₂` with `V` on its side `ρ`, or `B` is the shared vertex (for
every far attachment), then `V` is a label of `G` or `G` is bounded beyond `A` in direction
`θ`. -/
theorem end_bound (hP : J.P.Simple) (hT2 : TopStrict J.right) {Q : Polygon}
    {S₂ : Set (Set Point)} (hS₂ : (chainModel J.right).ChordFamily Q S₂)
    (hF : (chainModel J.whole).ChordFamily Q (F₂plus J S₂)) {ρ θ : ℝ} (hρ : ρ = 1 ∨ ρ = -1)
    (hθ : θ = 1 ∨ θ = -1) {G V : Set Point}
    (hG : G ∈ (chainModel J.whole).regions (F₂plus J S₂))
    (hV : V ∈ (chainModel J.right).regions S₂) {d : ℕ} (hd : d < rL1 J + rL2 J) (hd0 : d ≠ 0)
    {f : Set Point} (hf : f ∈ F₂plus J S₂)
    (hfA : SideAttach (chainModel J.whole).W f
      ((6 + tpos J.whole J.m₁ + d) % (chainModel J.whole).W.n) 0)
    {pb : ℕ} {tb : ℝ} (hB : SideAttach (chainModel J.whole).W f pb tb)
    (hBne : sidePt (chainModel J.whole).W pb tb ≠ sidePt (chainModel J.whole).W
      ((6 + tpos J.whole J.m₁ + d) % (chainModel J.whole).W.n) 0)
    (hS : SideOf (chainModel J.whole) ρ f G)
    (hori : 0 < θ * ρ * ((sidePt (chainModel J.whole).W
      ((6 + tpos J.whole J.m₁ + d) % (chainModel J.whole).W.n) 0).1 -
        (sidePt (chainModel J.whole).W pb tb).1))
    (htr : (∃ c ∈ S₂, f ⊆ c ∧ SideOf (chainModel J.right) ρ c V) ∨
      ∀ (p' : ℕ) (t' : ℝ), SideAttach (chainModel J.whole).W f p' t' →
        sidePt (chainModel J.whole).W p' t' ≠ sidePt (chainModel J.whole).W
          ((6 + tpos J.whole J.m₁ + d) % (chainModel J.whole).W.n) 0 →
        sidePt (chainModel J.whole).W p' t' = J.shared) :
    RLabel J S₂ G V ∨ Bound (chainModel J.whole) (F₂plus J S₂) G
      ((6 + tpos J.whole J.m₁ : ℕ) : ℝ) ((rL1 J + rL2 J : ℕ) : ℝ) θ
      (off (chainModel J.whole).W.n ((6 + tpos J.whole J.m₁ : ℕ) : ℝ)
        ((((6 + tpos J.whole J.m₁ + d) % (chainModel J.whole).W.n : ℕ) : ℝ) + 0)) := by
  rcases htr with htr | hsh
  · exact half_walk J hP hT2 hS₂ hF hρ hθ hG hV _ d 0 f pb tb le_rfl hd le_rfl zero_lt_one
      (fun _ => hd0) hf hfA hB (Ne.symm hBne) hS hori htr
  right
  have hC := corr_right0 J hP hS₂.2.1 hS₂.1
  have hg0 : (0 : ℝ) ≤ ((6 + tpos J.whole J.m₁ : ℕ) : ℝ) := Nat.cast_nonneg _
  have hgn : ((6 + tpos J.whole J.m₁ : ℕ) : ℝ) < (chainModel J.whole).W.n := by
    exact_mod_cast hC.hg
  have hBout := off_shared_out J hP hS₂.2.1 hS₂.1 hB.1 hB.2.1 hB.2.2.1 (hsh pb tb hB hBne)
  have hoF0 := hC.off_M hd (t := 0) le_rfl zero_lt_one
  refine chord_bound hC.hM hC.hF hf hfA hB (Ne.symm hBne) hρ hG hS hθ hori hg0 hgn ?_ ?_
    fun _ _ _ _ _ _ _ _ => Or.inr ?_
  · rw [hoF0]
    have : (1 : ℝ) ≤ d := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hd0
    linarith
  · rw [hoF0]
    have : (d : ℝ) + 1 ≤ ((rL1 J + rL2 J : ℕ) : ℝ) := by exact_mod_cast hd
    linarith
  · by_contra hc
    push Not at hc
    exact hBout ⟨hc.2, hc.1⟩

/-- A sign making a nonzero quantity positive. -/
theorem exists_sign {ρ r : ℝ} (hρ : ρ = 1 ∨ ρ = -1) (hr : r ≠ 0) :
    ∃ θ : ℝ, (θ = 1 ∨ θ = -1) ∧ 0 < θ * ρ * r := by
  rcases lt_or_gt_of_ne hr with h | h <;> rcases hρ with rfl | rfl
  · exact ⟨-1, Or.inr rfl, by linarith⟩
  · exact ⟨1, Or.inl rfl, by linarith⟩
  · exact ⟨1, Or.inl rfl, by linarith⟩
  · exact ⟨-1, Or.inr rfl, by linarith⟩

/-- **Lemma (E), transition across a fused chord (general form).**  Let `e ∈ F₂⁺`, contained in
`c ∈ S₂`, be attached at a position `A` of the right stretch (not the base or the split vertex),
let `G` (a region of `F₂⁺`) be on the side `ρ` of `e` and `V` (a region of `S₂`) on the side `ρ`
of `c`.  Then every label of `G` is `V`.  No uniqueness of the chord attached at `A` is assumed:
at a tie (collinear pieces meeting at `A`) both chains of pieces are followed. -/
theorem label_side_gen (hP : J.P.Simple) (hT2 : TopStrict J.right) {Q : Polygon}
    {S₂ : Set (Set Point)} (hS₂ : (chainModel J.right).ChordFamily Q S₂)
    (hF : (chainModel J.whole).ChordFamily Q (F₂plus J S₂)) {d : ℕ} (hd : d < rL1 J + rL2 J)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) (hsec : t = 0 → d ≠ 0 ∧ d ≠ rL1 J)
    {e c : Set Point} (he : e ∈ F₂plus J S₂) (hc : c ∈ S₂) (hec : e ⊆ c)
    (heA : SideAttach (chainModel J.whole).W e
      ((6 + tpos J.whole J.m₁ + d) % (chainModel J.whole).W.n) t)
    {ρ : ℝ} (hρ : ρ = 1 ∨ ρ = -1) {G V V' : Set Point}
    (hG : G ∈ (chainModel J.whole).regions (F₂plus J S₂))
    (hV : V ∈ (chainModel J.right).regions S₂) (hV' : V' ∈ (chainModel J.right).regions S₂)
    (hGs : SideOf (chainModel J.whole) ρ e G) (hVs : SideOf (chainModel J.right) ρ c V)
    (hL : RLabel J S₂ G V') : V' = V ∨ (GapLab J S₂ V' ∧ GapLab J S₂ V) := by
  have hC := corr_right0 J hP hS₂.2.1 hS₂.1
  have hM := hC.hM
  have hFs : F₂plus J S₂ ⊆ (chainModel J.whole).Adm := hC.hF
  rcases local_step J hP hT2 hS₂ hF hd ht0 ht1 hsec he hc hec heA hρ hG hV hGs hVs with
    hRL | ⟨rfl, f', hf', hne, hA', hS', hpart⟩
  · exact label_right3 J hP hS₂.2.1 hS₂.1 hG hV' hV hL hRL
  have hd0 : d ≠ 0 := (hsec rfl).1
  set W := (chainModel J.whole).W with hWdef
  set A := (6 + tpos J.whole J.m₁ + d) % W.n with hAdef
  obtain ⟨pb, tb, hB, hBne⟩ := hM.other_attach (hFs he) heA
  obtain ⟨pb', tb', hB', hBne'⟩ := hM.other_attach (hFs hf') hA'
  obtain ⟨-, hy, -⟩ := hM.attach_seg (hFs he) heA hB (Ne.symm hBne)
  obtain ⟨-, hy', -⟩ := hM.attach_seg (hFs hf') hA' hB' (Ne.symm hBne')
  set Pa := sidePt W A 0 with hPadef
  set Bp := sidePt W pb tb with hBpdef
  set Bq := sidePt W pb' tb' with hBqdef
  have h1 : Bp.1 ≠ Pa.1 := fun h => hBne (Geometry.point_ext h hy.symm)
  have h1' : Bq.1 ≠ Pa.1 := fun h => hBne' (Geometry.point_ext h hy'.symm)
  have hopp := tie_opposite hM hFs he hf' hne heA hA' hB.2.2.2.1 hB'.2.2.2.1 h1 h1'
  obtain ⟨θ, hθ, hori⟩ := exists_sign hρ (sub_ne_zero.2 (Ne.symm h1))
  have hθρ : θ * ρ * (θ * ρ) = 1 := by
    rcases hθ with rfl | rfl <;> rcases hρ with rfl | rfl <;> norm_num
  have hori' : 0 < -θ * ρ * (Pa.1 - Bq.1) := by
    have e1 : -θ * ρ * (Pa.1 - Bq.1) = θ * ρ * (Bq.1 - Pa.1) := by ring
    rw [e1]
    have hprod : 0 < (θ * ρ * (Pa.1 - Bp.1)) * (θ * ρ * (Bq.1 - Pa.1)) := by
      have e2 : (θ * ρ * (Pa.1 - Bp.1)) * (θ * ρ * (Bq.1 - Pa.1)) =
          (θ * ρ * (θ * ρ)) * (-((Bp.1 - Pa.1) * (Bq.1 - Pa.1))) := by ring
      rw [e2, hθρ, one_mul]
      linarith
    exact pos_of_mul_pos_right hprod hori.le
  have hθ' : -θ = 1 ∨ -θ = -1 := by rcases hθ with rfl | rfl <;> norm_num
  rcases end_bound J hP hT2 hS₂ hF hρ hθ hG hV hd hd0 he heA hB hBne hGs hori
      (Or.inl ⟨c, hc, hec, hVs⟩) with hRL | hb1
  · exact label_right3 J hP hS₂.2.1 hS₂.1 hG hV' hV hL hRL
  rcases end_bound J hP hT2 hS₂ hF hρ hθ' hG hV hd hd0 hf' hA' hB' hBne' hS' hori' hpart with
    hRL | hb2
  · exact label_right3 J hP hS₂.2.1 hS₂.1 hG hV' hV hL hRL
  exfalso
  obtain ⟨d'', hd'', t'', ht'', hnc, hfG, -⟩ := hL
  have ho := hC.off_M hd'' ht''.1.le ht''.2
  have hpos : 0 < off W.n ((6 + tpos J.whole J.m₁ : ℕ) : ℝ)
      ((((6 + tpos J.whole J.m₁ + d'') % W.n : ℕ) : ℝ) + t'') := by
    rw [ho]; have : (0 : ℝ) ≤ d'' := Nat.cast_nonneg _; linarith [ht''.1]
  have hlt : off W.n ((6 + tpos J.whole J.m₁ : ℕ) : ℝ)
      ((((6 + tpos J.whole J.m₁ + d'') % W.n : ℕ) : ℝ) + t'') < ((rL1 J + rL2 J : ℕ) : ℝ) := by
    rw [ho]; have : (d'' : ℝ) + 1 ≤ ((rL1 J + rL2 J : ℕ) : ℝ) := by exact_mod_cast hd''
    linarith [ht''.2]
  have x1 := hb1 _ t'' (Nat.mod_lt _ hC.n_pos) ht'' hnc hfG hpos hlt
  have x2 := hb2 _ t'' (Nat.mod_lt _ hC.n_pos) ht'' hnc hfG hpos hlt
  linarith

end Walk

end Sweep
