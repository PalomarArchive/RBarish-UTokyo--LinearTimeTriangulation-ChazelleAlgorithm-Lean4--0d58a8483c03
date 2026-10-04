module

public import Chazelle.Core.SweepMachine21

/-!
# The sweep (WP-D), mirror prelude for the abstract machine

The facts of the side-`0` machine that are not symmetric under the exchange of `C₁` and `C₂`, in
the form needed by the mirrored files `SweepMachine*L.lean` (side `i = 1`):

* `tpos_secondL`: the tour position of the first copy of the shared vertex from the second one;
* `VNotTopM`, `vnt_iff`: the condition `VNotTop` read from the second copy;
* `sideChain_one`: the chain of side `1` is `C₂`;
* `whole_of_genuineL`, `whole_of_genuine_aboveL`, `answer_of_label_genL`, `answer_two_positionsL`:
  the answer lemmas of `SweepAnswer2`/`SweepAnswer3` with the roles of the two models exchanged.
-/

namespace Chazelle.Core

@[expose] public section

open Set Filter Topology Metric
open Chazelle.Chain (freeIn regionsIn sidePt sideLeft)
open Chazelle.Visibility (rayPt rayPt_fst rayPt_snd)
open Chazelle.Geometry (point_ext)
open Chazelle.Merge (FreeAt)
open WalkEmbed

namespace Sweep

section Machine

variable (J : Merge.Junction)

/-- The tour position of the first copy of the shared vertex from the second one. -/
theorem tpos_secondL : tpos J.whole J.m₁ =
    (tpos J.whole (J.m₁ + 2 * J.m₂) + 2 * J.m₁) % (2 * J.whole.m) := by
  unfold tpos
  have hb := bS_le J.whole
  have hm : J.whole.m = J.m₁ + J.m₂ := rfl
  rw [Nat.mod_add_mod]
  rw [show J.m₁ + 2 * J.m₂ + 2 * J.whole.m - bS J.whole + 2 * J.m₁ =
    (J.m₁ + 2 * J.whole.m - bS J.whole) + 2 * J.whole.m by omega, Nat.add_mod_right]

/-- `VNotTop` read from the second copy of the shared vertex. -/
def VNotTopM : Prop :=
  0 < tpos J.whole (J.m₁ + 2 * J.m₂) ∧
    tpos J.whole (J.m₁ + 2 * J.m₂) + 2 * J.m₁ ≠ 2 * J.whole.m

/-- The two readings of `VNotTop` agree. -/
theorem vnt_iff : VNotTop J ↔ VNotTopM J := by
  have h1 := tpos_lt J.whole J.m₁
  have h2 := tpos_lt J.whole (J.m₁ + 2 * J.m₂)
  have hm : J.whole.m = J.m₁ + J.m₂ := rfl
  have hs := tpos_second J
  have m1 := J.one_le_m₁
  have m2 := J.one_le_m₂
  unfold VNotTop VNotTopM
  by_cases hc : tpos J.whole J.m₁ + 2 * J.m₂ < 2 * J.whole.m
  · rw [Nat.mod_eq_of_lt hc] at hs
    rw [hs]; omega
  · have e : (tpos J.whole J.m₁ + 2 * J.m₂) % (2 * J.whole.m) =
        tpos J.whole J.m₁ + 2 * J.m₂ - 2 * J.whole.m := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [e] at hs
    rw [hs]; omega

/-- The chain of side `1` is `C₂`. -/
theorem sideChain_one : sideChain J 1 = J.right := ite_eq_right one_ne_zero

/-- **The first hit of `C` from the first hits of `C₂` and `C₁`** (below both tops). -/
theorem whole_of_genuineL {z : Point} (hz₁ : z.2 ≤ J.right.top.2) (hz₂ : z.2 ≤ J.left.top.2)
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {τ₁ τ₂ : ℝ} (h₁ : Genuine J.right z σ τ₁)
    (h₂ : Genuine J.left z σ τ₂) :
    FreeAt J.whole z σ ∧ J.whole.hitParam z σ = min τ₁ τ₂ := by
  obtain ⟨hf₁, he₁⟩ := (genuine_iff J.right hz₁ hσ).1 h₁
  obtain ⟨hf₂, he₂⟩ := (genuine_iff J.left hz₂ hσ).1 h₂
  refine ⟨?_, ?_⟩
  · rw [freeAt_whole_iff J (hz₁.trans J.right_top_le)]
    filter_upwards [hf₁, hf₂] with t ht1 ht2
    exact ⟨J.right.dom_subset_box ht1, J.left.not_mem_set_of_mem_dom ht2,
      J.right.not_mem_set_of_mem_dom ht1⟩
  · rw [whole_hitParam_eq_min J (hz₁.trans J.right_top_le) hσ, right_hitParam_eq J hz₁,
      left_hitParam_eq J hz₂, he₁, he₂, min_comm]

/-- **The first hit of `C` above the top of `C₁`** is the first hit of `C₂`. -/
theorem whole_of_genuine_aboveL {z : Point} (hz₁ : z.2 ≤ J.right.top.2)
    (hz₂ : J.left.top.2 < z.2) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {τ₁ : ℝ}
    (h₁ : Genuine J.right z σ τ₁) : FreeAt J.whole z σ ∧ J.whole.hitParam z σ = τ₁ := by
  obtain ⟨hf₁, he₁⟩ := (genuine_iff J.right hz₁ hσ).1 h₁
  refine ⟨?_, ?_⟩
  · rw [freeAt_whole_iff J (hz₁.trans J.right_top_le)]
    filter_upwards [hf₁] with t ht1
    refine ⟨J.right.dom_subset_box ht1, fun hmem => ?_, J.right.not_mem_set_of_mem_dom ht1⟩
    have := J.left.snd_le_top_of_mem_set hmem
    simp only [rayPt_snd] at this
    linarith
  · have e : J.whole.hitParam z σ = J.right.hitParam z σ := by
      rw [whole_hitParam_eq_min J (hz₁.trans J.right_top_le) hσ,
        rayHit_eq_empty_of_above J.left hz₂, right_hitParam_eq J hz₁]
      refine min_eq_right ?_
      rw [← right_hitParam_eq J hz₁]
      exact Merge.rayHit_anti (empty_subset _) z hσ
    rw [e, he₁]

/-- **Answering a query from the label, general form**: as `answer_of_labelL`, with the part of
`C₂` given by any set `A₁` off the domain of `C₂` on which the ray first hits at the first hit of
`C₂` (the arcs of the region of `S₂` of the ray, or the far end of the chord of `S₂` along the
ray, `genuine_along_chord`). -/
theorem answer_of_label_genL (hP : J.P.Simple) (hT1 : TopStrict J.left) {Q : Polygon}
    {S₁ : Set (Set Point)} (hS₁ : (chainModel J.left).ChordFamily Q S₁) {G : Set Point}
    (hG : G ∈ (chainModel J.whole).regions (F₁plus J S₁)) {z : Point}
    (hz₁ : z.2 ≤ J.right.top.2) (hz₂ : z.2 ≤ J.left.top.2) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hG' : ∀ᶠ t in 𝓝[>] (0 : ℝ), rayPt z σ t ∈ G) {A₁ : Set Point}
    (hA₁ : A₁ ⊆ J.right.domᶜ) (hF₁ : FreeAt J.right z σ → FirstHit A₁ z σ (J.right.hitParam z σ))
    {lab : Set Point}
    (hlab : ∀ V ∈ (chainModel J.left).regions S₁, LLabel J S₁ G V → V = lab)
    (L₂ : List (ℝ × ℝ))
    (hL₂' : ∀ a b, (chainModel J.left).IsArc S₁ lab a b → (a, b) ∈ L₂) :
    FreeAt J.whole z σ ∧
      FirstHit (A₁ ∪ arcsOf (chainModel J.left) L₂) z σ (J.whole.hitParam z σ) := by
  have hGd : G ∈ regionsIn J.whole.dom (F₁plus J S₁) := hG
  have hGfree : G ⊆ freeIn J.whole.dom (F₁plus J S₁) := Chazelle.Chain.regionsIn_subset hGd
  have hfree : FreeAt J.whole z σ := hG'.mono fun t ht => (hGfree ht).1
  refine ⟨hfree, ?_⟩
  have hz' : z.2 ≤ J.whole.top.2 := hz₂.trans J.left_top_le
  obtain ⟨hT, hwD, hdom⟩ := Merge.hit_of_freeAt J.whole hz' hσ hfree
  set T := J.whole.hitParam z σ with hTdef
  have hP₂ : J.left.P.Simple := hP
  have hy : ∀ t, (rayPt z σ t).2 = z.2 := fun t => rfl
  have havoid : ∀ t, 0 < t → t < T →
      rayPt z σ t ∉ A₁ ∪ arcsOf (chainModel J.left) L₂ := by
    intro t h0 h1 hmem
    have hx := hdom t h0 h1
    rcases hmem with hm | hm
    · exact hA₁ hm (dom_right J hx (by rw [hy]; exact hz₁))
    · simp only [arcsOf, mem_iUnion] at hm
      obtain ⟨ab, -, hab⟩ := hm
      exact arcSet_subset_compl_dom J.left hP₂ _ _ hab
        (dom_left J hx (by rw [hy]; exact hz₂))
  refine ⟨hT, ?_, havoid⟩
  by_cases hcase : rayPt z σ T ∈ J.left.set ∧ rayPt z σ T ∉ J.right.set
  · obtain ⟨V, hV, hzV, hlV⟩ :=
      query_left J hP hT1 hS₁.2.1 hS₁.1 hG hz₂ hσ hG' hcase.1 hcase.2
    have hVl := hlab V hV hlV
    subst hVl
    have hF₂ := firstHit_arcs J.left hP₂ hS₁ hV hz₂ hσ hzV L₂ hL₂'
    have hfree₂ : Merge.FreeAt J.left z σ := by
      filter_upwards [hfree] with t ht
      exact dom_left J ht (by rw [hy]; exact hz₂)
    obtain ⟨hT₂, hw₂D, hdom₂⟩ := Merge.hit_of_freeAt J.left hz₂ hσ hfree₂
    have hTT : J.left.hitParam z σ = T := by
      rcases lt_trichotomy (J.left.hitParam z σ) T with h | h | h
      · exact absurd (dom_left J (hdom _ hT₂ h) (by rw [hy]; exact hz₂)) hw₂D
      · exact h
      · exact absurd hcase.1 (J.left.not_mem_set_of_mem_dom (hdom₂ T hT h))
    right
    rw [← hTT]
    exact hF₂.2.1
  · have hfree₁ : Merge.FreeAt J.right z σ := by
      filter_upwards [hfree] with t ht
      exact dom_right J ht (by rw [hy]; exact hz₁)
    have hF₁ := hF₁ hfree₁
    obtain ⟨hT₁, hw₁D, hdom₁⟩ := Merge.hit_of_freeAt J.right hz₁ hσ hfree₁
    have hwD₁ : rayPt z σ T ∉ J.right.dom := by
      intro hmem
      rcases (Merge.not_mem_dom_iff J.whole (p := rayPt z σ T) (by rw [hy]; exact hz')).1 hwD
        with h | h
      · apply h
        rw [← FuseMath.radius_of_P J (C' := J.right) rfl]
        exact J.right.dom_subset_box hmem
      · rw [J.whole_set] at h
        rcases h with h | h
        · exact hcase ⟨h, fun h' => J.right.not_mem_set_of_mem_dom hmem h'⟩
        · exact J.right.not_mem_set_of_mem_dom hmem h
    have hTT : J.right.hitParam z σ = T := by
      rcases lt_trichotomy (J.right.hitParam z σ) T with h | h | h
      · exact absurd (dom_right J (hdom _ hT₁ h) (by rw [hy]; exact hz₁)) hw₁D
      · exact h
      · exact absurd (hdom₁ T hT h) hwD₁
    left
    rw [← hTT]
    exact hF₁.2.1


/-- **Positions in both models** (mirror form of `answer_two_positions`). -/
theorem answer_two_positionsL {z : Point} (hz₁ : z.2 ≤ J.right.top.2) (hz₂ : z.2 ≤ J.left.top.2)
    (hP : J.P.Simple) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {p₁ p₂ : ℕ} {t₁ t₂ : ℝ}
    (hp₁ : p₁ < (chainModel J.right).W.n) (ht₁ : 0 ≤ t₁) (ht₁' : t₁ < 1)
    (hpt₁ : sidePt (chainModel J.right).W p₁ t₁ = z)
    (hsec₁ : sideLeft (chainModel J.right).W p₁ t₁ (rayPt z σ 1))
    (hp₂ : p₂ < (chainModel J.left).W.n) (ht₂ : 0 ≤ t₂) (ht₂' : t₂ < 1)
    (hpt₂ : sidePt (chainModel J.left).W p₂ t₂ = z)
    (hsec₂ : sideLeft (chainModel J.left).W p₂ t₂ (rayPt z σ 1)) :
    FreeAt J.whole z σ ∧
      J.whole.hitParam z σ = min (J.right.hitParam z σ) (J.left.hitParam z σ) := by
  obtain ⟨hf, he⟩ := answer_two_positions J hz₂ hz₁ hP hσ hp₂ ht₂ ht₂' hpt₂ hsec₂ hp₁ ht₁ ht₁'
    hpt₁ hsec₁
  exact ⟨hf, by rw [he, min_comm]⟩

end Machine

end Sweep

end

end Chazelle.Core
