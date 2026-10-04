module

public import Chazelle.Core.SweepDetect2

/-!
# The sweep (WP-D), part 15: answering queries along chords (gap S4)

The typical query of the fusion starts at an endpoint of a chord of `S₁` and runs along it; its
ray is in no region of `S₁` (and, for a collinear piece of `F₂⁺`, in no region of `F₂⁺`), so
`answer_of_label` does not apply.  The answer is assembled from one first hit per chain:

* `genuine_along_chord`: a ray from an endpoint of an admissible chord along it first leaves the
  domain at the other endpoint (read from the chord record, no shot);
* `genuine_of_region`: a ray starting in a region of a chord family is genuine at the first hit
  of the chain (and `firstHit_arcs` computes it by local shooting);
* `whole_of_genuine`, `whole_of_genuine_above`: the first hit of `C` is the earlier of the first
  hits of `C₁` and `C₂` (only `C₁` above the top of `C₂`), and the direction is free for `C`;
* `answer_of_label_gen`: `answer_of_label` with the part of `C₁` given by any set off the domain of
  `C₁` on which the ray first hits at the first hit of `C₁` (the arcs of the region of the ray, or
  the far end of the chord of `S₁` along the ray).
-/

namespace Chazelle.Core

@[expose] public section

open Set Filter Topology Metric
open Chazelle.Chain (freeIn regionsIn)
open Chazelle.Visibility (rayPt rayPt_fst rayPt_snd)
open Chazelle.Geometry (point_ext)
open Chazelle.Merge (FreeAt)

namespace Sweep

section ChainModel

variable (C : Chain)

/-- **A ray along an admissible chord from one endpoint** first leaves the domain at the other
endpoint. -/
theorem genuine_along_chord {e : Set Point} (he : e ∈ Merge.augChords C) {z : Point}
    (hze : z ∈ e) (hzD : z ∉ C.dom) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {τ : ℝ} (hτ : 0 < τ)
    (hwe : rayPt z σ τ ∈ e) (hwD : rayPt z σ τ ∉ C.dom) : Genuine C z σ τ := by
  obtain ⟨y, l, r, hH, -, rfl, -, -⟩ := Merge.augChords_spec he
  obtain ⟨hzy, hzl, hzr⟩ := hze
  obtain ⟨-, hwl, hwr⟩ := hwe
  simp only [rayPt_fst] at hwl hwr
  have hend : ∀ x : ℝ, l ≤ x → x ≤ r → ((x, y) : Point) ∉ C.dom → x = l ∨ x = r := by
    intro x h1 h2 hx
    rcases h1.lt_or_eq with h1 | h1
    · rcases h2.lt_or_eq with h2 | h2
      · exact absurd (hH.open_mem x h1 h2) hx
      · exact Or.inr h2
    · exact Or.inl h1.symm
  have hz := hend z.1 hzl hzr (by rw [show ((z.1, y) : Point) = z from Prod.ext rfl hzy.symm]; exact hzD)
  have hw := hend (z.1 + σ * τ) hwl hwr (by
    rw [show ((z.1 + σ * τ, y) : Point) = rayPt z σ τ from
      point_ext (by simp [rayPt]) (by simp [rayPt, hzy])]; exact hwD)
  refine ⟨hτ, fun s h0 h1 => ?_, hwD⟩
  rw [show rayPt z σ s = ((z.1 + σ * s, y) : Point) from
    point_ext (by simp [rayPt]) (by simp [rayPt, hzy])]
  have hlr := hH.lt
  apply hH.open_mem <;> rcases hσ with rfl | rfl <;> rcases hz with hz | hz <;>
    rcases hw with hw | hw <;> nlinarith

/-- **A ray starting in a region** is genuine at the first hit of the chain. -/
theorem genuine_of_region {F : Set (Set Point)} {U : Set Point}
    (hU : U ∈ regionsIn C.dom F) {z : Point} (hz : z.2 ≤ C.top.2) {σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) (hini : ∀ᶠ t in 𝓝[>] (0 : ℝ), rayPt z σ t ∈ U) :
    Genuine C z σ (C.hitParam z σ) :=
  (genuine_iff C hz hσ).2 ⟨hini.mono fun _t ht => (Chazelle.Chain.regionsIn_subset hU ht).1, rfl⟩

end ChainModel

section Junction

variable (J : Merge.Junction)

/-- **The first hit of `C` from the first hits of `C₁` and `C₂`** (below both tops). -/
theorem whole_of_genuine {z : Point} (hz₁ : z.2 ≤ J.left.top.2) (hz₂ : z.2 ≤ J.right.top.2)
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {τ₁ τ₂ : ℝ} (h₁ : Genuine J.left z σ τ₁)
    (h₂ : Genuine J.right z σ τ₂) :
    FreeAt J.whole z σ ∧ J.whole.hitParam z σ = min τ₁ τ₂ := by
  obtain ⟨hf₁, he₁⟩ := (genuine_iff J.left hz₁ hσ).1 h₁
  obtain ⟨hf₂, he₂⟩ := (genuine_iff J.right hz₂ hσ).1 h₂
  refine ⟨?_, ?_⟩
  · rw [freeAt_whole_iff J (hz₁.trans J.left_top_le)]
    filter_upwards [hf₁, hf₂] with t ht1 ht2
    exact ⟨J.left.dom_subset_box ht1, J.left.not_mem_set_of_mem_dom ht1,
      J.right.not_mem_set_of_mem_dom ht2⟩
  · rw [whole_hitParam_eq_min J (hz₁.trans J.left_top_le) hσ, left_hitParam_eq J hz₁,
      right_hitParam_eq J hz₂, he₁, he₂]

/-- **The first hit of `C` above the top of `C₂`** is the first hit of `C₁`. -/
theorem whole_of_genuine_above {z : Point} (hz₁ : z.2 ≤ J.left.top.2)
    (hz₂ : J.right.top.2 < z.2) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {τ₁ : ℝ}
    (h₁ : Genuine J.left z σ τ₁) : FreeAt J.whole z σ ∧ J.whole.hitParam z σ = τ₁ := by
  obtain ⟨hf₁, he₁⟩ := (genuine_iff J.left hz₁ hσ).1 h₁
  refine ⟨?_, ?_⟩
  · rw [freeAt_whole_iff J (hz₁.trans J.left_top_le)]
    filter_upwards [hf₁] with t ht1
    refine ⟨J.left.dom_subset_box ht1, J.left.not_mem_set_of_mem_dom ht1, fun hmem => ?_⟩
    have := J.right.snd_le_top_of_mem_set hmem
    simp only [rayPt_snd] at this
    linarith
  · have e : J.whole.hitParam z σ = J.left.hitParam z σ := by
      rw [whole_hitParam_eq_min J (hz₁.trans J.left_top_le) hσ,
        rayHit_eq_empty_of_above J.right hz₂, left_hitParam_eq J hz₁]
      refine min_eq_left ?_
      rw [← left_hitParam_eq J hz₁]
      exact Merge.rayHit_anti (empty_subset _) z hσ
    rw [e, he₁]

/-- **Answering a query from the label, general form**: as `answer_of_label`, with the labels
of the region in any set `Lab` of regions whose arcs are all in `L₂` (the label triple of the
sweep, F2), and with the part of
`C₁` given by any set `A₁` off the domain of `C₁` on which the ray first hits at the first hit of
`C₁` (the arcs of the region of `S₁` of the ray, or the far end of the chord of `S₁` along the
ray, `genuine_along_chord`). -/
theorem answer_of_label_gen (hP : J.P.Simple) {Q : Polygon}
    {S₂ : Set (Set Point)} (hS₂ : (chainModel J.right).ChordFamily Q S₂) {G : Set Point}
    (hG : G ∈ (chainModel J.whole).regions (F₂plus J S₂)) {z : Point}
    (hz₁ : z.2 ≤ J.left.top.2) (hz₂ : z.2 ≤ J.right.top.2) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hG' : ∀ᶠ t in 𝓝[>] (0 : ℝ), rayPt z σ t ∈ G) {A₁ : Set Point}
    (hA₁ : A₁ ⊆ J.left.domᶜ) (hF₁ : FreeAt J.left z σ → FirstHit A₁ z σ (J.left.hitParam z σ))
    {Lab : Set Point → Prop}
    (hlab : ∀ V ∈ (chainModel J.right).regions S₂, RLabel J S₂ G V → Lab V)
    (L₂ : List (ℝ × ℝ))
    (hL₂' : ∀ V, Lab V → ∀ a b, (chainModel J.right).IsArc S₂ V a b → (a, b) ∈ L₂) :
    FreeAt J.whole z σ ∧
      FirstHit (A₁ ∪ arcsOf (chainModel J.right) L₂) z σ (J.whole.hitParam z σ) := by
  have hGd : G ∈ regionsIn J.whole.dom (F₂plus J S₂) := hG
  have hGfree : G ⊆ freeIn J.whole.dom (F₂plus J S₂) := Chazelle.Chain.regionsIn_subset hGd
  have hfree : FreeAt J.whole z σ := hG'.mono fun t ht => (hGfree ht).1
  refine ⟨hfree, ?_⟩
  have hz' : z.2 ≤ J.whole.top.2 := hz₂.trans J.right_top_le
  obtain ⟨hT, hwD, hdom⟩ := Merge.hit_of_freeAt J.whole hz' hσ hfree
  set T := J.whole.hitParam z σ with hTdef
  have hP₂ : J.right.P.Simple := hP
  have hy : ∀ t, (rayPt z σ t).2 = z.2 := fun t => rfl
  have havoid : ∀ t, 0 < t → t < T →
      rayPt z σ t ∉ A₁ ∪ arcsOf (chainModel J.right) L₂ := by
    intro t h0 h1 hmem
    have hx := hdom t h0 h1
    rcases hmem with hm | hm
    · exact hA₁ hm (dom_left J hx (by rw [hy]; exact hz₁))
    · simp only [arcsOf, mem_iUnion] at hm
      obtain ⟨ab, -, hab⟩ := hm
      exact arcSet_subset_compl_dom J.right hP₂ _ _ hab
        (dom_right J hx (by rw [hy]; exact hz₂))
  refine ⟨hT, ?_, havoid⟩
  by_cases hcase : rayPt z σ T ∈ J.right.set ∧ rayPt z σ T ∉ J.left.set
  · obtain ⟨V, hV, hzV, hlV⟩ :=
      query_right J hP hS₂.2.1 hS₂.1 hG hz₂ hσ hG' hcase.1 hcase.2
    have hF₂ := firstHit_arcs J.right hP₂ hS₂ hV hz₂ hσ hzV L₂ (hL₂' V (hlab V hV hlV))
    have hfree₂ : Merge.FreeAt J.right z σ := by
      filter_upwards [hfree] with t ht
      exact dom_right J ht (by rw [hy]; exact hz₂)
    obtain ⟨hT₂, hw₂D, hdom₂⟩ := Merge.hit_of_freeAt J.right hz₂ hσ hfree₂
    have hTT : J.right.hitParam z σ = T := by
      rcases lt_trichotomy (J.right.hitParam z σ) T with h | h | h
      · exact absurd (dom_right J (hdom _ hT₂ h) (by rw [hy]; exact hz₂)) hw₂D
      · exact h
      · exact absurd hcase.1 (J.right.not_mem_set_of_mem_dom (hdom₂ T hT h))
    right
    rw [← hTT]
    exact hF₂.2.1
  · have hfree₁ : Merge.FreeAt J.left z σ := by
      filter_upwards [hfree] with t ht
      exact dom_left J ht (by rw [hy]; exact hz₁)
    have hF₁ := hF₁ hfree₁
    obtain ⟨hT₁, hw₁D, hdom₁⟩ := Merge.hit_of_freeAt J.left hz₁ hσ hfree₁
    have hwD₁ : rayPt z σ T ∉ J.left.dom := by
      intro hmem
      rcases (Merge.not_mem_dom_iff J.whole (p := rayPt z σ T) (by rw [hy]; exact hz')).1 hwD
        with h | h
      · apply h
        rw [← FuseMath.radius_of_P J (C' := J.left) rfl]
        exact J.left.dom_subset_box hmem
      · rw [J.whole_set] at h
        rcases h with h | h
        · exact J.left.not_mem_set_of_mem_dom hmem h
        · exact hcase ⟨h, fun h' => J.left.not_mem_set_of_mem_dom hmem h'⟩
    have hTT : J.left.hitParam z σ = T := by
      rcases lt_trichotomy (J.left.hitParam z σ) T with h | h | h
      · exact absurd (dom_left J (hdom _ hT₁ h) (by rw [hy]; exact hz₁)) hw₁D
      · exact h
      · exact absurd (hdom₁ T hT h) hwD₁
    left
    rw [← hTT]
    exact hF₁.2.1

end Junction

end Sweep

end

end Chazelle.Core
