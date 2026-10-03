module

public import Chazelle.Core.SweepLocal

/-!
# The sweep (WP-D), part 3: answering a query from its two regions

What remains of a sweep query once the regions of the ray are known.  Let `z` be a query point
with direction `σ`, and let `U₁`, `U₂` be the regions of `S₁` (in the model of `C₁`) and of `S₂`
(in the model of `C₂`) containing the initial part of the ray.  Then the chord of `C = J.whole`
seen from `z` (`Merge.shoot J.whole z σ`, the object of `SeesInWhole`) is determined by the ray
shooter's answers on the arcs of `U₁` and `U₂`:

* `whole_hit_of_regions`: the direction is free for `C`, and the first hit on the union of the
  arcs of `U₁` and of `U₂` is the first hit of `C` (both regions below the tops);
* `whole_hit_of_region_above`: above the top of `C₂` only `U₁` is needed (the hits of the model
  of `C₂` on its slit are never used);
* **safety**: the lists of shot arcs need only *contain* the arcs of `U₁`, `U₂`; adding the arcs
  of any further (possibly wrong) regions never changes the answer, so a sweep only has to
  guarantee that the true region of `S₂` is among its candidates (`firstHit_sandwich` is the
  general principle);
* `freeAt_left_of_whole`, `freeAt_right_of_whole`: freeness for `C` gives freeness for both
  chains.

The remaining task of the sweep is to find `U₂` for the queries whose answer lies on `C₂`
(invariants (A), (B) of pp. 504–507); see the report of WP-D.
-/

namespace Chazelle.Core

@[expose] public section

open Set Filter Topology
open Chazelle.Visibility (rayPt rayPt_fst rayPt_snd)
open Chazelle.Merge (rayHit FreeAt shoot)

namespace Sweep

variable (J : Merge.Junction)

/-- Freeness for `C` gives freeness for `C₁` (below the top of `C₁`). -/
theorem freeAt_left_of_whole {z : Point} (hz : z.2 ≤ J.left.top.2) {σ : ℝ}
    (h : FreeAt J.whole z σ) : FreeAt J.left z σ := by
  rw [freeAt_whole_iff J (hz.trans J.left_top_le)] at h
  filter_upwards [h] with t ht
  by_contra hd
  rcases (Merge.not_mem_dom_iff J.left (p := rayPt z σ t) (by simpa using hz)).1 hd with h' | h'
  · exact h' ht.1
  · exact ht.2.1 h'

/-- Freeness for `C` gives freeness for `C₂` (below the top of `C₂`). -/
theorem freeAt_right_of_whole {z : Point} (hz : z.2 ≤ J.right.top.2) {σ : ℝ}
    (h : FreeAt J.whole z σ) : FreeAt J.right z σ := by
  rw [freeAt_whole_iff J (hz.trans J.right_top_le)] at h
  filter_upwards [h] with t ht
  by_contra hd
  rcases (Merge.not_mem_dom_iff J.right (p := rayPt z σ t) (by simpa using hz)).1 hd with h' | h'
  · exact h' ht.1
  · exact ht.2.2 h'

/-- **The first hit is squeezed**: a set containing a set with first hit `t`, contained in a set
avoided by the ray before `t`, has first hit `t`. -/
theorem firstHit_sandwich {A B E : Set Point} {p : Point} {σ t : ℝ} (hAB : A ⊆ B) (hBE : B ⊆ E)
    (hA : FirstHit A p σ t) (hE : ∀ t', 0 < t' → t' < t → rayPt p σ t' ∉ E) :
    FirstHit B p σ t :=
  ⟨hA.1, hAB hA.2.1, fun t' h1 h2 hB => hE t' h1 h2 (hBE hB)⟩

/-- The arcs of a set of pairs, in a model. -/
def arcsOf (M : Model) (L : List (ℝ × ℝ)) : Set Point := ⋃ ab ∈ L, M.arcSet ab.1 ab.2

/-- **Answering a query from its two regions** (both below the tops).  If the initial part of the
ray from `z` lies in the region `U₁` of `S₁` and in the region `U₂` of `S₂`, and `L₁`, `L₂`
contain the arcs of `U₁` and `U₂` (and possibly any other pairs: safety), then the direction is free for `C` and the first hit of the
ray on the union of these arcs is the first hit of `C`. -/
theorem whole_hit_of_regions (hP : J.P.Simple) {Q : Polygon} {S₁ S₂ : Set (Set Point)}
    (hS₁ : (chainModel J.left).ChordFamily Q S₁) (hS₂ : (chainModel J.right).ChordFamily Q S₂)
    {U₁ U₂ : Set Point} (hU₁ : U₁ ∈ (chainModel J.left).regions S₁)
    (hU₂ : U₂ ∈ (chainModel J.right).regions S₂) {z : Point} (hz₁ : z.2 ≤ J.left.top.2)
    (hz₂ : z.2 ≤ J.right.top.2) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (h₁ : ∀ᶠ t in 𝓝[>] (0 : ℝ), rayPt z σ t ∈ U₁) (h₂ : ∀ᶠ t in 𝓝[>] (0 : ℝ), rayPt z σ t ∈ U₂)
    (L₁ L₂ : List (ℝ × ℝ)) (hL₁' : ∀ a b, (chainModel J.left).IsArc S₁ U₁ a b → (a, b) ∈ L₁)
    (hL₂' : ∀ a b, (chainModel J.right).IsArc S₂ U₂ a b → (a, b) ∈ L₂) :
    FreeAt J.whole z σ ∧
      FirstHit (arcsOf (chainModel J.left) L₁ ∪ arcsOf (chainModel J.right) L₂) z σ
        (J.whole.hitParam z σ) := by
  have hP₁ : J.left.P.Simple := hP
  have hP₂ : J.right.P.Simple := hP
  have hF₁ := firstHit_arcs J.left hP₁ hS₁ hU₁ hz₁ hσ h₁ L₁ hL₁'
  have hF₂ := firstHit_arcs J.right hP₂ hS₂ hU₂ hz₂ hσ h₂ L₂ hL₂'
  have hU₁' : U₁ ⊆ J.left.dom := fun x hx => (Chazelle.Chain.regionsIn_subset hU₁ hx).1
  have hU₂' : U₂ ⊆ J.right.dom := fun x hx => (Chazelle.Chain.regionsIn_subset hU₂ hx).1
  refine ⟨?_, ?_⟩
  · rw [freeAt_whole_iff J (hz₁.trans J.left_top_le)]
    filter_upwards [h₁, h₂] with t ht1 ht2
    exact ⟨J.left.dom_subset_box (hU₁' ht1), J.left.not_mem_set_of_mem_dom (hU₁' ht1),
      J.right.not_mem_set_of_mem_dom (hU₂' ht2)⟩
  · have h := firstHitOpt_union (A := arcsOf (chainModel J.left) L₁)
      (B := arcsOf (chainModel J.right) L₂) (a := some (J.left.hitParam z σ))
      (b := some (J.right.hitParam z σ)) hF₁ hF₂
    have e : J.whole.hitParam z σ = min (J.left.hitParam z σ) (J.right.hitParam z σ) := by
      rw [whole_hitParam_eq_min J (hz₁.trans J.left_top_le) hσ, left_hitParam_eq J hz₁,
        right_hitParam_eq J hz₂]
    rw [e]
    exact h

/-- **Answering a query above the top of `C₂`**: only the region of `S₁` is needed. -/
theorem whole_hit_of_region_above (hP : J.P.Simple) {Q : Polygon} {S₁ : Set (Set Point)}
    (hS₁ : (chainModel J.left).ChordFamily Q S₁) {U₁ : Set Point}
    (hU₁ : U₁ ∈ (chainModel J.left).regions S₁) {z : Point} (hz₁ : z.2 ≤ J.left.top.2)
    (hz₂ : J.right.top.2 < z.2) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (h₁ : ∀ᶠ t in 𝓝[>] (0 : ℝ), rayPt z σ t ∈ U₁) (L₁ : List (ℝ × ℝ))
    (hL₁' : ∀ a b, (chainModel J.left).IsArc S₁ U₁ a b → (a, b) ∈ L₁) :
    FreeAt J.whole z σ ∧ FirstHit (arcsOf (chainModel J.left) L₁) z σ (J.whole.hitParam z σ) := by
  have hP₁ : J.left.P.Simple := hP
  have hF₁ := firstHit_arcs J.left hP₁ hS₁ hU₁ hz₁ hσ h₁ L₁ hL₁'
  have hU₁' : U₁ ⊆ J.left.dom := fun x hx => (Chazelle.Chain.regionsIn_subset hU₁ hx).1
  refine ⟨?_, ?_⟩
  · rw [freeAt_whole_iff J (hz₁.trans J.left_top_le)]
    filter_upwards [h₁] with t ht1
    refine ⟨J.left.dom_subset_box (hU₁' ht1), J.left.not_mem_set_of_mem_dom (hU₁' ht1), ?_⟩
    intro hmem
    have := J.right.snd_le_top_of_mem_set hmem
    simp only [rayPt_snd] at this
    linarith
  · have e : J.whole.hitParam z σ = J.left.hitParam z σ := by
      rw [whole_hitParam_eq_min J (hz₁.trans J.left_top_le) hσ,
        rayHit_eq_empty_of_above J.right hz₂, left_hitParam_eq J hz₁]
      refine min_eq_left ?_
      rw [← left_hitParam_eq J hz₁]
      exact Merge.rayHit_anti (empty_subset _) z hσ
    rw [e]
    exact hF₁

end Sweep

end

end Chazelle.Core
