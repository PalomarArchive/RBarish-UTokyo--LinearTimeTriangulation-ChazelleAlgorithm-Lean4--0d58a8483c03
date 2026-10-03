module

public import Chazelle.Core.SweepMachine4L

/-!
# The sweep (WP-D), mirror of `SweepMachine6`

Mirror (sweep with `i = 1`, generated from `SweepMachine6.lean` by exchanging the roles of `C₁` and
`C₂`).
-/

namespace Chazelle.Core

@[expose] public section

open Set Filter Topology Metric
open Chazelle.Chain (SideAttach sideInArc sidePt sideLeft sideCross freeIn regionsIn)
open Chazelle.Visibility (rayPt rayPt_fst rayPt_snd hseg)
open Chazelle.Geometry (lerp point_ext)
open Chazelle.Merge (FreeAt)
open WalkEmbed

namespace Sweep

section Machine

variable (J : Merge.Junction)

/-- **The shot origins of the candidate chords**: a candidate chord of `λ` is seen from an
endpoint of an exit chord of `λ` along it, or from the shared vertex, or from the top of `C₁`. -/
theorem cand_casesL {S₁ : Set (Set Point)} (hS₁ : S₁ ⊆ Merge.augChords J.left) {L : Set Point}
    {h : Set Point} (hh : h ∈ CandL J S₁ L) :
    (∃ c ∈ S₁, Chazelle.Chain.TouchesIn (chainModel J.left).D c L ∧
      ((FreeAt J.whole (Merge.lend c) 1 ∧ h = Merge.shoot J.whole (Merge.lend c) 1) ∨
        (FreeAt J.whole (Merge.rend c) (-1) ∧ h = Merge.shoot J.whole (Merge.rend c) (-1)))) ∨
    (∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ FreeAt J.whole J.shared σ ∧ h = Merge.shoot J.whole J.shared σ) ∨
    (∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ FreeAt J.whole J.left.top σ ∧
      h = Merge.shoot J.whole J.left.top σ) := by
  obtain ⟨hF, hc⟩ := hh
  have hA : h ∈ Merge.augChords J.whole := F₁plus_subset J hS₁ hF
  have hvD : J.shared ∉ J.whole.dom := fun hd =>
    J.whole.not_mem_set_of_mem_dom hd (J.right_set_subset J.shared_mem_right)
  have htD : J.left.top ∉ J.whole.dom := fun hd =>
    J.whole.not_mem_set_of_mem_dom hd (J.left_set_subset J.left.top_mem_set)
  rcases hc with ⟨c, hcS, hhc, htouch⟩ | hv | ht
  · rcases hF with ((⟨c', hc', hfree, rfl⟩ | ⟨c', hc', hfree, rfl⟩) | hsh) | htop
    · have hc'S : c' ∈ S₁ := by simpa using hc'
      have := s2_eq_of_subL J hS₁ hcS hc'S hA hhc (by
        obtain ⟨y, l, r, hH, hy, hceq, hl, -⟩ := Merge.augChords_spec (hS₁ hc'S)
        rw [hl, hceq]
        exact Merge.shoot_subset_pos J.whole hH.lt (fun hd => hH.right_not
          (dom_left J hd hy)))
      subst this
      exact Or.inl ⟨c, hcS, htouch, Or.inl ⟨hfree, rfl⟩⟩
    · have hc'S : c' ∈ S₁ := by simpa using hc'
      have := s2_eq_of_subL J hS₁ hcS hc'S hA hhc (by
        obtain ⟨y, l, r, hH, hy, hceq, -, hr⟩ := Merge.augChords_spec (hS₁ hc'S)
        rw [hr, hceq]
        exact Merge.shoot_subset_neg J.whole hH.lt (fun hd => hH.left_not
          (dom_left J hd hy)))
      subst this
      exact Or.inl ⟨c, hcS, htouch, Or.inr ⟨hfree, rfl⟩⟩
    · obtain ⟨σ, hσ, hfree, rfl⟩ := hsh
      exact Or.inr (Or.inl ⟨σ, hσ, (Merge.freeAt_vertex _ _ _).2 hfree, rfl⟩)
    · obtain ⟨σ, hσ, hfree, rfl⟩ := htop
      have hv : J.whole.vertex (J.left.topIdx) = J.left.top := by
        rw [Merge.Junction.whole_vertex]; rfl
      refine Or.inr (Or.inr ⟨σ, hσ, ?_, ?_⟩)
      · rw [← hv]; exact (Merge.freeAt_vertex _ _ _).2 hfree
      · rw [← hv]; rfl
  · obtain ⟨σ, hσ, hfree, heq⟩ := chord_eq_shoot_of_end J.whole hA hv hvD
    exact Or.inr (Or.inl ⟨σ, hσ, hfree, heq⟩)
  · obtain ⟨σ, hσ, hfree, heq⟩ := chord_eq_shoot_of_end J.whole hA ht htD
    exact Or.inr (Or.inr ⟨σ, hσ, hfree, heq⟩)

end Machine

end Sweep

end

end Chazelle.Core
