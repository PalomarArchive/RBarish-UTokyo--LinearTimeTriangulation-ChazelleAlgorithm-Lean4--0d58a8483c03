module

public import Chazelle.Core.SweepMachine13

/-!
# The sweep (WP-D), part 30: the abstract machine, the start of the `C₁` part

* `start_pt`: the first position of the left stretch is the shared vertex.
* `start_chord`: a chord of `F₂⁺` attached there is a shared chord (the RAM precomputes them).
* `afterOK_of_noncut_vertex`: at a vertex key without chords the label passes from the region
  before the key to the region after it (the start without shared chords, `valid_start`).
-/

namespace Chazelle.Core

@[expose] public section

open Set Filter Topology Metric
open Chazelle.Chain (SideAttach sideInArc sidePt sideLeft sideCross freeIn regionsIn)
open Chazelle.Visibility (rayPt rayPt_fst rayPt_snd hseg)
open Chazelle.Merge (FreeAt)
open WalkEmbed

namespace Sweep

section Machine

variable (J : Merge.Junction)

/-- **The first position of the left stretch is the shared vertex.** -/
theorem start_pt (hP : J.P.Simple) :
    sidePt (chainModel J.whole).W
      ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) + 0) % (chainModel J.whole).W.n) 0 = J.shared := by
  have hC := corr_left0 J hP (S₁ := ∅) (empty_subset _) finite_empty
  have hd : 0 < lL1 J + lL2 J := by
    rw [lL1_add_lL2]; unfold llen; have := J.one_le_m₁; split_ifs <;> omega
  rw [hC.sidePt_eq hd 0, Chazelle.Chain.sidePt_zero]
  unfold dq
  rw [ite_eq_left (by
    unfold lL1; have := J.one_le_m₁; have := tpos_lt J.left J.m₁
    have hm : J.left.m = J.m₁ := rfl
    split_ifs <;> omega), add_zero]
  have := walk_tour J.left J.m₁ 0 (by have := tpos_lt J.left J.m₁; omega)
  rw [add_zero] at this
  rw [this]
  exact tourV_left_zero J

/-- **A chord of `F₂⁺` attached at the start is a shared chord.** -/
theorem start_chord (hP : J.P.Simple) {S₂ : Set (Set Point)}
    (hS₂ : S₂ ⊆ Merge.augChords J.right) {e : Set Point} (he : e ∈ F₂plus J S₂)
    (hA : SideAttach (chainModel J.whole).W e
      ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) + 0) % (chainModel J.whole).W.n) 0) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ FreeAt J.whole J.shared σ ∧
      e = Merge.shoot J.whole J.shared σ := by
  have hvD : J.shared ∉ J.whole.dom := fun hd =>
    J.whole.not_mem_set_of_mem_dom hd (J.left_set_subset J.shared_mem_left)
  have hv : J.shared ∈ e := by rw [← start_pt J hP]; exact hA.2.2.2.1
  exact chord_eq_shoot_of_end J.whole (F₂plus_subset J hS₂ he) hv hvD

/-- **At a vertex key without chords** the label of the region before the key is the label of the
region after it. -/
theorem afterOK_of_noncut_vertex (hP : J.P.Simple) {S₂ : Set (Set Point)}
    (hS₂ : S₂ ⊆ Merge.augChords J.right) (hS₂f : S₂.Finite) {p : ℕ}
    (hp : p < (chainModel J.whole).W.n)
    (hnc : ¬ (chainModel J.whole).IsCut (F₂plus J S₂) ((p : ℝ) + 0)) {G : Set Point}
    (hG : G ∈ (chainModel J.whole).regions (F₂plus J S₂))
    (hW : BeforeFaces (chainModel J.whole) p 0 G) {L : Set Point} (hV : Valid J S₂ G L) :
    AfterOK J S₂ p 0 L := by
  have hM : WalkAx (chainModel J.whole) := FactsChain.walkAx J.whole hP
  have hF : F₂plus J S₂ ⊆ (chainModel J.whole).Adm := F₂plus_subset J hS₂
  have hfin := F₂plus_finite J hS₂f
  intro G' hG' hW'
  obtain ⟨ε, hε, hε1, hacross⟩ := faces_across hM hF hfin hp hnc
  obtain ⟨δ, hδ, hW1⟩ := hW'
  obtain ⟨δ', hδ', -, hW2⟩ := hW
  set s := min (min δ δ') ε / 2 with hs
  have hm : 0 < min (min δ δ') ε := lt_min (lt_min hδ hδ') hε
  have hs0 : 0 < s := by linarith
  have hsδ : s < δ := by
    have := min_le_left (min δ δ') ε; have := min_le_left δ δ'; linarith
  have hsδ' : s < δ' := by
    have := min_le_left (min δ δ') ε; have := min_le_right δ δ'; linarith
  have hsε : s < ε := by have := min_le_right (min δ δ') ε; linarith
  have hs1 : s < 1 := by linarith
  have hf1 := hW1 s hs0 hsδ (by linarith)
  have hf2 := hW2 rfl s hs0 hsδ'
  have := ((hacross s s hs0 hsε hs0 hsε).2.2 G' G hG' hG (by simpa using hf1) hf2)
  rw [this]
  exact hV

end Machine

end Sweep

end

end Chazelle.Core
