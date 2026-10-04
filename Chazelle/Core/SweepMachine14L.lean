module

public import Chazelle.Core.SweepMachine13L

/-!
# The sweep (WP-D), mirror of `SweepMachine14`

Mirror (sweep with `i = 1`, generated from `SweepMachine14.lean` by exchanging the roles of `C₁` and
`C₂`).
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
theorem start_ptL (hP : J.P.Simple) :
    sidePt (chainModel J.whole).W
      ((6 + tpos J.whole J.m₁ + 0) % (chainModel J.whole).W.n) 0 = J.shared := by
  have hC := corr_right0 J hP (S₂ := ∅) (empty_subset _) finite_empty
  have hd : 0 < rL1 J + rL2 J := by
    rw [rL1_add_rL2]; unfold rlen; have := J.one_le_m₂; split_ifs <;> omega
  rw [hC.sidePt_eq hd 0, Chazelle.Chain.sidePt_zero]
  unfold dq
  rw [ite_eq_left (by
    unfold rL1; have := J.one_le_m₂; have := tpos_lt J.right 0
    have hm : J.right.m = J.m₂ := rfl
    split_ifs <;> omega), add_zero]
  have := walk_tour J.right 0 0 (by have := tpos_lt J.right 0; omega)
  rw [add_zero] at this
  rw [this]
  exact tourV_right_zero J

/-- **A chord of `F₂⁺` attached at the start is a shared chord.** -/
theorem start_chordL (hP : J.P.Simple) {S₁ : Set (Set Point)}
    (hS₁ : S₁ ⊆ Merge.augChords J.left) {e : Set Point} (he : e ∈ F₁plus J S₁)
    (hA : SideAttach (chainModel J.whole).W e
      ((6 + tpos J.whole J.m₁ + 0) % (chainModel J.whole).W.n) 0) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ FreeAt J.whole J.shared σ ∧
      e = Merge.shoot J.whole J.shared σ := by
  have hvD : J.shared ∉ J.whole.dom := fun hd =>
    J.whole.not_mem_set_of_mem_dom hd (J.right_set_subset J.shared_mem_right)
  have hv : J.shared ∈ e := by rw [← start_ptL J hP]; exact hA.2.2.2.1
  exact chord_eq_shoot_of_end J.whole (F₁plus_subset J hS₁ he) hv hvD

/-- **At a vertex key without chords** the label of the region before the key is the label of the
region after it. -/
theorem afterOK_of_noncut_vertexL (hP : J.P.Simple) {S₁ : Set (Set Point)}
    (hS₁ : S₁ ⊆ Merge.augChords J.left) (hS₁f : S₁.Finite) {p : ℕ}
    (hp : p < (chainModel J.whole).W.n)
    (hnc : ¬ (chainModel J.whole).IsCut (F₁plus J S₁) ((p : ℝ) + 0)) {G : Set Point}
    (hG : G ∈ (chainModel J.whole).regions (F₁plus J S₁))
    (hW : BeforeFaces (chainModel J.whole) p 0 G) {L : Set Point} (hV : ValidL J S₁ G L) :
    AfterOKL J S₁ p 0 L := by
  have hM : WalkAx (chainModel J.whole) := FactsChain.walkAx J.whole hP
  have hF : F₁plus J S₁ ⊆ (chainModel J.whole).Adm := F₁plus_subset J hS₁
  have hfin := F₁plus_finite J hS₁f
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
