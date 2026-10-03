module

public import Chazelle.Core.FuseAsmQuery
public import Chazelle.Core.SweepPrimArr

/-!
# WP-F fusion assembly, part 8: queries at points

A point query (the shared vertex, a top, the cap origin) is placed by `arrivalPos`: it reports a
position of the point whose left sector contains the direction, or that there is none.  In the
first case the position, with the height code of the point when `arrivalPos` returns a vertex
position (`code = 0`), is a valid sweep query at the point (`query_of_arr`); in the second the
direction is not free for `C` (`not_free_of_none`), so the query can be dropped.
-/

namespace Chazelle.Core

namespace FuseAsm

@[expose] public section

open Chazelle.Chain (sidePt)

/-- The height code of a query from an `arrivalPos` result `(e', h')`. -/
def qcode (h' hv : ℕ) : ℕ := if h' = 0 then hv + 1 else h'

/-- **A query from an `arrivalPos` result.** -/
theorem query_of_arr (J : Merge.Junction) (Q : Polygon) (i : ℕ) {e' h' ρ hv : ℕ} {z : Point}
    (hA : Sweep.Arrival (chainModel (sideChain J i)).W z (-dirOf ρ) e'
      ((chainModel (sideChain J i)).param Q ⟨e', h'⟩))
    (hhv : (Q.vtx hv).2 = z.2) (hvn : hv < Q.n) (h'n : h' ≤ Q.n)
    (hz2 : z.2 ≤ (sideChain J i).top.2) :
    QueryOK J Q i (e', qcode h' hv, ρ) ∧
      (chainModel (sideChain J i)).pos Q ⟨e', qcode h' hv⟩ = z := by
  set M := chainModel (sideChain J i)
  unfold qcode
  split_ifs with h0
  · subst h0
    have hpar0 : M.param Q ⟨e', 0⟩ = 0 := rfl
    rw [hpar0] at hA
    have hwa : M.wa e' = z := by
      have := hA.2.2.2.1
      rw [← this]; simp [sidePt, Model.wa, Geometry.lerp]
    have hpar : M.param Q ⟨e', hv + 1⟩ = 0 :=
      param_of_vertex M Q e' hv (by rw [hhv, hwa])
    exact queryOK_of_arrival J Q i (h := hv) hA hpar (by omega) hz2
  · obtain ⟨h, rfl⟩ : ∃ h, h' = h + 1 := ⟨h' - 1, by omega⟩
    exact queryOK_of_arrival J Q i (h := h) hA rfl h'n hz2

/-- **No departure position: the direction is not free.** -/
theorem not_free_of_none (J : Merge.Junction) (hP : J.P.Simple) (i : ℕ) {z : Point} {σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) (hz : z ∈ (sideChain J i).set) (hz2 : z.2 ≤ (sideChain J i).top.2)
    (hnone : ∀ p t, ¬ Sweep.Arrival (chainModel (sideChain J i)).W z (-σ) p t) :
    ¬ Merge.FreeAt J.whole z σ := fun hf => by
  obtain ⟨p, t, h⟩ := arrival_of_free J hP i hσ hz hz2 hf
  exact hnone p t h

end

end FuseAsm

end Chazelle.Core
