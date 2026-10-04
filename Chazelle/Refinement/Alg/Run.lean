module

public import Chazelle.Refinement.Alg.Up
public import Chazelle.Refinement.Alg.Down
public import Chazelle.Refinement.Alg.Merge

/-!
# The abstract model: a run of the algorithm

A run of the algorithm as implemented, a variant of Chazelle's (its departures from the paper:
`docs/hardening/refinement-design.md` §7), on the (sheared) polygon `Q` (paper §4,
pp. 516–520): the up phase
(§4.1: canonical submaps of all chains of all grades, Lemma 4.1 for the grades `≥ 7`), whose
grade table `T` and top-chain submap `T (topGrade n) 0` feed the down phase (§4.2, Lemma 4.2:
transition to the interior, then the levels, region by region).  Every merge is one of Lemma 3.5
(`MergeEv.Valid Q`).

* `Run Q`: the grade table and the two merge sequences;
* `Run.merges`: the merge sequence of the run in program order (up phase, then down phase);
* `Run.Valid Q n₀ A`: the up run and the down run (threshold `n₀`) are valid for the merge step
  `MergeEv.Valid Q`, and the down phase starts from the up phase's table and top-chain submap.
-/

namespace Chazelle.Refinement.Alg

open Chazelle Chazelle.Core

@[expose] public section

/-- **A run of the algorithm** on the polygon `Q`: the grade table of the up phase and the merge
sequences of the two phases. -/
structure Run (Q : Polygon) where
  /-- The grade table: `T g i` is the canonical submap of chain `i` of grade `g`. -/
  T : ℕ → ℕ → Set (Set Point)
  /-- The merges of the up phase, in program order. -/
  up : List MergeEv
  /-- The merges of the down phase, in program order. -/
  down : List MergeEv

/-- **The merge sequence of a run**, in program order. -/
def Run.merges {Q : Polygon} (A : Run Q) : List MergeEv := A.up ++ A.down

/-- **A valid run** (threshold `n₀` of the down phase): the up phase computes the table `T` with
the merges `A.up` (`UpRun`, §4.1); the down phase runs from `T` and the submap of the top chain
`T (topGrade n) 0` with the merges `A.down` (`DownRun`, §4.2); every merge is a merge of
Lemma 3.5 (`MergeEv.Valid Q`). -/
def Run.Valid (Q : Polygon) (n₀ : ℕ) (A : Run Q) : Prop :=
  UpRun (MergeEv.Valid Q) Q A.T A.up ∧
    DownRun (MergeEv.Valid Q) Q A.T n₀ (A.T (topGrade Q.n) 0) A.down

end

end Chazelle.Refinement.Alg
