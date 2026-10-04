module

public import Chazelle.Refinement.MainInst
public import Chazelle.Refinement.UpInst
public import Chazelle.Refinement.DownFinalInst

/-!
# The merge-level refinement theorem

**`chazelleProgram_refines`**: for every simple polygon `P`, the run of the submitted program
`chazelleProgram` is, at the granularity of merges, a run of the abstract model `Alg` on `Qof P`
(`docs/hardening/refinement-design.md`).  `Alg` is written from the paper with the departures of
the implementation built in (design §7); the theorem has no cost content:

* the run of the template `chazelleStmtH` (the program with a marker at every call site of the
  merge procedure `chzMerge`; `chazelleStmtH_fill : chazelleStmtH.fill chzMerge = chazelleStmt`)
  exists and is unique, together with its log `L` of merge calls (for every word bound);
* there is an `Alg.Run` `A` on `Qof P`, valid (`Alg.Run.Valid`: the up phase is an `Alg.UpRun`
  whose table feeds an `Alg.DownRun` from the top chain's submap), whose merge list `A.merges`
  (up phase, then down phase, in program order) is the decoding of `L`, call by call
  (`List.Forall₂ (MergeObs P)`), and every merge of it is a merge of the paper (`MergeEv.Valid`,
  Lemma 3.5: fusion with glue chords, restoration rounds, contraction to a canonical submap);
* the output triangulates `P`;
* the same merges are calls of the guarded code of `chzMerge` inside `chazelleProgram`: each
  call starts and ends at configurations of `run chazelleProgram P` (at the placement `site` of
  that copy of the code), the calls are ordered and disjoint in time, and their decodings are
  `A.merges`.

**Scope (review finding R1).**  The named program's down phase runs its level recursion only for
`n ≥ chzN₀ = 2^30 + 2`; for smaller polygons (every realistic input) the down phase goes straight
to its base case, `Alg.DownRun` is `Levels.stop`, and all observed merges are up-phase merges
(Lemma 4.1's merge trees, grades `≥ 7`).
-/

namespace Chazelle.Refinement

open Chazelle.Machine Chazelle.Core Chazelle.Hardening.Program

@[expose] public section

/-- The configuration `c` with the program counter set to `p` (`{ c with pc := p }`). -/
def _root_.Chazelle.Config.atPc (c : Config) (p : ℕ) : Config := { c with pc := p }

/-- **The merge-level refinement theorem** for the submitted program `chazelleProgram`. -/
theorem chazelleProgram_refines (P : Polygon) (hP : P.Simple) :
    ∃ (W k : ℕ) (cf : Config) (L : List Call) (A : Alg.Run (Qof P)),
      ExecH P W (Exec P W chzMerge) chazelleStmtH initConfig cf k L ∧
      (∀ W' k' cf' L', ExecH P W' (Exec P W' chzMerge) chazelleStmtH initConfig cf' k' L' →
        cf' = cf ∧ k' = k ∧ L' = L) ∧
      A.Valid (Qof P) chzN₀ ∧ List.Forall₂ (MergeObs P) L A.merges ∧
      (∀ ev ∈ A.merges, ev.Valid (Qof P)) ∧ P.Triangulates cf.output ∧
      ∃ L' : List Call, List.Forall₂ (MergeObs P) L' A.merges ∧
        L'.Pairwise (fun x y => x.t + x.k ≤ y.t) ∧
        ∀ x ∈ L', ∃ site, SubAt (Stmt.compile (guard chazelleT chzMerge) site)
            chazelleProgram site ∧
          run chazelleProgram P x.t initConfig = some (x.c.atPc site) ∧
          run chazelleProgram P (x.t + x.k) initConfig =
            some (x.c'.atPc (site + Stmt.codeSize (guard chazelleT chzMerge))) :=
  chazelleProgram_refines_of (gradeCtx OracleR.lemma36Oracle) chz_upMeetsH chzDown_meetsH_inst
    (fun _ _ _ _ h => Alg.UpRun.forall_step h)
    (fun _ _ _ _ _ _ h => Alg.DownRun.forall_step h) P hP

end

end Chazelle.Refinement
