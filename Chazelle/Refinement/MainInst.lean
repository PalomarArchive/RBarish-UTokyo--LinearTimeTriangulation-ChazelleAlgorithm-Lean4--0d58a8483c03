module

public import Chazelle.Refinement.Main
public import Chazelle.Refinement.MachineObs
public import Chazelle.Core.ShearGood
public import Chazelle.Core.ShearInv
public meta import Chazelle.Hardening.Program.Extract
import all Chazelle.Core.Setup
import all Chazelle.Core.Output
import all Chazelle.Final.Driver

/-!
# Refinement, part 12: the contracts of the closed phases, for the concrete statements

The setup (`Setup.prog_meets`), the output phase (`outputSpecH`) and the final stage
(`Final.finalStage`) are proved as existential specifications `∃ s κ, …` whose program witness
is the named statement (`Setup.prog`, `Output.prog`, `Final.finalStmt`).  Their bodies are read
off by `exists_body` (`Hardening/Program/Extract.lean`); the kernel checks them against the
statements below (the witnesses are the named statements).
-/

namespace Chazelle.Refinement

open Chazelle Chazelle.Core Chazelle.Machine Chazelle.Hardening.Program

/-- The contract of the setup, for `Setup.prog`. -/
public theorem setup_meets : ∃ κ : ℕ, Meets Setup.prog phaseBands
    (fun P W _ => GoodEnv P ∧ P.n + 3 ≤ W) SetupPost (fun P _ => κ * (P.n + 1)) := by
  exists_body Chazelle.Core.Setup.prog_meets 1

/-- The contract of the output phase, for `Output.prog`. -/
public theorem output_meets : ∃ κ : ℕ, Meets Output.prog outBands OutPre
    (fun P _ c' => TablesReady (Qof P) c') (fun P _ => κ * (P.n + 1)) := by
  exists_body Chazelle.Core.outputSpecH 1

/-- The contract of the final stage, for `Final.finalStmt`. -/
public theorem final_meets : ∃ C K : ℕ, FinalBody Final.finalStmt C K := by
  exists_body Chazelle.Final.finalStage 1

/-- **The refinement theorem, from the contracts of the up and down phases** (the closed phases,
the shear facts and the program link are discharged): the conclusion of `refines_of_parts`, and
the merge calls of the run of the submitted program `chazelleProgram` (guarded) decode to the
merges of the run `A`, in order, disjoint in time.  **With the program's threshold
`chzN₀ = 2^30 + 2`, polygons with `n < 2^30 + 2` have no down-phase merges** (the down phase goes
straight to the base case); the down-phase content of the theorem concerns `n ≥ 2^30 + 2` only. -/
public theorem chazelleProgram_refines_of (X : MemCtx)
    (hU : ∃ κ, MeetsH (callsOf chzMerge) chzUpH phaseBands UpPre (UpPost X)
      (fun P _ => κ * (P.n + 1)) (UpGood validStep))
    (hD : ∃ κ, MeetsH (callsOf chzMerge) chzDownH phaseBands (DownPre X) DownPost
      (fun P _ => κ * (P.n + 1)) (DownGood validStep chzN₀))
    (hUstep : ∀ (Step : Alg.MergeEv → Prop) Q T evs, Alg.UpRun Step Q T evs → ∀ e ∈ evs, Step e)
    (hDstep : ∀ (Step : Alg.MergeEv → Prop) Q T n₀ Stop evs, Alg.DownRun Step Q T n₀ Stop evs →
      ∀ e ∈ evs, Step e)
    (P : Polygon) (hP : P.Simple) :
    ∃ (W k : ℕ) (cf : Config) (L : List Call) (A : Alg.Run (Qof P)),
      ExecH P W (Exec P W chzMerge) chazelleStmtH initConfig cf k L ∧
      (∀ W' k' cf' L', ExecH P W' (Exec P W' chzMerge) chazelleStmtH initConfig cf' k' L' →
        cf' = cf ∧ k' = k ∧ L' = L) ∧
      A.Valid (Qof P) chzN₀ ∧ List.Forall₂ (MergeObs P) L A.merges ∧
      (∀ ev ∈ A.merges, ev.Valid (Qof P)) ∧ P.Triangulates cf.output ∧
      ∃ L' : List Call, List.Forall₂ (MergeObs P) L' A.merges ∧
        L'.Pairwise (fun x y => x.t + x.k ≤ y.t) ∧
        ∀ x ∈ L', ∃ site, SubAt (Stmt.compile (Hardening.Program.guard chazelleT chzMerge) site)
            chazelleProgram site ∧
          run chazelleProgram P x.t initConfig = some { x.c with pc := site } ∧
          run chazelleProgram P (x.t + x.k) initConfig =
            some { x.c' with
              pc := site + Stmt.codeSize (Hardening.Program.guard chazelleT chzMerge) } := by
  obtain ⟨W, k, cf, L, A, hW, e, hdet, hA, hobs, hval, htri⟩ :=
    refines_of_parts X setup_meets hU hD output_meets final_meets goodShearExists shearInvariance
      hUstep hDstep P hP
  obtain ⟨L', hR, hord, hcalls⟩ := chazelleProgram_calls e (by omega)
  exact ⟨W, k, cf, L, A, e, hdet, hA, hobs, hval, htri, L', forall₂_mergeObs_guard hR hobs, hord,
    hcalls⟩

end Chazelle.Refinement
