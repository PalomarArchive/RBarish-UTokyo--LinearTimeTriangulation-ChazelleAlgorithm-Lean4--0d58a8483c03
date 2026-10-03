module

public import Chazelle.Refinement.MergeR
public import Chazelle.Hardening.Program.Defs
public meta import Chazelle.Hardening.Program.Extract
import all Chazelle.Refinement.MergeR
import all Chazelle.Refinement.RestoreR
import all Chazelle.Refinement.GranR
import all Chazelle.Core.BruteMain
import all Chazelle.Core.DownPhaseBaseMain
import all Chazelle.Core.DownPhaseDrvBExpD
import all Chazelle.Core.DownPhaseDrvBLoopMain
import all Chazelle.Core.DownPhaseDrvBRegB
import all Chazelle.Core.DownPhaseDrvBRegC
import all Chazelle.Core.DownPhaseDrvBTopMain
import all Chazelle.Core.DownPhaseDrvDMain
import all Chazelle.Core.DownPhaseDrvGMain
import all Chazelle.Core.DownPhaseDrvGPiece
import all Chazelle.Core.DownPhaseDrvHMain
import all Chazelle.Core.DownPhaseDrvLCMain
import all Chazelle.Core.DownPhaseDrvLSMain
import all Chazelle.Core.DownPhaseDrvLSOf
import all Chazelle.Core.DownPhaseDrvLTMain
import all Chazelle.Core.DownPhaseDrvMain
import all Chazelle.Core.DownPhaseDrvPCalls
import all Chazelle.Core.DownPhaseDrvPMain
import all Chazelle.Core.DownPhaseDrvPOf
import all Chazelle.Core.DownPhaseDrvRLvC
import all Chazelle.Core.DownPhaseDrvRMain
import all Chazelle.Core.DownPhaseDrvRSplF
import all Chazelle.Core.DownPhaseDrvTMain
import all Chazelle.Core.DownPhaseDrvXFinal
import all Chazelle.Core.DownPhaseDrvXMain
import all Chazelle.Core.DownPhaseNFSorted
import all Chazelle.Core.DownPhaseOracleIO
import all Chazelle.Core.FactsL23
import all Chazelle.Core.FuseAsmBuild
import all Chazelle.Core.FuseAsmSpec
import all Chazelle.Core.FuseAsmSweep
import all Chazelle.Core.FuseDeg
import all Chazelle.Core.GranBD
import all Chazelle.Core.GranTop
import all Chazelle.Core.Granularize
import all Chazelle.Core.Lemma41Merge
import all Chazelle.Core.Lemma41Of
import all Chazelle.Core.MainTheorem
import all Chazelle.Core.MergeAsmSpec
import all Chazelle.Core.NFBuildMain
import all Chazelle.Core.NFBuildSpec
import all Chazelle.Core.NFDecompMain
import all Chazelle.Core.OraclePrepMain
import all Chazelle.Core.Output
import all Chazelle.Core.ReductionNow
import all Chazelle.Core.ReductionNow2
import all Chazelle.Core.ReductionNow3
import all Chazelle.Core.ReductionNow4
import all Chazelle.Core.RestoreDrvMain
import all Chazelle.Core.RestoreFindOK
import all Chazelle.Core.RestoreSpecMain
import all Chazelle.Core.Setup
import all Chazelle.Core.ShootCutMain
import all Chazelle.Core.SpecAssembly
import all Chazelle.Core.SweepEvAsm
import all Chazelle.Core.SweepEvGen
import all Chazelle.Core.SweepEvInit5
import all Chazelle.Core.SweepEvKey2Main
import all Chazelle.Core.SweepEvLoopStart
import all Chazelle.Core.SweepEvMain
import all Chazelle.Core.SweepEvOrgs2
import all Chazelle.Core.SweepEvPrep
import all Chazelle.Core.SweepEvRest
import all Chazelle.Core.SweepEvRun2
import all Chazelle.Core.SweepEvStopBrute2
import all Chazelle.Core.SweepEvStopFace4
import all Chazelle.Core.SweepEvStopFin6
import all Chazelle.Core.SweepEvStopFin8
import all Chazelle.Core.SweepEvStopFinS2
import all Chazelle.Core.SweepEvStopLoop
import all Chazelle.Core.SweepEvStopM1C2
import all Chazelle.Core.SweepEvStopM1C5
import all Chazelle.Core.SweepEvStopM2C3
import all Chazelle.Core.SweepEvStopPar
import all Chazelle.Core.SweepEvStopRF
import all Chazelle.Core.SweepEvStopSort6
import all Chazelle.Core.SweepEvWin
import all Chazelle.Core.SweepIoAsm5
import all Chazelle.Core.SweepIoBrute
import all Chazelle.Core.SweepIoCand0Main
import all Chazelle.Core.SweepIoCand0T
import all Chazelle.Core.SweepIoCand1
import all Chazelle.Core.SweepIoCand1B
import all Chazelle.Core.SweepIoCand1Shr
import all Chazelle.Core.SweepIoCand1Tab
import all Chazelle.Core.SweepIoLab0
import all Chazelle.Core.SweepIoLab0A
import all Chazelle.Core.SweepIoLoop
import all Chazelle.Core.SweepIoMain
import all Chazelle.Core.SweepIoQry
import all Chazelle.Core.SweepIoS0CandBsMain
import all Chazelle.Core.SweepIoS0CandFinal
import all Chazelle.Core.SweepIoS0CandInitFull
import all Chazelle.Core.SweepIoS0CandInitMain
import all Chazelle.Core.SweepIoS0CandQ5
import all Chazelle.Core.UpPhaseCost2
import all Chazelle.Core.UpPhaseOf
import all Chazelle.Final.Driver
import all Init.Core
import all Init.Prelude

/-!
# Refinement, part 7: the strengthened contract of the merge procedure `chzMerge`

`mergeSpecR_of` (`MergeR.lean`) proves the strengthened merge contract `MergeSpecR` from the
three component contracts `FuseSpec`, `RestoreSpec`, `GranularizeSpec`, for *some* merge program
(an existential witness).  Here it is read off for the merge procedure of the named program:

* the tactic `chz_merge_r` reduces the proof of the main theorem
  `Chazelle.Core.linearTimeTriangulation` lazily (`Hardening/Program/Extract.lean`, as
  `Correct.lean` does) until the application `MergeAsm.mergeSpec_of hF hR hG` that gives the
  merge contract of the main proof, takes its three (closed) arguments, peels the witnesses
  `mk, κ, cR` off `hR` (the kernel checks that `cR` is `restCR`, i.e. `2^(d₀+1)`), and peels the
  merge program off `mergeSpecR_of hF ⟨mk, κ, hR'⟩ hG`;
* `chzMerge_specR : ∃ κ, MergeSpecRBody chzMergeMk κ`, where `chzMergeMk sh cu` is the merge
  program of `Defs.lean` with shooter `sh` and cutter `cu` (`chzMergeMk_eq`: with the shooter of
  the Lemma 3.6 oracle and the arc cutter it is `chzMerge`).  The kernel checks that the
  extracted program is `chzMergeMk` (by unfolding of the named stage definitions, as for
  `chazelleProgram` in `Correct.lean`).

The `import all` list is that of `Correct.lean` (the theorems on the spine of the main proof),
plus `MergeR.lean`.
-/

namespace Chazelle.Refinement

open Chazelle Chazelle.Core Chazelle.Machine Chazelle.Hardening.Program

@[expose] public section

/-- The merge procedure of the named program, as a function of the shooter and the cutter. -/
def chzMergeMk (sh cu : Stmt) : Stmt :=
  MergeAsm.mergeMk chzFuse
    (fun sh cu => Restore.restoreStmt (Restore.findS sh cu) BuildRam.buildStmt) chzGran sh cu

theorem chzMergeMk_eq : chzMergeMk (ShootCut.shooter OracleR.qry) ShootCut.cutter = chzMerge :=
  rfl

end

open Lean Elab Tactic Meta in
/-- Read the strengthened merge contract of the main proof's merge program (module docstring). -/
meta def chzMergeRProof : MetaM Expr := do
  let args ← (lazyFindArgs (mkConst ``Chazelle.Core.linearTimeTriangulation)
    ``Chazelle.Core.MergeAsm.mergeSpec_of).run' {}
  unless args.size == 3 do throwError "unexpected application of mergeSpec_of"
  -- the strengthened restoration and granularity contracts, from the same components
  let hRw := mkApp2 (mkConst ``Chazelle.Refinement.restoreSpecR_of_find)
    (mkConst ``Chazelle.Core.buildNF) (mkConst ``Chazelle.Core.Restore.findSpec)
  let hGw := mkApp (mkConst ``Chazelle.Refinement.granularizeR') (mkConst ``Chazelle.Core.buildNF)
  let e := mkAppN (mkConst ``Chazelle.Refinement.mergeSpecR_of) #[args[0]!, hRw, hGw]
  let (_, h) ← (lazyPeelN e 1).run' {}
  let h ← instantiateMVars h
  if h.hasFVar || h.hasMVar then throwError "the extracted proof is not closed"
  return h

open Lean Elab Tactic Meta in
/-- `chz_merge_r`: close the goal with the extracted strengthened merge contract. -/
elab "chz_merge_r" : tactic => do
  let h ← chzMergeRProof
  (← getMainGoal).assign h
  replaceMainGoal []

/-- **The strengthened merge contract of `chzMerge`** (read off the main proof). -/
public theorem chzMerge_specR : ∃ κ : ℕ → ℕ, MergeSpecRBody chzMergeMk κ := by
  chz_merge_r

end Chazelle.Refinement
