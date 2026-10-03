module

public import Chazelle.Refinement.DownInst
public import Chazelle.Refinement.L41Spec
public import Chazelle.Refinement.Obs
public import Chazelle.Refinement.Template
public import Chazelle.Core.DownPhaseDrvRLvC
public import Chazelle.Core.DownPhaseDrvRSplF
public import Chazelle.Core.DownPhaseDrvHMain
public import Chazelle.Core.DownPhaseDrvXFinal
public import Chazelle.Core.DownPhaseDrvDMain
public import Chazelle.Core.DownPhaseDrvTMain
public import Chazelle.Core.DownPhaseDrvBTopMain
public import Chazelle.Core.DownPhaseDrvBMain
public import Chazelle.Core.DownPhaseDrvLCMain
public import Chazelle.Core.DownPhaseOracleIO
public import Chazelle.Core.OraclePrepMain
public import Chazelle.Hardening.Program.Defs
public meta import Chazelle.Hardening.Program.Extract
import all Chazelle.Core.DownPhaseDrvBMain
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
# Refinement of the down phase: the interior oracles of the restoration rounds

`interior_oracles`: the interior shooter and cutter of `chzLevel` (`IOrc.shI`, `IOrc.cuI`) for the
oracle of Lemma 3.6, read off `IOrc.interiorOracles_of`; `findS_findOK`: the splitting step of the
restoration rounds meets `Restore.FindOK` (the hypothesis of `DrvD.roundsSpec_of`).
-/

namespace Chazelle.Refinement

open Chazelle Chazelle.Core Chazelle.Machine Chazelle.Hardening.Program

theorem dinst_io : DrvR.IntOraclesSpec OracleR.lemma36Oracle :=
  IOrc.interiorOracles_of (ShootCut.shootCutSpec OracleR.lemma36Oracle OracleR.lemma36Oracle_valid)

/-- The cost constant of the interior oracles. -/
public noncomputable def κIO : ℕ := exists_witness% dinst_io 2

@[expose] public section

/-- **The interior oracles** of `chzLevel`'s restoration rounds (`IOrc.shI`, `IOrc.cuI`). -/
theorem interior_oracles :
    ShooterOK (IOrc.shI (ShootCut.shooter OracleR.qry)) DrvR.ioBandsD (DrvR.shCost κIO)
      (gradeCtx OracleR.lemma36Oracle) DrvR.OkInt ∧
    CutterOK (IOrc.cuI ShootCut.cutter) DrvR.ioBandsD (DrvR.cuCost κIO) cutGran
      (gradeCtx OracleR.lemma36Oracle) DrvR.OkInt := by
  exists_body dinst_io 3

/-- **The splitting step of the restoration rounds** of `chzLevel` meets `Restore.FindOK` (the
hypothesis of `DrvD.roundsSpec_of`), with the oracle costs `shCost (κIO + 1)`,
`cuCost (κIO + 1)`. -/
theorem findS_findOK :
    Restore.FindOK (Restore.findS (IOrc.shI (ShootCut.shooter OracleR.qry))
      (IOrc.cuI ShootCut.cutter)) Restore.findκ (DrvR.shCost (κIO + 1)) (DrvR.cuCost (κIO + 1))
      cutGran (gradeCtx OracleR.lemma36Oracle) DrvR.OkInt DrvR.ioBandsD :=
  Restore.findOK_of DrvR.oracleBands_subset_ioBandsD DrvR.bRestore_notin_ioBandsD
    (gradeCtx_capLocal _) (ShootCut.gradeCtx_halves _) (fun _ _ h => Or.inr h) subset_rfl
    subset_rfl
    (IOrc.shooterOK_weaken interior_oracles.1 (fun _ _ h => h) (DrvD.shCost_mono κIO))
    (IOrc.cutterOK_weaken interior_oracles.2 (fun _ _ h => h) (DrvD.cuCost_mono κIO))

end

end Chazelle.Refinement
