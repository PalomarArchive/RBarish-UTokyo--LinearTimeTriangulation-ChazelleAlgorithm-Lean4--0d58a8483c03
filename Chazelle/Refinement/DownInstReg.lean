module

public import Chazelle.Refinement.DownInst
import all Chazelle.Refinement.GranR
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
# Refinement of the down phase: the region contract of the program

* `chzGran_meetsR`: the strengthened contract `GranMR` (`GranularizeSpecR`: the output is a
  contraction of the input) of the program's granularity enforcement `chzGran`, read off
  `granularizeR' buildNF`;
* **`chz_regMeetsH`**: the region contract with its log property (`RegMeetsH`) for the template
  `rgS (pieceS (l41S hook) chzBrute buildStmt chzGran) hook` with calls of `chzMerge`, the merges
  decoding into valid merge events, the grade table decoded by `TableDec`.
-/

namespace Chazelle.Refinement

open Chazelle Chazelle.Core Chazelle.Machine Chazelle.Hardening.Program

theorem dinst_granR : GranularizeSpecR := granularizeR' buildNF

/-- The step constants of the strengthened granularity enforcement. -/
public noncomputable def κGranR : ℕ → ℕ := exists_witness% dinst_granR 1

@[expose] public section

/-- **The granularity enforcement** (`chzGran`), strengthened (`GranularizeSpecR`). -/
theorem chzGran_meetsR : GranMR chzGran κGranR := by
  exists_body dinst_granR 2

/-- **The region contract of `chzLevel`'s region template**, with the log property: the template
`rgS (pieceS (l41S hook) chzBrute buildStmt chzGran) hook`, calls of `chzMerge`, valid merge
events, the grade table decoded by `TableDec`. -/
theorem chz_regMeetsH {O : OracleIface} (hV : O.Valid) (hq : O.query = OracleR.qry) :
    ∃ κ, RegMeetsH O (callsOf chzMerge) (fun P ev => ev.Valid (Qof P)) TableDec
      (DrvG.rgS (DrvP.pieceS (L41.l41S hook) chzBrute BuildRam.buildStmt chzGran) hook) κ := by
  obtain ⟨κM, hMM⟩ := chzMerge_mergeMeets_grade hV hq
  have hSt := stepOK_chzMerge hV hq
  have hL : L41MH O (callsOf chzMerge) (fun P ev => ev.Valid (Qof P)) TableDec (L41.l41S hook)
      (L41.lvK (κM 4) (ShootCut.κs O) + 400) :=
    l41_meetsH_spec hMM (fun P W c₀ c₁ k₀ ev hpre e hev => hSt P W c₀ c₁ k₀ hpre e ev hev)
  exact ⟨_, regMeetsH (tabLocal_tableDec O) hL chzBrute_meets buildStmt_meets chzGran_meetsR
    noHook_chzBrute noHook_buildStmt noHook_chzGran hSt hMM⟩

end

end Chazelle.Refinement
