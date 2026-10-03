module

public import Chazelle.Refinement.DownRg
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
# Refinement of the down phase: the concrete components

The contracts of the components of the down phase for the concrete programs of
`chazelleProgram` (`Hardening/Program/Defs.lean`: `chzDown`, `chzLevel`, `chzBase`), with the
oracle of Lemma 3.6 (`OracleR.lemma36Oracle`):

* the closed components (`DrvH.hostS`, `DrvX.xS`, `DownNF.sortedStmt`, the restoration rounds,
  `DrvT.transS`, `chzBase`, `chzBrute`, `BuildRam.buildStmt`, `chzGran`), read off the
  constructive existence proofs by `exists_witness%` / `exists_body`
  (`Hardening/Program/Extract.lean`, as `Correct.lean` does); each extracted program is checked
  by the kernel against the named one;
* the threshold `n₀ = 2^30 + 2` of the levels (`DrvLC.lv_n0`) and the tail constant;
* `tabLocal_tableDec`, `stepOK_chzMerge`: the table decoding and the merge calls (the region
  contract of the program, `chz_regMeetsH`, is in `DownInstReg.lean`).
-/

namespace Chazelle.Refinement

open Chazelle Chazelle.Core Chazelle.Machine Chazelle.Hardening.Program

/-! ## Wrappers (closed statements of the instances on the spine of the main proof) -/

theorem dinst_sorted : ∃ sB κB, DrvR.SortedMeets sB κB := DrvR.sortedMeets_of buildNFSorted

theorem dinst_rounds : ∃ κo, DrvR.RoundsSpec (gradeCtx OracleR.lemma36Oracle) (DrvR.shCost κo)
    (DrvR.cuCost κo) cutGran :=
  DrvD.roundsSpec (IOrc.interiorOracles_of
    (ShootCut.shootCutSpec OracleR.lemma36Oracle OracleR.lemma36Oracle_valid))

theorem dinst_trans : DrvR.TransSpec (gradeCtx OracleR.lemma36Oracle) DrvR.lvCnt :=
  DrvT.transSpec Nat.one_le_two_pow _

theorem dinst_base : DrvR.BaseSpec (gradeCtx OracleR.lemma36Oracle) DrvR.lvCnt (2 ^ 30 + 2) :=
  DrvB.baseSpec_of_regLoop DrvB.regLoopSpec

/-! ## The constants -/

/-- The step constant of the host RAM. -/
public noncomputable def κHost : ℕ := exists_witness% DrvH.hostRamSpec 1
/-- The step constant of the extraction. -/
public noncomputable def κExt : ℕ := exists_witness% DrvX.extractRamSpec 1
/-- The step constant of the sorted normal form. -/
public noncomputable def κSorted : ℕ := exists_witness% dinst_sorted 1
/-- The oracle constant of the restoration rounds. -/
public noncomputable def κOrc : ℕ := exists_witness% dinst_rounds 0
/-- The step constants of the restoration rounds. -/
public noncomputable def κRounds : ℕ → ℕ := exists_witness% dinst_rounds 2
/-- The step constant of the base case. -/
public noncomputable def κBase : ℕ := exists_witness% dinst_base 1
/-- The step constant of brute force. -/
public noncomputable def κBrute : ℕ := exists_witness% brute 1
/-- The step constant of the build. -/
public noncomputable def κBuild : ℕ := exists_witness% buildNF 1
/-- The step constants of the granularity enforcement. -/
public noncomputable def κGran : ℕ → ℕ := exists_witness% granularize 1

@[expose] public section

/-! ## The closed components -/

/-- The step constant of the transition (`DrvT.κT`, the constant of `transS_meets`). -/
def κTrans : ℕ := DrvT.κT

theorem κTrans_le : DrvT.κT ≤ κTrans := le_rfl

theorem κTrans_eq : κTrans = DrvT.κT := rfl

/-- **The host RAM** (`DrvH.hostS`). -/
theorem hostS_meets : DrvR.HostMeets DrvH.hostS κHost := by
  exists_body DrvH.hostRamSpec 2

/-- **The extraction** (`DrvX.xS`). -/
theorem xS_meets : DrvR.ExtMeets DrvX.xS κExt := by
  exists_body DrvX.extractRamSpec 2

/-- **The sorted normal form** (`DownNF.sortedStmt`). -/
theorem sortedStmt_meets : DrvR.SortedMeets DownNF.sortedStmt κSorted := by
  exists_body dinst_sorted 2

/-- **The restoration rounds** of `chzLevel`. -/
theorem roundsS_meets : DrvR.RoundMeets (gradeCtx OracleR.lemma36Oracle) (DrvR.shCost κOrc)
    (DrvR.cuCost κOrc) cutGran
    (DrvD.roundsS (Restore.findS (IOrc.shI (ShootCut.shooter OracleR.qry))
      (IOrc.cuI ShootCut.cutter)) DownNF.sortedStmt) (κRounds) := by
  exists_body dinst_rounds 3

/-- **The transition** (`DrvT.transS`). -/
theorem transS_meets : Meets DrvT.transS DrvR.drvBands
    (fun P W c => DrvR.EnvD (gradeCtx OracleR.lemma36Oracle) P W c ∧
      ∃ C N, TopChain P C ∧ Robust (c.nreg ALLOC) c.nmem (fun m => NFAt m (c.nreg (coreReg 2)) N) ∧
        IsCanonicalNF (chainModel C) (Qof P) N (topGran P.n) 4)
    (fun P _ c' => DrvR.InvAt DrvR.lvCnt P c' (topGrade P.n))
    (fun P _ => DrvT.κT * (P.n + 1)) := by
  exists_body dinst_trans 2

/-- **The base case** (`chzBase`), threshold `2^30 + 2`. -/
theorem chzBase_meets : Meets chzBase DrvR.drvBands
    (fun P W c => DrvR.EnvD (gradeCtx OracleR.lemma36Oracle) P W c ∧
      ∃ lam, lam ≤ topGrade P.n ∧ (lam < 16 ∨ P.n < 2 ^ 30 + 2) ∧ DrvR.InvAt DrvR.lvCnt P c lam)
    (fun P _ c' => ∃ N, Robust (c'.nreg ALLOC) c'.nmem (fun m => NFAt m (rd c' bDownDrv 6) N) ∧
      IsNF (interiorModel (Qof P)) (Qof P) N ∧
      N.F (interiorModel (Qof P)) (Qof P) = (interiorModel (Qof P)).Full)
    (fun P _ => κBase * (P.n + 1)) := by
  exists_body dinst_base 2

/-- **Brute force** (`chzBrute`). -/
theorem chzBrute_meets : DrvP.BruteM chzBrute κBrute := by
  exists_body brute 2

/-- **The build of a normal form** (`BuildRam.buildStmt`). -/
theorem buildStmt_meets : DrvP.BuildM BuildRam.buildStmt κBuild := by
  exists_body buildNF 2

/-- **The granularity enforcement** (`chzGran`). -/
theorem chzGran_meets : DrvP.GranM chzGran κGran := by
  exists_body granularize 2

/-- **The threshold of the levels** (`DrvLC.lv_n0`): `n₀ = 2^30 + 2`. -/
theorem lv_n0_chz : ∀ n, 2 ^ 30 + 2 ≤ n → 2 ^ (Cost.ceilBeta (topGrade n) + 13) + 200 ≤ n := by
  exists_body DrvLC.lv_n0 1

/-! ## The region procedure of `chzLevel`, observed -/

/-- The table decoding (`TableDec`) is local below the allocator. -/
theorem tabLocal_tableDec (O : OracleIface) : TabLocal O TableDec :=
  fun _ _ _ _ _ _ hX he hT => tableDec_local hX he hT

/-- Every call of `chzMerge` from the merge precondition decodes into valid merge events. -/
theorem stepOK_chzMerge {O : OracleIface} (hV : O.Valid) (hq : O.query = OracleR.qry) :
    StepOK chzMerge (gradeCtx O) (fun P ev => ev.Valid (Qof P)) :=
  fun _ _ _ _ _ hpre e ev hev => chzMerge_call_valid_grade hV hq hpre e ev hev


end

end Chazelle.Refinement
