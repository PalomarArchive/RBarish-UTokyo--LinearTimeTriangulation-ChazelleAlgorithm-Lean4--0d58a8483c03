module

public import Chazelle.Refinement.DownMain
public import Chazelle.Refinement.Main
public import Chazelle.Core.DownPhaseMathHR1
public import Chazelle.Core.DownPhaseDrvLMMain

/-!
# Refinement, down phase: the contract of the program's down phase

**`chzDown_meetsH`**: the template `chzDownH` of the program's down phase, with the calls of
`chzMerge`, meets the contract of `DownPhaseSpecH (gradeCtx O)` (`DownPre`, `DownPost` of
`Main.lean`) with the log property `DownGood Step chzN₀` (the calls decode into the merges of a
down run of the abstract model), in the shape `refines_of_parts` takes.

It is `down_meetsH` for the program's parts (`chzDownH_eq`), with the closed parts' `NoHook`
(`Template.lean`, `noHook_chzTail`), the proved math (`DownMath.hostR1Spec`,
`DrvLM.levelMathSpec`, `DrvR.lvCnt_le`), and, as hypotheses, the contracts of the concrete
components (the bodies of the existential component specifications, for the explicit programs,
supplied by `DownInst.lean`): the transition, the base case, the host RAM, the extraction, the
sorted build, the restoration rounds, their cost arithmetic (`TailCost`, the threshold
property of `chzN₀`), the region template's contract `RegMeetsH` and the locality of the table
decoding.
-/

namespace Chazelle.Refinement

open Machine Chazelle Chazelle.Core Machine.Stmt Programs DrvR DrvLS
open Hardening.Program

@[expose] public section

/-- The program's down phase as `downS transS (levelT …) chzBase chzN₀`. -/
theorem chzDownH_eq : chzDownH = downS DrvT.transS (levelT DrvH.hostS
    (DrvG.rgS (DrvP.pieceS (L41.l41S hook) chzBrute BuildRam.buildStmt chzGran) hook)
    DrvX.xS DownNF.sortedStmt
    (DrvD.roundsS
      (Restore.findS (IOrc.shI (ShootCut.shooter OracleR.qry)) (IOrc.cuI ShootCut.cutter))
      DownNF.sortedStmt)) chzBase chzN₀ := rfl

/-- **The program's down phase with its log** (the `hD` of `refines_of_parts`). -/
theorem chzDown_meetsH {O : OracleIface} {Step : Polygon → Alg.MergeEv → Prop}
    {κTr κBs κH κR κX κB κo κc : ℕ} {κRd : ℕ → ℕ}
    (hκTr : DrvT.κT ≤ κTr)
    (hTm : Meets DrvT.transS drvBands
      (fun P W c => EnvD (gradeCtx O) P W c ∧
        ∃ C N, TopChain P C ∧ Robust (c.nreg ALLOC) c.nmem (fun m => NFAt m (c.nreg (coreReg 2)) N) ∧
          IsCanonicalNF (chainModel C) (Qof P) N (topGran P.n) 4)
      (fun P _ c' => InvAt lvCnt P c' (topGrade P.n))
      (fun P _ => κTr * (P.n + 1)))
    (hBm : Meets chzBase drvBands
      (fun P W c => EnvD (gradeCtx O) P W c ∧
        ∃ lam, lam ≤ topGrade P.n ∧ (lam < 16 ∨ P.n < chzN₀) ∧ InvAt lvCnt P c lam)
      (fun P _ c' => ∃ N, Robust (c'.nreg ALLOC) c'.nmem (fun m => NFAt m (rd c' bDownDrv 6) N) ∧
        IsNF (interiorModel (Qof P)) (Qof P) N ∧
        N.F (interiorModel (Qof P)) (Qof P) = (interiorModel (Qof P)).Full)
      (fun P _ => κBs * (P.n + 1)))
    (hH : HostMeets DrvH.hostS κH)
    (hRH : RegMeetsH O (callsOf chzMerge) Step TableDec
      (DrvG.rgS (DrvP.pieceS (L41.l41S hook) chzBrute BuildRam.buildStmt chzGran) hook) κR)
    (hTL : TabLocal O TableDec) (hXm : ExtMeets DrvX.xS κX)
    (hB : SortedMeets DownNF.sortedStmt κB)
    (hRd : RoundMeetsL (gradeCtx O) (shCost κo) (cuCost κo) cutGran
      (DrvD.roundsS
        (Restore.findS (IOrc.shI (ShootCut.shooter OracleR.qry)) (IOrc.cuI ShootCut.cutter))
        DownNF.sortedStmt) κRd)
    (hκc : TailCost κo κc)
    (hn₀ : ∀ n, chzN₀ ≤ n → 2 ^ (Cost.ceilBeta (topGrade n) + 13) + 200 ≤ n) :
    ∃ κ, MeetsH (callsOf chzMerge) chzDownH phaseBands (DownPre (gradeCtx O)) DownPost
      (fun P _ => κ * (P.n + 1)) (DownGood Step chzN₀) := by
  rw [chzDownH_eq]
  exact ⟨_, down_meetsH noHook_hostS noHook_xS noHook_chzTail noHook_chzBase hκTr hTm hBm hH hRH hTL
    hXm DownMath.hostR1Spec DrvLM.levelMathSpec hB hRd hκc hn₀ lvCnt_le⟩

end

end Chazelle.Refinement
