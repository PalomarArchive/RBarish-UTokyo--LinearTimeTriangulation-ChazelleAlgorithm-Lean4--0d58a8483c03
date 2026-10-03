module

public import Chazelle.Refinement.DownFinal
public import Chazelle.Refinement.DownInst
public import Chazelle.Refinement.DownInstIO
public import Chazelle.Refinement.DownInstReg

/-!
# Refinement, down phase: the instance

**`chzDown_meetsH_inst`**: `chzDown_meetsH` for the oracle of Lemma 3.6
(`OracleR.lemma36Oracle`) and the valid merge steps (`validStep`), with the component contracts
of `DownInst.lean`: the hypothesis `hD` of `refines_of_parts` for `X = gradeCtx lemma36Oracle`.
-/

namespace Chazelle.Refinement

open Machine Chazelle Chazelle.Core Hardening.Program

@[expose] public section

/-- **The program's down phase with its log**, for the oracle of Lemma 3.6. -/
theorem chzDown_meetsH_inst :
    ∃ κ, MeetsH (callsOf chzMerge) chzDownH phaseBands
      (DownPre (gradeCtx OracleR.lemma36Oracle)) DownPost
      (fun P _ => κ * (P.n + 1)) (DownGood validStep chzN₀) := by
  obtain ⟨κR, hRH⟩ := chz_regMeetsH OracleR.lemma36Oracle_valid rfl
  obtain ⟨κc, hκc⟩ := DrvLC.lvCostSpec.2 (κIO + 1)
  exact chzDown_meetsH (Step := validStep) le_rfl transS_meets chzBase_meets
    hostS_meets hRH (tabLocal_tableDec _) xS_meets sortedStmt_meets
    (roundMeetsL_of findS_findOK sortedStmt_meets (gradeCtx_capLocal _) (DrvD.shCost_pos κIO)
      (DrvD.cuCost_pos κIO)) hκc lv_n0_chz

end

end Chazelle.Refinement
