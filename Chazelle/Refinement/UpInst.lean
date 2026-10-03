module

public import Chazelle.Refinement.UpMain
public import Chazelle.Refinement.Main
public import Chazelle.Refinement.DownInst

/-!
# Refinement of the up phase, part 9: the program's up phase

`chz_upMeetsH`: the up-phase template of the program, `chzUpH = upS chzBrute (l41S hook) chzGran
prepMainS`, with calls of `chzMerge`, meets `UpPhaseSpec`'s contract (oracle
`OracleR.lemma36Oracle`) with the log property `UpGood validStep`: the calls decode into the
merges of a run of `Alg.UpRun` whose merges are valid (Lemma 3.5), and the grade table and the top
chain hold its results.
-/

namespace Chazelle.Refinement

open Machine Machine.Stmt Programs Chazelle Chazelle.Core Chazelle.Core.L41 Chazelle.Core.Up
  Chazelle.Hardening.Program

@[expose] public section

/-- **The up phase of the program, observed.** -/
theorem chz_upMeetsH : ∃ κ, MeetsH (callsOf chzMerge) chzUpH phaseBands UpPre
    (UpPost (gradeCtx OracleR.lemma36Oracle)) (fun P _ => κ * (P.n + 1)) (UpGood validStep) := by
  obtain ⟨κM, hMM⟩ := chzMerge_mergeMeets_grade OracleR.lemma36Oracle_valid rfl
  have hSt := stepOK_chzMerge OracleR.lemma36Oracle_valid rfl
  have hLH := l41_meetsH_spec hMM (Step := validStep)
    (fun P W c₀ c₁ k₀ ev hpre e hev => hSt P W c₀ c₁ k₀ hpre e ev hev)
  have hL : L41M OracleR.lemma36Oracle ((L41.l41S hook).fill chzMerge)
      (L41.lvK (κM 4) (ShootCut.κs OracleR.lemma36Oracle) + 400) := hLH.toMeets
  have hsP : NoHook OracleR.lemma36Oracle.prep := noHook_prepMainS
  obtain ⟨K, hK⟩ := up_meetsH (O := OracleR.lemma36Oracle) (Step := validStep)
    noHook_chzBrute noHook_chzGran hsP chzBrute_meets hL chzGran_meets (logH_of_meetsH hLH)
    OracleR.lemma36Oracle_valid
  exact ⟨K, hK⟩

end

end Chazelle.Refinement
