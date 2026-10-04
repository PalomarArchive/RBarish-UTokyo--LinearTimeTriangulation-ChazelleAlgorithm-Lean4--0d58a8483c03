module

public import Chazelle.Hardening.Rational.StmtInterp
public import Chazelle.Hardening.Program.Defs

/-!
# Running the named Chazelle program through the structured interpreter

The named program is read-guarded:
`chazelleProgram_eq : chazelleProgram = Stmt.compile (guard chazelleT chazelleStmt) 0 ++ [halt]`
(about `5.4 · 10^9` instructions, every hook inlined).  It is never materialised: the guarded
structured interpreter `qexecStmtG chazelleT` (`Chazelle/Hardening/Rational/StmtInterp.lean`)
walks the `Stmt` DAG of `chazelleStmt`, inserting the read guards on the fly, and counts
machine instructions exactly as the compiled code executes them.  The unguarded variant
`chazelleProgramUnguarded = Stmt.compile chazelleStmt 0 ++ [halt]` is run by `qexecStmt`.

Never relies on definitional unfolding of the programs: the statements are rewritten with
`chazelleProgram_eq` / `chazelleProgramUnguarded_eq`.

* `chazelle_runsWithin_of_qexecStmtG`, `chazelle_runsWithin_of_stagesG` (**main**, guarded):
  a completed run (or five consecutive completed stage runs: `Setup.prog`, `chzUp`, `chzDown`,
  `Output.prog`, `Final.finalStmt`) gives `RunsWithin chazelleProgram P.toPolygon W (k + 1) out`.
* `chazelleUnguarded_runsWithin_of_qexecStmt`, `chazelleUnguarded_runsWithin_of_stages`: the same
  for `chazelleProgramUnguarded`.
* `qexecStmt_seq_exec`, `qexecStmtG_seq_exec`: two consecutive runs compose.
-/

namespace Chazelle

namespace Hardening

namespace Rational

open Exec Machine _root_.Chazelle.Hardening.Program

@[expose] public section

theorem qWordsBounded_qinit (W : ℕ) : QWordsBounded W qinit := by
  simp [qinit, initQConfig, QWordsBounded, QConfig.nr, QConfig.nm]

/-- Two consecutive interpreter runs compose. -/
theorem qexecStmt_seq_exec {s t : Stmt} {P : QPolygon} {c c₁ c₂ : QConfig} {l₁ l₂ k₁ k₂ w₁ w₂ : ℕ}
    (h₁ : qexecStmt s P c l₁ = .ok c₁ k₁ w₁) (h₂ : qexecStmt t P c₁ l₂ = .ok c₂ k₂ w₂) {W : ℕ}
    (hW₁ : w₁ ≤ W) (hW₂ : w₂ ≤ W) (hc : QWordsBounded W c) :
    Machine.Exec P.toPolygon W (.seq s t) (toConfig c) (toConfig c₂) (k₁ + k₂) := by
  have e₁ := qexecStmt_exec h₁ hW₁ hc
  exact Machine.Exec.seq e₁ (qexecStmt_exec h₂ hW₂ ((wordsBounded_toConfig W c₁).1 e₁.wb_right))

/-- Two consecutive guarded interpreter runs compose. -/
theorem qexecStmtG_seq_exec {g : ℕ} {s t : Stmt} {P : QPolygon} {c c₁ c₂ : QConfig}
    {l₁ l₂ k₁ k₂ w₁ w₂ : ℕ}
    (h₁ : qexecStmtG g s P c l₁ = .ok c₁ k₁ w₁) (h₂ : qexecStmtG g t P c₁ l₂ = .ok c₂ k₂ w₂)
    {W : ℕ} (hW₁ : w₁ ≤ W) (hW₂ : w₂ ≤ W) (hc : QWordsBounded W c) :
    Machine.Exec P.toPolygon W (guard g (.seq s t)) (toConfig c) (toConfig c₂) (k₁ + k₂) := by
  have e₁ := qexecStmtG_exec h₁ hW₁ hc
  rw [Program.guard]
  exact Machine.Exec.seq e₁ (qexecStmtG_exec h₂ hW₂ ((wordsBounded_toConfig W c₁).1 e₁.wb_right))

/-- The five stages of `chazelleStmt`. -/
theorem chazelleStmt_eq :
    chazelleStmt = .seq (.seq Core.Setup.prog (.seq chzUp (.seq chzDown Core.Output.prog)))
      Final.finalStmt := rfl

/-- The guards distribute over the five stages. -/
theorem guard_chazelleStmt (g : ℕ) :
    guard g chazelleStmt = .seq (.seq (guard g Core.Setup.prog) (.seq (guard g chzUp)
      (.seq (guard g chzDown) (guard g Core.Output.prog)))) (guard g Final.finalStmt) := by
  rw [chazelleStmt_eq]
  simp only [Program.guard]

/-! ## The named (read-guarded) program -/

/-- **The named program, run by the guarded structured interpreter.** -/
theorem chazelle_runsWithin_of_qexecStmtG {P : QPolygon} {limit : ℕ} {c' : QConfig} {k w : ℕ}
    (h : qexecStmtG chazelleT chazelleStmt P qinit limit = .ok c' k w) :
    RunsWithin chazelleProgram P.toPolygon w (k + 1) c'.output := by
  rw [chazelleProgram_eq]
  exact qexecStmtG_runsWithin h

/-- **The named program, run stage by stage** (guards inserted on the fly).  Five consecutive
completed stage runs give `RunsWithin chazelleProgram` with the summed instruction count plus
one (the final `halt`), the largest of the five maximal writes as word bound, and the output of
the last stage. -/
theorem chazelle_runsWithin_of_stagesG {P : QPolygon}
    {c₁ c₂ c₃ c₄ c₅ : QConfig} {l₁ l₂ l₃ l₄ l₅ k₁ k₂ k₃ k₄ k₅ w₁ w₂ w₃ w₄ w₅ : ℕ}
    (h₁ : qexecStmtG chazelleT Core.Setup.prog P qinit l₁ = .ok c₁ k₁ w₁)
    (h₂ : qexecStmtG chazelleT chzUp P c₁ l₂ = .ok c₂ k₂ w₂)
    (h₃ : qexecStmtG chazelleT chzDown P c₂ l₃ = .ok c₃ k₃ w₃)
    (h₄ : qexecStmtG chazelleT Core.Output.prog P c₃ l₄ = .ok c₄ k₄ w₄)
    (h₅ : qexecStmtG chazelleT Final.finalStmt P c₄ l₅ = .ok c₅ k₅ w₅) :
    RunsWithin chazelleProgram P.toPolygon (max w₁ (max w₂ (max w₃ (max w₄ w₅))))
      (k₁ + k₂ + k₃ + k₄ + k₅ + 1) c₅.output := by
  obtain ⟨W, hW⟩ : ∃ W, W = max w₁ (max w₂ (max w₃ (max w₄ w₅))) := ⟨_, rfl⟩
  rw [← hW]
  have b₁ : w₁ ≤ W := by rw [hW]; omega
  have b₂ : w₂ ≤ W := by rw [hW]; omega
  have b₃ : w₃ ≤ W := by rw [hW]; omega
  have b₄ : w₄ ≤ W := by rw [hW]; omega
  have b₅ : w₅ ≤ W := by rw [hW]; omega
  have e₁ := qexecStmtG_exec h₁ b₁ (qWordsBounded_qinit W)
  have q₁ : QWordsBounded W c₁ := (wordsBounded_toConfig W c₁).1 e₁.wb_right
  have e₂ := qexecStmtG_exec h₂ b₂ q₁
  have q₂ : QWordsBounded W c₂ := (wordsBounded_toConfig W c₂).1 e₂.wb_right
  have e₃ := qexecStmtG_exec h₃ b₃ q₂
  have q₃ : QWordsBounded W c₃ := (wordsBounded_toConfig W c₃).1 e₃.wb_right
  have e₄ := qexecStmtG_exec h₄ b₄ q₃
  have q₄ : QWordsBounded W c₄ := (wordsBounded_toConfig W c₄).1 e₄.wb_right
  have e₅ := qexecStmtG_exec h₅ b₅ q₄
  have e := Machine.Exec.seq (Machine.Exec.seq e₁ (Machine.Exec.seq e₂ (Machine.Exec.seq e₃ e₄))) e₅
  rw [← guard_chazelleStmt, toConfig_qinit] at e
  have hk : k₁ + k₂ + k₃ + k₄ + k₅ = k₁ + (k₂ + (k₃ + k₄)) + k₅ := by omega
  rw [hk, chazelleProgram_eq]
  exact runsWithin_of_exec e

/-! ## The unguarded program -/

/-- The unguarded program, run by the structured interpreter. -/
theorem chazelleUnguarded_runsWithin_of_qexecStmt {P : QPolygon} {limit : ℕ} {c' : QConfig}
    {k w : ℕ} (h : qexecStmt chazelleStmt P qinit limit = .ok c' k w) :
    RunsWithin chazelleProgramUnguarded P.toPolygon w (k + 1) c'.output := by
  rw [chazelleProgramUnguarded_eq]
  exact qexecStmt_runsWithin h

/-- The unguarded program, run stage by stage. -/
theorem chazelleUnguarded_runsWithin_of_stages {P : QPolygon}
    {c₁ c₂ c₃ c₄ c₅ : QConfig} {l₁ l₂ l₃ l₄ l₅ k₁ k₂ k₃ k₄ k₅ w₁ w₂ w₃ w₄ w₅ : ℕ}
    (h₁ : qexecStmt Core.Setup.prog P qinit l₁ = .ok c₁ k₁ w₁)
    (h₂ : qexecStmt chzUp P c₁ l₂ = .ok c₂ k₂ w₂)
    (h₃ : qexecStmt chzDown P c₂ l₃ = .ok c₃ k₃ w₃)
    (h₄ : qexecStmt Core.Output.prog P c₃ l₄ = .ok c₄ k₄ w₄)
    (h₅ : qexecStmt Final.finalStmt P c₄ l₅ = .ok c₅ k₅ w₅) :
    RunsWithin chazelleProgramUnguarded P.toPolygon (max w₁ (max w₂ (max w₃ (max w₄ w₅))))
      (k₁ + k₂ + k₃ + k₄ + k₅ + 1) c₅.output := by
  obtain ⟨W, hW⟩ : ∃ W, W = max w₁ (max w₂ (max w₃ (max w₄ w₅))) := ⟨_, rfl⟩
  rw [← hW]
  have b₁ : w₁ ≤ W := by rw [hW]; omega
  have b₂ : w₂ ≤ W := by rw [hW]; omega
  have b₃ : w₃ ≤ W := by rw [hW]; omega
  have b₄ : w₄ ≤ W := by rw [hW]; omega
  have b₅ : w₅ ≤ W := by rw [hW]; omega
  have e₁ := qexecStmt_exec h₁ b₁ (qWordsBounded_qinit W)
  have q₁ : QWordsBounded W c₁ := (wordsBounded_toConfig W c₁).1 e₁.wb_right
  have e₂ := qexecStmt_exec h₂ b₂ q₁
  have q₂ : QWordsBounded W c₂ := (wordsBounded_toConfig W c₂).1 e₂.wb_right
  have e₃ := qexecStmt_exec h₃ b₃ q₂
  have q₃ : QWordsBounded W c₃ := (wordsBounded_toConfig W c₃).1 e₃.wb_right
  have e₄ := qexecStmt_exec h₄ b₄ q₃
  have q₄ : QWordsBounded W c₄ := (wordsBounded_toConfig W c₄).1 e₄.wb_right
  have e₅ := qexecStmt_exec h₅ b₅ q₄
  have e := Machine.Exec.seq (Machine.Exec.seq e₁ (Machine.Exec.seq e₂ (Machine.Exec.seq e₃ e₄))) e₅
  rw [← chazelleStmt_eq, toConfig_qinit] at e
  have hk : k₁ + k₂ + k₃ + k₄ + k₅ = k₁ + (k₂ + (k₃ + k₄)) + k₅ := by omega
  rw [hk, chazelleProgramUnguarded_eq]
  exact runsWithin_of_exec e

end

end Rational

end Hardening

end Chazelle
