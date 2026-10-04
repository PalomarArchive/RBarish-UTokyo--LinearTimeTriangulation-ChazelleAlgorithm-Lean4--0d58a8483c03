module

public import Chazelle.Hardening.Rational.ChazelleRun
public import Chazelle.Hardening.Rational.Certified
public import Chazelle.Hardening.Program.Correct

/-!
# Certified runs of the named Chazelle program on rational inputs

With `chazelleProgram_safe` / `chazelleProgram_correct` (`Program/Correct.lean`), every completed
guarded structured-interpreter run of the named (read-guarded) program on a rational polygon
whose embedding is simple outputs a triangulation, and that output is the output of the safe
run within the named bounds:

* `chazelle_meetsSpec : MeetsSpec chazelleProgram chazelleC chazelleK`;
* `chazelle_qexecStmtG_triangulates` (one run of `chazelleStmt`, guards on the fly) and
  `chazelle_stagesG_triangulates` (five consecutive stage runs, as printed by
  `Checks/ChazelleRun.lean`): `Triangulates`, `SafeRun chazelleProgram … (chazelleK (n+1))
  (chazelleC (n+1)) out`, and the observed `RunsWithin` with the interpreter's counts;
* unguarded variants `chazelleUnguarded_meetsSpec`, `chazelleUnguarded_qexecStmt_triangulates`,
  `chazelleUnguarded_stages_triangulates` (via `chazelleProgramUnguarded_correct`).

The constants `chazelleC`, `chazelleK`, `chazelleCUnguarded` only appear symbolically.
-/

namespace Chazelle

namespace Hardening

namespace Rational

open Exec Machine _root_.Chazelle.Hardening.Program

public section

/-- The named program meets the specification body for its named constants. -/
theorem chazelle_meetsSpec : MeetsSpec chazelleProgram chazelleC chazelleK :=
  chazelleProgram_correct.2.2

/-- The unguarded program meets the specification body for its constants. -/
theorem chazelleUnguarded_meetsSpec :
    MeetsSpec chazelleProgramUnguarded chazelleCUnguarded chazelleK :=
  chazelleProgramUnguarded_correct.2.2

/-- An observed run of the named program on a simple polygon is its safe run. -/
theorem chazelle_safe_of_runsWithin {P : Polygon} (hP : P.Simple) {W S : ℕ}
    {out : List Polygon.Triangle} (hR : RunsWithin chazelleProgram P W S out) :
    P.Triangulates out ∧
      SafeRun chazelleProgram P (chazelleK * (P.n + 1)) (chazelleC * (P.n + 1)) out := by
  obtain ⟨out₀, hS, hT⟩ := chazelleProgram_safe P hP
  obtain rfl := runsWithin_output_unique hR hS.runsWithin
  exact ⟨hT, hS⟩

/-- **A completed guarded run of the named program** on a rational polygon with simple embedding
outputs a triangulation; the output is that of the safe run within the named bounds, and the
observed counts give `RunsWithin`. -/
theorem chazelle_qexecStmtG_triangulates {P : QPolygon} (hP : P.toPolygon.Simple) {limit : ℕ}
    {c' : QConfig} {k w : ℕ} (h : qexecStmtG chazelleT chazelleStmt P qinit limit = .ok c' k w) :
    P.toPolygon.Triangulates c'.output ∧
      SafeRun chazelleProgram P.toPolygon (chazelleK * (P.toPolygon.n + 1))
        (chazelleC * (P.toPolygon.n + 1)) c'.output ∧
      RunsWithin chazelleProgram P.toPolygon w (k + 1) c'.output := by
  have hR := chazelle_runsWithin_of_qexecStmtG h
  exact ⟨(chazelle_safe_of_runsWithin hP hR).1, (chazelle_safe_of_runsWithin hP hR).2, hR⟩

/-- **Five consecutive completed guarded stage runs** of the named program on a rational polygon
with simple embedding: the output triangulates the polygon, it is the output of the safe run
within the named bounds, and the observed summed count gives `RunsWithin`. -/
theorem chazelle_stagesG_triangulates {P : QPolygon} (hP : P.toPolygon.Simple)
    {c₁ c₂ c₃ c₄ c₅ : QConfig} {l₁ l₂ l₃ l₄ l₅ k₁ k₂ k₃ k₄ k₅ w₁ w₂ w₃ w₄ w₅ : ℕ}
    (h₁ : qexecStmtG chazelleT Core.Setup.prog P qinit l₁ = .ok c₁ k₁ w₁)
    (h₂ : qexecStmtG chazelleT chzUp P c₁ l₂ = .ok c₂ k₂ w₂)
    (h₃ : qexecStmtG chazelleT chzDown P c₂ l₃ = .ok c₃ k₃ w₃)
    (h₄ : qexecStmtG chazelleT Core.Output.prog P c₃ l₄ = .ok c₄ k₄ w₄)
    (h₅ : qexecStmtG chazelleT Final.finalStmt P c₄ l₅ = .ok c₅ k₅ w₅) :
    P.toPolygon.Triangulates c₅.output ∧
      SafeRun chazelleProgram P.toPolygon (chazelleK * (P.toPolygon.n + 1))
        (chazelleC * (P.toPolygon.n + 1)) c₅.output ∧
      RunsWithin chazelleProgram P.toPolygon (max w₁ (max w₂ (max w₃ (max w₄ w₅))))
        (k₁ + k₂ + k₃ + k₄ + k₅ + 1) c₅.output := by
  have hR := chazelle_runsWithin_of_stagesG h₁ h₂ h₃ h₄ h₅
  exact ⟨(chazelle_safe_of_runsWithin hP hR).1, (chazelle_safe_of_runsWithin hP hR).2, hR⟩

/-- A completed run of the unguarded program on a simple input outputs a triangulation. -/
theorem chazelleUnguarded_qexecStmt_triangulates {P : QPolygon} (hP : P.toPolygon.Simple)
    {limit : ℕ} {c' : QConfig} {k w : ℕ}
    (h : qexecStmt chazelleStmt P qinit limit = .ok c' k w) :
    P.toPolygon.Triangulates c'.output ∧
      RunsWithin chazelleProgramUnguarded P.toPolygon w (k + 1) c'.output :=
  ⟨(triangulates_of_runsWithin_of_spec chazelleUnguarded_meetsSpec hP
    (chazelleUnguarded_runsWithin_of_qexecStmt h)).1, chazelleUnguarded_runsWithin_of_qexecStmt h⟩

/-- Five consecutive completed stage runs of the unguarded program on a simple input output a
triangulation. -/
theorem chazelleUnguarded_stages_triangulates {P : QPolygon} (hP : P.toPolygon.Simple)
    {c₁ c₂ c₃ c₄ c₅ : QConfig} {l₁ l₂ l₃ l₄ l₅ k₁ k₂ k₃ k₄ k₅ w₁ w₂ w₃ w₄ w₅ : ℕ}
    (h₁ : qexecStmt Core.Setup.prog P qinit l₁ = .ok c₁ k₁ w₁)
    (h₂ : qexecStmt chzUp P c₁ l₂ = .ok c₂ k₂ w₂)
    (h₃ : qexecStmt chzDown P c₂ l₃ = .ok c₃ k₃ w₃)
    (h₄ : qexecStmt Core.Output.prog P c₃ l₄ = .ok c₄ k₄ w₄)
    (h₅ : qexecStmt Final.finalStmt P c₄ l₅ = .ok c₅ k₅ w₅) :
    P.toPolygon.Triangulates c₅.output ∧
      RunsWithin chazelleProgramUnguarded P.toPolygon (max w₁ (max w₂ (max w₃ (max w₄ w₅))))
        (k₁ + k₂ + k₃ + k₄ + k₅ + 1) c₅.output := by
  have hR := chazelleUnguarded_runsWithin_of_stages h₁ h₂ h₃ h₄ h₅
  exact ⟨(triangulates_of_runsWithin_of_spec chazelleUnguarded_meetsSpec hP hR).1, hR⟩

end

end Rational

end Hardening

end Chazelle
