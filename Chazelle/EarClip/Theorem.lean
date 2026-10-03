module

public import Chazelle.EarClip.RamMain

/-!
# The end-to-end theorem: a polynomial-time RAM triangulator

`earClipProgram = compile earClipStmt 0 ++ [halt]` is a fixed program for the exact real RAM
of `Chazelle/Spec.lean`.  On every simple polygon `P` with `n` vertices it halts within
`70 * (n + 1) ^ 3` steps, its natural words never exceed `1 * (n + 1)`, and its output
`earClip P` triangulates `P` (`earClipProgram_triangulates`).

`PolynomialTimeTriangulation d` is the target statement `LinearTimeTriangulation` with the
step bound `C * (n + 1)` replaced by `C * (n + 1) ^ d`; `polynomialTimeTriangulation_three`
establishes it for `d = 3`, and `linearTimeTriangulation_iff` records that the target is
exactly the case `d = 1`.
-/

namespace Chazelle

namespace EarClip

open Machine Machine.Stmt

@[expose] public section

/-- **The ear-clipping triangulator**, as a machine program. -/
def earClipProgram : Program := compile earClipStmt 0 ++ [.halt]

/-- **Running time and word bound.**  On a simple polygon, `earClipProgram` halts within
`70 * (n + 1) ^ 3` steps with natural words bounded by `1 * (n + 1)`, and outputs `earClip P`. -/
theorem earClipProgram_runsWithin (P : Polygon) (hP : P.Simple) :
    RunsWithin earClipProgram P (1 * (P.n + 1)) (70 * (P.n + 1) ^ 3) (earClip P) := by
  obtain ⟨c', k, ex, hk, hout⟩ :=
    earClipStmt_exec_cubic P hP (W := P.n + 1) le_rfl initConfig (wordsBounded_initConfig _)
  have h := runsWithin_of_exec_output ex (by rw [hout])
  rw [Nat.one_mul]
  exact Machine.RunsWithin.mono_steps h hk

/-- **The end-to-end theorem**: `earClipProgram` runs in time `70 * (n + 1) ^ 3` with words
bounded by `n + 1`, and its output triangulates every simple polygon. -/
theorem earClipProgram_triangulates (P : Polygon) (hP : P.Simple) :
    RunsWithin earClipProgram P (1 * (P.n + 1)) (70 * (P.n + 1) ^ 3) (earClip P) ∧
      P.Triangulates (earClip P) :=
  ⟨earClipProgram_runsWithin P hP, earClip_triangulates P hP⟩

/-- **Polynomial-time triangulation of degree `d`**: the target `LinearTimeTriangulation` with
the time bound `C * (n + 1)` replaced by `C * (n + 1) ^ d`. -/
def PolynomialTimeTriangulation (d : ℕ) : Prop :=
  ∃ (prog : Program) (C K : ℕ), 0 < C ∧ 0 < K ∧
    ∀ P : Polygon, P.Simple →
      ∃ out : List Polygon.Triangle,
        RunsWithin prog P (K * (P.n + 1)) (C * (P.n + 1) ^ d) out ∧ P.Triangulates out

/-- **Cubic-time triangulation**: `PolynomialTimeTriangulation 3`, with `C = 70`, `K = 1`. -/
theorem polynomialTimeTriangulation_three : PolynomialTimeTriangulation 3 :=
  ⟨earClipProgram, 70, 1, by omega, by omega, fun P hP =>
    ⟨earClip P, earClipProgram_runsWithin P hP, earClip_triangulates P hP⟩⟩

/-- The target statement is exactly polynomial-time triangulation of degree `1`. -/
theorem linearTimeTriangulation_iff : LinearTimeTriangulation ↔ PolynomialTimeTriangulation 1 := by
  unfold LinearTimeTriangulation PolynomialTimeTriangulation
  simp only [pow_one]

end

end EarClip

end Chazelle
