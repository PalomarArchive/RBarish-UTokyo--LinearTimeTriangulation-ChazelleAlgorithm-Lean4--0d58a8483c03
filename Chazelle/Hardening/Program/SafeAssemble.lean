module

public import Chazelle.Hardening.Program.Assemble
public import Chazelle.Hardening.Program.Guard

/-!
# The final assembly of the read-guarded program

`chz_assemble_safe` is `chz_assemble` (`Assemble.lean`, i.e. `linear_of_core`) for the
*read-guarded* program `chzProgG t s₁ s₂ = compile (guard t (s₁ ; s₂)) 0 ++ [halt]`
(`Guard.lean`).  Under the hypothesis `StmtOK t (s₁ ; s₂)` (every instruction is
straight-line, and `t` is not used), the guarded program:

* runs **safely** in the guarded semantics (`SafeRun`: no invalid fetch, no division by zero,
  no out-of-range input read) on every simple polygon;
* runs within the step constant `chzCfG C₁ C₂ = 4 (C₁ + C₂) + 1`, with the same word
  constant `chzKf K₁ C₁ K₂`;
* triangulates the input;
* is statically well-formed.

As in `Assemble.lean`, the arithmetic of the constants is named by regular definitions.
-/

namespace Chazelle.Hardening.Program

open Chazelle Chazelle.Core Chazelle.Machine Chazelle.Hardening

@[expose] public section

/-- The read-guarded program of the assembly. -/
def chzProgG (t : ℕ) (s₁ s₂ : Stmt) : Program :=
  Stmt.compile (guard t (Stmt.seq s₁ s₂)) 0 ++ [Instr.halt]

/-- The step constant of the guarded assembly: `4 (C₁ + C₂) + 1`. -/
def chzCfG (C₁ C₂ : ℕ) : ℕ := 4 * (C₁ + C₂) + 1

end

public theorem setT_zero_initConfig (t : ℕ) : setT t 0 initConfig = initConfig := by
  simp only [setT, initConfig]
  congr 1
  funext x
  simp [upd]

/-- **The final assembly of the read-guarded program** (safe runs, well-formedness). -/
public theorem chz_assemble_safe (t : ℕ) {s₁ : Stmt} {C₁ K₁ : ℕ}
    (h₁ : ∀ P : Polygon, P.Simple → ∀ W : ℕ, K₁ * (P.n + 1) ≤ W →
      ∃ c' k, Exec P W s₁ initConfig c' k ∧ k ≤ C₁ * (P.n + 1) ∧ c'.nreg ALLOC ≤ C₁ * (P.n + 1) ∧
        ∃ Q : Polygon, ShearRel P Q ∧ Q.Simple ∧ TablesReady Q c')
    {s₂ : Stmt} {C₂ K₂ : ℕ}
    (h₂ : ∀ P Q : Polygon, P.Simple → Q.Simple → ShearRel P Q →
      ∀ (W : ℕ) (c : Config), WordsBounded W c → TablesReady Q c →
        c.nreg ALLOC + K₂ * (P.n + 1) ≤ W →
          ∃ c' k, Exec P W s₂ c c' k ∧ k ≤ C₂ * (P.n + 1) ∧ Q.Triangulates c'.output)
    (hsh : ShearInvarianceSpec) (hok : StmtOK t (Stmt.seq s₁ s₂)) :
    (0 < chzCfG C₁ C₂ ∧ 0 < chzKf K₁ C₁ K₂ ∧
      ∀ P : Polygon, P.Simple → ∃ out : List Polygon.Triangle,
        SafeRun (chzProgG t s₁ s₂) P (chzKf K₁ C₁ K₂ * (P.n + 1)) (chzCfG C₁ C₂ * (P.n + 1)) out ∧
          P.Triangulates out) ∧
      wellFormed (chzProgG t s₁ s₂) = true := by
  refine ⟨⟨by unfold chzCfG; omega, by unfold chzKf; omega, ?_⟩,
    wellFormed_compile (allStraight_guard hok)⟩
  intro P hP
  unfold chzCfG chzKf chzProgG
  have hW : (K₁ + C₁ + K₂ + 1) * (P.n + 1) =
      K₁ * (P.n + 1) + C₁ * (P.n + 1) + K₂ * (P.n + 1) + (P.n + 1) := by ring
  obtain ⟨c₁, k₁, e₁, hk₁, halloc, Q, hPQ, hQ, hready⟩ :=
    h₁ P hP ((K₁ + C₁ + K₂ + 1) * (P.n + 1)) (by rw [hW]; omega)
  obtain ⟨c₂, k₂, e₂, hk₂, htri⟩ := h₂ P Q hP hQ hPQ ((K₁ + C₁ + K₂ + 1) * (P.n + 1)) c₁
    e₁.wb_right hready (by rw [hW]; omega)
  have hn : P.n ≤ (K₁ + C₁ + K₂ + 1) * (P.n + 1) := by rw [hW]; omega
  obtain ⟨k', v', eg, hk', -⟩ := Exec.guard (Exec.seq e₁ e₂) hok hn (Nat.zero_le _)
  rw [setT_zero_initConfig] at eg
  refine ⟨c₂.output, ?_, ?_⟩
  · have hs := safeRun_of_execS eg
    obtain ⟨tt, htt, hex⟩ := hs
    refine ⟨tt, htt.trans ?_, hex⟩
    have hC : (4 * (C₁ + C₂) + 1) * (P.n + 1) =
        4 * (C₁ * (P.n + 1)) + 4 * (C₂ * (P.n + 1)) + (P.n + 1) := by ring
    rw [hC]
    omega
  · obtain ⟨ε, -, rfl, -⟩ := hPQ
    exact ((hsh ε P).2 _).1 htri

end Chazelle.Hardening.Program
