module

public import Chazelle.Core.MainTheorem

/-!
# The final assembly with named arithmetic

`chz_assemble` is `linear_of_core` (`Chazelle/Core/SpecAssembly.lean`) for *given* stage
programs and constants.  The step constant, the word constant and the program of the assembled
target are written with the regular definitions `chzCf`, `chzKf`, `chzProgf` instead of bare `+`
and `++`.  This matters for the kernel: the named constants `chazelleC`, `chazelleK` of
`Defs.lean` unfold *as definitions* to `chzCf …`, `chzKf …`, so they are compared with the
assembled statement by structural matching of arguments.  A bare `C₁ + C₂ + 1` would instead be
unfolded down to `Nat.add`, and the kernel would try to evaluate the (astronomically large)
closed constants.

Also here:
* `chzOracle`, the computable copy of `OracleR.lemma36Oracle`, with `chzOracle_eq`;
* `chzK1N`, the natural-number form of the real constant `Up.K1`, with `ceil_K1_eq`.
-/

namespace Chazelle.Hardening.Program

open Chazelle Chazelle.Core Chazelle.Machine

@[expose] public section

/-- The program of the assembly: the two stages compiled at address `0`, then `halt`. -/
def chzProgf (s₁ s₂ : Stmt) : Program := Stmt.compile (Stmt.seq s₁ s₂) 0 ++ [Instr.halt]

/-- The step constant of the assembly (`linear_of_core`): `C₁ + C₂ + 1`. -/
def chzCf (C₁ C₂ : ℕ) : ℕ := C₁ + C₂ + 1

/-- The word constant of the assembly (`linear_of_core`): `K₁ + C₁ + K₂ + 1`. -/
def chzKf (K₁ C₁ K₂ : ℕ) : ℕ := K₁ + C₁ + K₂ + 1

/-- The ray-shooting oracle of Lemma 3.6.  It has the same fields as `OracleR.lemma36Oracle`,
which the development marks `noncomputable`. -/
def chzOracle : OracleIface where
  At := OracleR.OAt
  prep := OracleR.prepMainS
  query := OracleR.qry
  bands := OracleR.prepBands
  κ := OracleR.κq

/-- The natural-number form of the real cost constant `Up.K1` of the up phase. -/
def chzK1N (κB κL : ℕ) (κG : ℕ → ℕ) (κO : ℕ) : ℕ :=
  κB * 129 ^ 3 + κL * (2 * 34200 ^ 3 + 2) +
    κG 4 * (18 * Up.l23c 4 * (Nat.clog 2 (Up.l23c 4) + 17) + 1) + κO * (130 * Up.l23c 4 + 1) + 2000

end

/-- `chzOracle` is the oracle of Lemma 3.6. -/
public theorem chzOracle_eq : OracleR.lemma36Oracle = chzOracle := rfl

/-- The query program of the oracle of Lemma 3.6. -/
public theorem lemma36Oracle_query : OracleR.lemma36Oracle.query = OracleR.qry := rfl

/-- The preprocessing program of the oracle of Lemma 3.6. -/
public theorem lemma36Oracle_prep : OracleR.lemma36Oracle.prep = OracleR.prepMainS := rfl

/-- The cost constant of the oracle of Lemma 3.6. -/
public theorem lemma36Oracle_κ : OracleR.lemma36Oracle.κ = OracleR.κq := rfl

/-- The cost constant of the shooter for the oracle of Lemma 3.6. -/
public theorem κs_lemma36Oracle :
    ShootCut.κs OracleR.lemma36Oracle = 18900 * (2 * OracleR.κq + 600503) + 3000000 := rfl

/-- `Up.K1` is the cast of `chzK1N`. -/
public theorem K1_eq_cast (κB κL : ℕ) (κG : ℕ → ℕ) (κO : ℕ) :
    Up.K1 κB κL κG κO = (chzK1N κB κL κG κO : ℝ) := by
  unfold Up.K1 chzK1N; push_cast; ring

/-- The ceiling in the up-phase constant is a natural-number expression. -/
public theorem ceil_K1_eq (κB κL : ℕ) (κG : ℕ → ℕ) (κO : ℕ) :
    ⌈312 * Up.K1 κB κL κG κO + 3200⌉₊ = 312 * chzK1N κB κL κG κO + 3200 := by
  rw [K1_eq_cast]
  exact_mod_cast Nat.ceil_natCast (312 * chzK1N κB κL κG κO + 3200)

/-- **The final assembly** for given stages (`linear_of_core`, with the arithmetic named). -/
public theorem chz_assemble {s₁ : Stmt} {C₁ K₁ : ℕ}
    (h₁ : ∀ P : Polygon, P.Simple → ∀ W : ℕ, K₁ * (P.n + 1) ≤ W →
      ∃ c' k, Exec P W s₁ initConfig c' k ∧ k ≤ C₁ * (P.n + 1) ∧ c'.nreg ALLOC ≤ C₁ * (P.n + 1) ∧
        ∃ Q : Polygon, ShearRel P Q ∧ Q.Simple ∧ TablesReady Q c')
    {s₂ : Stmt} {C₂ K₂ : ℕ}
    (h₂ : ∀ P Q : Polygon, P.Simple → Q.Simple → ShearRel P Q →
      ∀ (W : ℕ) (c : Config), WordsBounded W c → TablesReady Q c →
        c.nreg ALLOC + K₂ * (P.n + 1) ≤ W →
          ∃ c' k, Exec P W s₂ c c' k ∧ k ≤ C₂ * (P.n + 1) ∧ Q.Triangulates c'.output)
    (hsh : ShearInvarianceSpec) :
    0 < chzCf C₁ C₂ ∧ 0 < chzKf K₁ C₁ K₂ ∧
      ∀ P : Polygon, P.Simple → ∃ out : List Polygon.Triangle,
        RunsWithin (chzProgf s₁ s₂) P (chzKf K₁ C₁ K₂ * (P.n + 1)) (chzCf C₁ C₂ * (P.n + 1)) out ∧
          P.Triangulates out := by
  unfold chzCf chzKf chzProgf
  refine ⟨by omega, by omega, ?_⟩
  intro P hP
  have hW : (K₁ + C₁ + K₂ + 1) * (P.n + 1) =
      K₁ * (P.n + 1) + C₁ * (P.n + 1) + K₂ * (P.n + 1) + (P.n + 1) := by ring
  obtain ⟨c₁, k₁, e₁, hk₁, halloc, Q, hPQ, hQ, hready⟩ :=
    h₁ P hP ((K₁ + C₁ + K₂ + 1) * (P.n + 1)) (by rw [hW]; omega)
  obtain ⟨c₂, k₂, e₂, hk₂, htri⟩ := h₂ P Q hP hQ hPQ ((K₁ + C₁ + K₂ + 1) * (P.n + 1)) c₁
    e₁.wb_right hready (by rw [hW]; omega)
  refine ⟨c₂.output, ?_, ?_⟩
  · have hr := Machine.runsWithin_of_exec (Exec.seq e₁ e₂)
    refine runsWithin_mono hr ?_
    have hC : (C₁ + C₂ + 1) * (P.n + 1) = C₁ * (P.n + 1) + C₂ * (P.n + 1) + (P.n + 1) := by ring
    rw [hC]
    omega
  · obtain ⟨ε, -, rfl, -⟩ := hPQ
    exact ((hsh ε P).2 _).1 htri

end Chazelle.Hardening.Program
