module

public import Chazelle.Hardening.Machine.Resources
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.NormNum

/-!
# Proved micro-tests of the machine semantics

Small closed programs, each with a theorem pinning down one aspect of the semantics of
`Chazelle/Spec.lean` and of its hardened reformulations (`Outcome`, `Guarded`, `Trace`):

* **halt cost** — `haltProg = [halt]`: `halt_step₂`, `halt_exec`, `halt_cost`,
  `halt_runsExactly`, `halt_runsWithin_iff` (runs within `steps` iff `1 ≤ steps`);
* **invalid fetches** — `empty_fault`, `empty_not_runsWithin`, `jumpOut_fault`,
  `fallOff_fault`, and the static checker: `haltProg_wellFormed`, `jumpOut_not_wellFormed`,
  `fallOff_not_wellFormed`;
* **division by zero** — `divZero_fault`, `divZero_step_none`, `divZero_not_runsWithin`;
  a nonzero division `div_ok`;
* **register aliasing** — `addN 0 0 0` doubles (`alias_nat`, `alias_runsExactly`),
  `mulR 0 0 0` squares (`alias_real`);
* **memory** — store/load round trip and untouched cells read `0`, natural (`mem_nat`) and
  real (`mem_real`);
* **input bounds** — reading vertex `3` of a triangle: the guarded semantics faults
  (`oob_guarded_fault`), the specification reads the origin (`oob_spec_reads_origin`,
  `oob_runsWithin`), the run is not safe (`oob_not_safeRun`); in-range reads are safe
  (`inRange_values`, `inRange_safeRun`);
* **output accumulation order** — two `emit`s append in execution order (`emit_runsExactly`,
  `emit_runsWithin`, `emit_trace_output`).

These are proofs about the mathematical semantics, not executable tests; the executable
rational interpreter is `Chazelle/Exec/Interp.lean`.
-/

namespace Chazelle

namespace Hardening

namespace Tests

@[expose] public section

open Machine

/-- A triangle input: `(0,0), (1,0), (0,1)`. -/
noncomputable def triP : Polygon := ⟨[(0, 0), (1, 0), (0, 1)]⟩

theorem triP_n : triP.n = 3 := rfl

/-! ### Halt cost -/

/-- The program `[halt]`. -/
def haltProg : Program := [.halt]

theorem halt_step₂ (P : Polygon) : step₂ haltProg P initConfig = .halted initConfig := rfl

/-- One transition halts; there is no second transition. -/
theorem halt_exec (P : Polygon) :
    execWith (step₂ haltProg P) 1 (.cont initConfig) = some (.halted initConfig) ∧
      execWith (step₂ haltProg P) 2 (.cont initConfig) = none :=
  ⟨rfl, rfl⟩

theorem halt_runsExactly (P : Polygon) (W : ℕ) : RunsExactly haltProg P W 0 [] := by
  refine ⟨fun i hi => ?_, initConfig, rfl, rfl, rfl⟩
  obtain rfl : i = 0 := by omega
  exact ⟨initConfig, rfl, wordsBounded_initConfig W⟩

/-- **The final `halt` costs one unit**: `[halt]` succeeds at exact cost `1`, not `0`. -/
theorem halt_cost (P : Polygon) (W : ℕ) :
    SucceedsExactly₂ haltProg P W 1 [] ∧ ¬ SucceedsExactly₂ haltProg P W 0 [] :=
  ⟨succeedsExactly₂_succ_iff.mpr (halt_runsExactly P W), not_succeedsExactly₂_zero⟩

/-- `[halt]` runs within `steps` iff `1 ≤ steps`, and its output is empty. -/
theorem halt_runsWithin_iff (P : Polygon) (W steps : ℕ) (out : List Polygon.Triangle) :
    RunsWithin haltProg P W steps out ↔ 1 ≤ steps ∧ out = [] :=
  (halt_runsExactly P W).runsWithin_iff

/-! ### Invalid fetches -/

/-- The empty program faults at once. -/
theorem empty_fault (P : Polygon) : step₂ [] P initConfig = .fault .pcOutOfRange := rfl

theorem empty_not_runsWithin (P : Polygon) (W steps : ℕ) (out : List Polygon.Triangle) :
    ¬ RunsWithin [] P W steps out := by
  rintro ⟨k, -, -, c, -, hh, -⟩
  simp [AtHalt] at hh

/-- A jump past the end of the program. -/
def jumpOutProg : Program := [.jump 7]

theorem jumpOut_fault (P : Polygon) :
    execWith (step₂ jumpOutProg P) 2 (.cont initConfig) = some (.fault .pcOutOfRange) := rfl

/-- Falling off the end of the program. -/
def fallOffProg : Program := [.constN 0 1]

theorem fallOff_fault (P : Polygon) :
    execWith (step₂ fallOffProg P) 2 (.cont initConfig) = some (.fault .pcOutOfRange) := rfl

theorem haltProg_wellFormed : wellFormed haltProg = true := rfl
theorem jumpOut_not_wellFormed : wellFormed jumpOutProg = false := rfl
theorem fallOff_not_wellFormed : wellFormed fallOffProg = false := rfl

/-! ### Division by zero -/

/-- `rreg 0 := rreg 1 / rreg 2` with `rreg 2 = 0`. -/
def divZeroProg : Program := [.divR 0 1 2, .halt]

theorem divZero_fault (P : Polygon) : step₂ divZeroProg P initConfig = .fault .divByZero := by
  simp [step₂, divZeroProg, initConfig]

theorem divZero_step_none (P : Polygon) : step divZeroProg P initConfig = none := by
  rw [step_eq_cont?, divZero_fault]; rfl

theorem divZero_not_runsWithin (P : Polygon) (W steps : ℕ) (out : List Polygon.Triangle) :
    ¬ RunsWithin divZeroProg P W steps out := by
  rintro ⟨k, -, -, c, hc, hh, -⟩
  cases k with
  | zero =>
    cases Option.some.inj hc
    simp [AtHalt, divZeroProg, initConfig] at hh
  | succ k =>
    rw [run_succ, divZero_step_none, Option.bind_none] at hc
    cases hc

/-- A nonzero division: `6 / 3 = 2`. -/
def divProg : Program := [.constR 1 6, .constR 2 3, .divR 0 1 2, .halt]

theorem div_ok (P : Polygon) :
    ∃ c, run divProg P 3 initConfig = some c ∧ AtHalt divProg c ∧ c.rreg 0 = 2 := by
  rw [run_succ_of_step (step_constR rfl), run_succ_of_step (step_constR rfl),
    run_succ_of_step (step_divR rfl (by simp [upd])), run_zero]
  exact ⟨_, rfl, rfl, by simp only [upd]; norm_num⟩

/-! ### Register aliasing -/

/-- `nreg 0 := 3; nreg 0 := nreg 0 + nreg 0`. -/
def aliasProg : Program := [.constN 0 3, .addN 0 0 0, .halt]

/-- `addN 0 0 0` reads both operands before writing: the result is `6`. -/
theorem alias_nat (P : Polygon) :
    ∃ c, run aliasProg P 2 initConfig = some c ∧ AtHalt aliasProg c ∧ c.nreg 0 = 6 :=
  ⟨_, rfl, rfl, rfl⟩

theorem alias_runsExactly (P : Polygon) : RunsExactly aliasProg P 6 2 [] := by
  refine ⟨fun i hi => ?_, _, rfl, rfl, rfl⟩
  interval_cases i <;> refine ⟨_, rfl, ?_⟩ <;> constructor <;> intro x <;>
    simp only [initConfig, upd] <;> (try split_ifs) <;> omega

/-- `rreg 0 := 3; rreg 0 := rreg 0 * rreg 0`. -/
def aliasRProg : Program := [.constR 0 3, .mulR 0 0 0, .halt]

theorem alias_real (P : Polygon) :
    ∃ c, run aliasRProg P 2 initConfig = some c ∧ AtHalt aliasRProg c ∧ c.rreg 0 = 9 := by
  refine ⟨_, rfl, rfl, ?_⟩
  simp only [upd]; norm_num

/-! ### Memory -/

/-- Store `7` at address `5`, load it back into `nreg 2`; set `nreg 4 := 1`, then load the
untouched cell `9` into it. -/
def memProg : Program :=
  [.constN 0 5, .constN 1 7, .storeN 0 1, .loadN 2 0, .constN 3 9, .constN 4 1, .loadN 4 3, .halt]

theorem mem_nat (P : Polygon) :
    ∃ c, run memProg P 7 initConfig = some c ∧ AtHalt memProg c ∧
      c.nreg 2 = 7 ∧ c.nmem 5 = 7 ∧ c.nreg 4 = 0 :=
  ⟨_, rfl, rfl, rfl, rfl, rfl⟩

/-- Real memory: store `rreg 0 = 5` at address `3`, load it into `rreg 2`; load the untouched
cell `4` into `rreg 0`. -/
def memRProg : Program :=
  [.constR 0 5, .constN 1 3, .storeR 1 0, .loadR 2 1, .constN 1 4, .loadR 0 1, .halt]

theorem mem_real (P : Polygon) :
    ∃ c, run memRProg P 6 initConfig = some c ∧ AtHalt memRProg c ∧
      c.rreg 2 = 5 ∧ c.rmem 3 = 5 ∧ c.rreg 0 = 0 := by
  refine ⟨_, rfl, rfl, ?_, ?_, rfl⟩ <;> simp [upd]

/-! ### Input bounds -/

/-- Read the `x`-coordinate of vertex `3` of a triangle (out of range). -/
def oobProg : Program := [.constN 0 3, .readX 0 0, .halt]

/-- The guarded semantics faults with `inputOutOfRange 3`. -/
theorem oob_guarded_fault :
    execWith (stepG oobProg triP) 2 (.cont initConfig) =
      some (.fault (.inputOutOfRange 3)) := by
  simp [execWith, nextWith, stepG, oobProg, triP, Polygon.n, upd, initConfig, step₂]

/-- The specification semantics (total `Polygon.vtx`) reads the origin. -/
theorem oob_spec_reads_origin :
    ∃ c, run oobProg triP 2 initConfig = some c ∧ AtHalt oobProg c ∧ c.rreg 0 = 0 :=
  ⟨_, rfl, rfl, rfl⟩

theorem oob_runsWithin : RunsWithin oobProg triP 3 3 [] := by
  refine runsWithin_iff_runsExactly.mpr ⟨2, le_rfl, fun i hi => ?_, _, rfl, rfl, rfl⟩
  interval_cases i <;> refine ⟨_, rfl, ?_⟩ <;> constructor <;> intro x <;>
    simp only [initConfig, upd] <;> (try split_ifs) <;> omega

/-- The out-of-range read makes the run unsafe. -/
theorem oob_not_safeRun (W steps : ℕ) (out : List Polygon.Triangle) :
    ¬ SafeRun oobProg triP W steps out := by
  intro h
  exact (safeRun_iff.mp h).2 1 _ rfl ⟨0, 0, Or.inl rfl, Nat.le_refl 3⟩

/-- In-range reads of vertex `1 = (1, 0)`. -/
def inRangeProg : Program := [.constN 0 1, .readX 0 0, .readY 1 0, .halt]

theorem inRange_values :
    ∃ c, run inRangeProg triP 3 initConfig = some c ∧ AtHalt inRangeProg c ∧
      c.rreg 0 = 1 ∧ c.rreg 1 = 0 :=
  ⟨_, rfl, rfl, rfl, rfl⟩

theorem inRange_runsExactly : RunsExactly inRangeProg triP 1 3 [] := by
  refine ⟨fun i hi => ?_, _, rfl, rfl, rfl⟩
  interval_cases i <;> refine ⟨_, rfl, ?_⟩ <;> constructor <;> intro x <;>
    simp only [initConfig, upd] <;> (try split_ifs) <;> omega

/-- The in-range run is safe. -/
theorem inRange_safeRun : SafeRun inRangeProg triP 1 4 [] := by
  refine safeRun_of_runsWithin (runsWithin_iff_runsExactly.mpr ⟨3, le_rfl, inRange_runsExactly⟩)
    fun i c hc => ?_
  rintro ⟨r, a, hp, hn⟩
  have hi : i ≤ 3 := by
    by_contra hi
    obtain ⟨-, e, he, hh, -⟩ := inRange_runsExactly
    rw [run_none_after_halt he hh (by omega)] at hc; cases hc
  interval_cases i
  · obtain rfl := Option.some.inj
      (hc.symm.trans (show run inRangeProg triP 0 initConfig = some _ from rfl))
    rcases hp with hp | hp <;> cases hp
  · obtain rfl := Option.some.inj
      (hc.symm.trans (show run inRangeProg triP 1 initConfig = some _ from rfl))
    rcases hp with hp | hp <;> cases hp
    exact absurd hn (by decide)
  · obtain rfl := Option.some.inj
      (hc.symm.trans (show run inRangeProg triP 2 initConfig = some _ from rfl))
    rcases hp with hp | hp <;> cases hp
    exact absurd hn (by decide)
  · obtain rfl := Option.some.inj
      (hc.symm.trans (show run inRangeProg triP 3 initConfig = some _ from rfl))
    rcases hp with hp | hp <;> cases hp

/-! ### Output accumulation order -/

/-- Emit `(1,1,1)`, then `(2,2,2)`. -/
def emitProg : Program := [.constN 0 1, .emit 0 0 0, .constN 0 2, .emit 0 0 0, .halt]

/-- Emitted triangles are appended in execution order. -/
theorem emit_runsExactly (P : Polygon) : RunsExactly emitProg P 2 4 [(1, 1, 1), (2, 2, 2)] := by
  refine ⟨fun i hi => ?_, _, rfl, rfl, rfl⟩
  interval_cases i <;> refine ⟨_, rfl, ?_⟩ <;> constructor <;> intro x <;>
    simp only [initConfig, upd] <;> (try split_ifs) <;> omega

theorem emit_runsWithin (P : Polygon) (steps : ℕ) :
    RunsWithin emitProg P 2 steps [(1, 1, 1), (2, 2, 2)] ↔ 5 ≤ steps := by
  rw [(emit_runsExactly P).runsWithin_iff]; simp

/-- The same through the trace characterisation: the terminating trace has `5` configurations
and its last output is `[(1,1,1), (2,2,2)]`. -/
theorem emit_trace_output (P : Polygon) :
    ∃ cs, IsTrace emitProg P 2 cs [(1, 1, 1), (2, 2, 2)] ∧ cs.length = 5 :=
  runsExactly_iff_trace.mp (emit_runsExactly P)

end

end Tests

end Hardening

end Chazelle
