# Unit-cost convention of the exact real RAM

This note states, in words, the cost model fixed by the machine semantics in
`Chazelle/Spec.lean` (`Instr`, `Config`, `initConfig`, `step`, `run`, `AtHalt`, `RunsWithin`).
Every claim below is either the definition itself or a proved theorem; the theorem names refer to
`Chazelle/Hardening/Machine/*.lean` (namespace `Chazelle.Hardening`) unless stated otherwise.

## 1. What is counted

* **Each executed primitive instruction costs exactly one unit.**  There are no other costs.
  `run prog P k c` executes exactly `k` instructions; `RunsWithin prog P W steps out` asks for
  some `k` with `k + 1 ≤ steps` such that `k` instructions execute without a fault and the
  machine then sits at a `halt`.
* **The final `halt` costs one unit.**  This is the `+ 1` in `RunsWithin`.  In the
  explicit-outcome semantics (`step₂`, `execWith`) the `halt` is the transition
  `cont c ⟶ halted c`; every transition costs one unit and halted/faulted states have no
  transitions (`nextWith_halted`, `nextWith_fault`, `execWith_terminal`), so the halt is
  charged exactly once (`execWith_step₂_halt`).  A successful run therefore never has cost `0`
  (`not_succeedsExactly₂_zero`; micro-test `Tests.halt_cost`: `[halt]` costs exactly `1`,
  `Tests.halt_runsWithin_iff`).  Equivalence with the specification:
  `runsWithin_iff_succeedsWithin₂`, `succeedsExactly₂_succ_iff`.
* **Exact cost of a run** = number of configurations of its unique terminating trace
  (`IsTrace`, `runsWithin_iff_trace`, `IsTrace.unique`, `RunsExactly.unique`).  The exact cost
  determines the minimal admissible budget (`RunsExactly.runsWithin_iff`).
* **Control flow** (`jump`, `brLtN`, `brLtR`) costs one unit per executed instruction, like
  everything else.
* **Faults are not successful runs.**  An instruction fetch outside the program
  (`pcOutOfRange`) and a division by zero (`divByZero`) abort the run
  (`step₂_eq_fault_iff`; micro-tests `Tests.empty_not_runsWithin`, `Tests.jumpOut_fault`,
  `Tests.fallOff_fault`, `Tests.divZero_not_runsWithin`).  The guarded semantics `stepG` adds a
  third fault, `inputOutOfRange i`, for reading vertex `i ≥ n` (see §3).

## 2. Initialization

* **Initialization is free and input-independent.**  Every run starts in `initConfig`: program
  counter `0`, every natural and real register and every natural and real memory cell `0`,
  empty output.  Nothing about the input is placed in the configuration; there is no
  preprocessing step outside the instruction count.
* **Untouched memory reads `0`.**  A load from a cell that was never stored to returns `0`
  (micro-tests `Tests.mem_nat`, `Tests.mem_real`); registers never written stay `0`
  (`nreg_zero_of_never_written`, `rreg_zero_of_never_written`).  No "clearing" of memory is
  charged or needed.

## 3. Input

* **Input is accessed only through the random-access interface**, one unit per access:
  `inputSize r` (`nreg r := n`), `readX r a` and `readY r a` (one coordinate of vertex number
  `nreg a`).  The input is not part of `Config`, is never modified, and a step depends on it only
  through `n` and the one coordinate it names (`step_eq_of_input_agree`).
* **Out-of-range reads.**  The specification keeps vertex lookup total (`Polygon.vtx` returns
  the origin for `i ≥ n`), so `step` never faults on a read.  The guarded semantics `stepG`
  faults instead (`stepG_of_outOfRangeRead`; micro-tests `Tests.oob_guarded_fault`,
  `Tests.oob_spec_reads_origin`), and agrees with `step` on every configuration that does not
  attempt such a read (`stepG_eq_step₂`).  A *safe run* (`SafeRun`) is a successful run of the
  guarded semantics; `safeRun_iff` shows it is exactly a `RunsWithin` run in which no reachable
  configuration attempts an out-of-range read, and `SafeRun.stepSafe` gives valid fetches,
  nonzero divisors and in-range reads at every configuration of the run.

## 4. Output

* **`emit a b c` appends one record** `(nreg a, nreg b, nreg c)` to an abstract output stream,
  at a cost of one unit, in execution order (micro-test `Tests.emit_runsExactly`).
* The output is **append-only and write-only**: `step_output_eq`
  (`c'.output = c.output ++ emitted prog c`) and `step_setOutput` (replacing the current output
  changes nothing else in the step: the output is never read).  A run of cost `steps` emits at
  most `steps - 1` records (`run_output_length_le`, `RunsWithin.output_length_lt`); hence a run
  whose output triangulates an `n`-gon costs at least `n - 1` (`RunsWithin.n_sub_one_le`:
  `n - 2` emits plus the final `halt`).

## 5. Primitive operations

* Naturals: constants (literal `k`), copy, addition, **truncated** subtraction, load, store,
  comparison `<` (branch).  There is no natural multiplication, division, shift or bit
  operation.
* Reals: **integer constants only** (`constR r z`, `z : ℤ`), copy, `+`, `−`, `×`, `/` (exact;
  division by zero faults), load, store, comparison `<` (branch).  Arithmetic is exact
  arithmetic in Mathlib's `ℝ`.
* Memory addresses and input indices are natural register values; register names, constants and
  jump targets are literal parts of instructions.
* **There is no primitive conversion or hashing operation**: no floor, ceiling or rounding, no
  conversion between naturals and reals in either direction, no hashing, and no geometric
  primitive.  Real values influence the computation only through `brLtR` comparisons and through
  further real arithmetic; they can never become an address or a natural value.

## 6. Lean data structures are not costs

The configuration is described with Lean functions `ℕ → ℕ`, `ℕ → ℝ` (updated by `upd`), the
program is a `List Instr` indexed by `prog[pc]?`, and the output is a `List` extended by `++`.
These describe the **mathematical state** of the machine only.  The cost of a run is the number
of transitions defined above; the native cost of evaluating `List` indexing, `++` or nested
`upd` closures in Lean (or in the executable rational interpreter `Chazelle/Exec/Interp.lean`)
is irrelevant to the instruction count and is not claimed to be constant.

## 7. Word sizes

The natural-value bound `K * (n + 1)` holds in every configuration of the run (it is part of
`RunsWithin`).  Its consequences — logarithmic word size, linearly many accessible memory cells,
finitely many registers — are in `docs/hardening/resource-interpretation.md`.
