# Resource interpretation of the target

The target `Chazelle.LinearTimeTriangulation` (`Chazelle/Spec.lean`) is kept at full strength:
one fixed program, constants `C, K > 0`, and for every simple polygon with `n` vertices a run
`RunsWithin prog P (K * (n + 1)) (C * (n + 1)) out` with `P.Triangulates out`.  The word bound
`WordsBounded (K * (n + 1))` is required **at every configuration of the run**, the initial and
the final one included (`∀ i ≤ k, … WordsBounded W (run prog P i initConfig)`).

This note states precisely what that bound means.  Theorem names refer to
`Chazelle/Hardening/Machine/Resources.lean` (namespace `Chazelle.Hardening`); write
`W = K * (n + 1)`.

## 1. Precise interpretation

1. **Linearly bounded natural magnitudes ⇒ `O(log n)`-bit natural words.**  Every natural
   register and every natural memory cell holds, at every step, a value `≤ K * (n + 1)`.  Such a
   value has bit length at most `Nat.size K + Nat.size (n + 1)` (`size_le_of_le_mul`,
   `RunsWithin.size_le`), i.e. `log₂ n + O(1)` bits for the fixed constant `K`.
2. **Linearly many accessible abstract memory cells.**  Memory addresses are natural register
   values, so every address used by a load or store is `≤ W` (`RunsWithin.addr_le`), and every
   memory cell at an address `> W` stays `0` for the whole run, in both the natural and the
   real memory (`RunsWithin.mem_zero_of_lt`).  Hence at most `W + 1 = K (n + 1) + 1` natural
   cells and `W + 1` real cells are ever nonzero (`RunsWithin.mem_support_subset`).
3. **Constantly many registers.**  Register names are literals inside instructions, so a fixed
   program names finitely many registers, independently of the input (`progNRegs`, `progRRegs`,
   `accessedNRegs_finite`, `accessedRRegs_finite`; static check `regsBelow`).  A register the
   program never writes stays `0` (`nreg_zero_of_never_written`, `rreg_zero_of_never_written`,
   `nreg_zero_of_not_mem`, `rreg_zero_of_not_mem`); a register the program never names is never
   read: changing it does not affect anything else in the run (`step_upd_nreg`,
   `step_upd_rreg`, `run_upd_nreg`, `run_upd_rreg`).
4. **No bound on the bit complexity of real cells.**  Real registers and real memory cells hold
   exact real numbers (Mathlib's `ℝ`); arithmetic `+ − × /` is exact, and nothing bounds the
   magnitude, precision or description length of a real value.  This is the standard real-RAM
   convention of Chazelle's paper.  It does not give hidden integer power: there is no
   conversion from reals to naturals (no floor), so a real value can never become a memory
   address, an input index or a natural word; reals affect control only through `brLtR`
   comparisons.  The only real constants are integers (`constR r z`, `z : ℤ`).
5. **Exact-real semantics is explicit.**  The machine semantics is a mathematical function over
   `ℝ` (`step`, `step₂`, `stepG` are `noncomputable`); comparisons of reals are exact; division
   by zero is a fault, never a default value (`step₂_eq_fault_iff`).  The executable rational
   interpreter (`Chazelle/Exec/Interp.lean`, simulation `Chazelle/Exec/Simulation.lean`) is a
   separate artifact for rational inputs; its native running time is not the instruction count.

## 2. Program, input and output storage, accounted separately

* **Program storage.**  The program is a fixed `List Instr`, not part of the configuration and
  never modified (no self-modifying code).  Its size is a constant independent of `n`.
  `wellFormed` (`Chazelle/Hardening/Machine/Guarded.lean`) statically checks that every jump and
  branch target is an instruction address and that control cannot fall off the end; sound by
  `wellFormed_no_pcFault`, `wellFormed_no_pcFaultG`, `wellFormed_run_pc_lt`.
* **Input storage.**  The input polygon is not stored in the configuration and is read-only.  It
  is accessed through `inputSize` and `readX`/`readY`, one coordinate per instruction; a step
  depends on the input only through `n` and the coordinate it names (`step_eq_of_input_agree`).
  Input indices are natural register values, hence `≤ W` (`RunsWithin.input_index_le`); in the
  guarded semantics a safe run moreover reads only indices `< n` (`SafeRun.stepSafe`).  The `2n`
  input coordinates are therefore not counted against the memory bound of §1.2.
* **Output storage.**  The output is an append-only, write-only stream (`step_output_eq`,
  `step_setOutput`), not part of the addressable memory.  Each record is a triple of natural
  register values, so its entries are `≤ W`; a run of cost `steps` emits fewer than `steps`
  records (`RunsWithin.output_length_lt`); a triangulating run emits exactly `n − 2`.

## 3. What is *not* claimed

* No bound on the size of real numbers (see §1.4).
* No claim about the native cost of the Lean data structures used to describe the state
  (functions updated by `upd`, `List` indexing and append); see
  `docs/hardening/unit-cost-convention.md` §6.
* The bound concerns the configurations of the successful run; nothing is claimed about
  inputs that are not simple polygons (their behaviour is unspecified).
