# From structured code to the submitted machine program

This note explains how the high-level code of the development is connected to the submitted
`Chazelle.Program`, preserving output, safety, instruction counts and natural-value bounds. No
high-level operation is given a unit cost by fiat. Every claim refers to a definition or a proved
theorem.

## 1. The two levels

* **Machine level** (`Chazelle/Spec.lean`). A `Program` is a list of primitive instructions
  (`Instr`). `step` executes one instruction, and `run` iterates it. `RunsWithin prog P W steps out`
  says that the run reaches a `halt` after `k` instructions, with `k + 1 ≤ steps`, that every
  configuration on the way has its natural words `≤ W`, and that the output is `out`.
* **Structured level** (`Chazelle/Machine/Structured.lean`). A `Machine.Stmt` is built from
  `skip`, one straight-line instruction `instr i`, `seq`, `ifLtN`/`ifLtR` (a comparison of two
  natural or real registers) and `whileLtN`/`whileLtR`. There are no procedures, no
  recursion, no high-level data types and no "macro instructions": an `instr` node holds
  exactly one machine instruction, and `IsStraight` forbids it from being a jump, a branch or a
  `halt`.

All algorithmic code of the development (setup, up phase, down phase, output, final stage) is
written as `Stmt` terms (`Chazelle/Hardening/Program/Defs.lean` lists the top of the
hierarchy).

## 2. The compiler and its exact cost model

`Stmt.compile s base` is a plain recursive function. It lays out `s` at address `base`:

| statement | code | instructions |
|---|---|---|
| `instr i` | `i` | 1 |
| `seq s t` | code of `s`, then code of `t` | `|s| + |t|` |
| `ifLtN a b t e` | `brLtN a b L; ⟨e⟩; jump END; L: ⟨t⟩` | `|t| + |e| + 2` |
| `whileLtN a b body` | `H: brLtN a b B; jump END; B: ⟨body⟩; jump H` | `|body| + 3` |

`codeSize` is the length (`length_compile`). The program submitted is
`Stmt.compile s 0 ++ [Instr.halt]`.

The **big-step semantics** `Exec P W s c c' k` charges *exactly the machine instructions that the
compiled code executes*:

* `instr` costs 1;
* `ifLtN` costs 1 when the test holds (the branch is taken) and 2 when it fails (the branch
  falls through, and the `jump` after the else-part runs);
* a loop exit costs 2 (`brLtN` falls through, then `jump`);
* a loop iteration costs `body + 2` (`brLtN` taken, then the back `jump`).

Every configuration at which an instruction runs, and the final one, must be
`WordsBounded W`. `divR` is only executable with a nonzero divisor, because its `effect` is
`none` otherwise.

**Simulation** (`Exec.runsTo`, `Chazelle/Machine/Structured.lean`). If `compile s base` sits at
address `base` inside a program `q`, an execution `Exec P W s c c' k` is realised by running `q`
for **exactly `k` steps** from `c` (with `pc := base`). The run ends at `c'` with
`pc := base + codeSize s`, and every configuration it visits is `WordsBounded W`. Consequently
`runsWithin_of_exec`: an `Exec` from `initConfig` gives
`RunsWithin (compile s 0 ++ [halt]) P W (k + 1) c'.output`. The `+ 1` is the final `halt`.

So the step count proved at the structured level *is* the machine step count, and the word
bound at the structured level *is* the machine word bound at every intermediate configuration.
The output is literally the same list. Emissions are `emit` instructions, which append to
`output` in both semantics.

## 3. Safety

* **Fetches and divisions.** Under the specification semantics, an invalid fetch or a division
  by zero makes `run` return `none`, so `RunsWithin` already excludes them. The static check
  `wellFormed` (`Chazelle/Hardening/Machine/Guarded.lean`) holds for every compiled
  statement whose `instr` nodes are straight-line (`wellFormed_compile`,
  `Chazelle/Hardening/Program/Guard.lean`). Proof: every jump target produced by `compile` lies
  in `[base, base + codeSize s]` (`compile_targets`), and the last instruction is `halt`.
* **Input reads.** The submitted program is the *read-guarded* compilation
  `compile (guard t s) 0 ++ [halt]`. Here `guard t` replaces each `readX r a` by
  `inputSize t; if a < t then readX r a else constR r 0` (likewise `readY`), with a register `t`
  that `s` does not use (`StmtOK t s`, a syntactic property proved for the whole program by a
  DAG-shaped proof term, `stmt_ok`). Out of range, `vtx` is the origin, so the guarded code
  computes the same values.
  * `Exec.guard`: every `Exec` of `s` gives an execution of `guard t s` that reads only in range
    (`ExecS`), costs at most `4 ×`, and ends in the same configuration except at register `t`.
  * `ExecS.safeAlong` and `safeRun_of_execS`: such an execution is a `SafeRun`
    (the guarded semantics: no invalid fetch, no division by zero, no out-of-range read)
    of the compiled program.

## 4. The named program

`chazelleProgram` (`Chazelle/Hardening/Program/Defs.lean`) is
`Stmt.compile (guard chazelleT chazelleStmt) 0 ++ [Instr.halt]` (`chazelleProgram_eq`, by
`rfl`), where `chazelleStmt` is the structured program of the development. Its length is
5 379 788 170 instructions (`chazelleProgram_length`, kernel-checked by a DAG-shaped proof).
The structured listing is `docs/hardening/program-listing.txt` (`Checks/ProgramListing.lean`).

`chazelleProgram_correct` and `chazelleProgram_safe` are obtained from the stage specifications
of the development, which are all `Exec` statements. The route is through `chz_assemble_safe`
(`Chazelle/Hardening/Program/SafeAssemble.lean`), whose proof is exactly the composition above:
`Exec.seq` of the two stages, then `Exec.guard`, then `safeRun_of_execS`.
