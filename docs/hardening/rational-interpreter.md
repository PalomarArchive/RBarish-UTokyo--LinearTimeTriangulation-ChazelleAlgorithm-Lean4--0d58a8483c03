# Executable exact-rational interpreter and its simulation theorem

Acceptance manifest §7 (`docs/hardening/acceptance-manifest.md`): an executable rational-input
interpreter with a simulation theorem: exact rational arithmetic, agreeing step for step with
the real-machine semantics on rational inputs after embedding.  Its native running time is not
the real-RAM instruction count.

## Files

| file | content |
|------|---------|
| `Chazelle/Hardening/Rational/Interp.lean` | `QPolygon`, `QConfig`, `toPolygon`, `toConfig`, `qstep`, `qrun`, `qexec`, `qAtHalt`; simulation theorems |
| `Chazelle/Hardening/Rational/Words.lean` | `qexecW` (also reports the largest natural word), exactness of that word, `runsWithin_iff_qexecW`, computable `checkRunsWithin` |
| `Chazelle/Hardening/Rational/Check.lean` | verified partial output check `checkTriangleList` (valid triangles, `n - 2` of them, every vertex used) |
| `Chazelle/Hardening/Rational/Certified.lean` | `MeetsSpec prog C K` and certified execution of any program meeting it |
| `Chazelle/Hardening/Rational/Guarded.lean` | explicit outcomes and guarded reads: `QStepResult`, `qstep₂`, `qstepG`, executor `qexecGOutcome`/`qexecG`, soundness/completeness against `SafeRun` |
| `Chazelle/Hardening/Rational/StmtInterp.lean` | structured-program interpreter `qexecStmt` (walks a `Stmt` without compiling it, cost-exact w.r.t. `Stmt.compile`), simulation into `Machine.Exec` |
| `Chazelle/Hardening/Rational/ChazelleRun.lean` | `chazelle_runsWithin_of_qexecStmt`, `chazelle_runsWithin_of_stages` (runs of the named program) |
| `Chazelle/Hardening/Rational/ChazelleCertified.lean` | with `chazelleProgram_correct`: outputs of completed runs on simple inputs are triangulations |
| `Checks/ChazelleRun.lean` | `#eval` runs of the actual named Chazelle program (`lake env lean Checks/ChazelleRun.lean`, ~80 s) |
| `Checks/RationalDemo.lean` | `#eval` demos (printing only), run with `lake env lean Checks/RationalDemo.lean` |

The interpreter itself is the one of `Chazelle/Exec/Interp.lean` (`stepWith`, `runSteps`,
`runLoop`), whose step function is `Chazelle.step` transcribed to `ℚ`; the hardening files give
it the required interface and add the missing theorems.

## Representation

* `QPolygon` is a structure with `vertices : List (ℚ × ℚ)`; `QPolygon.toPolygon` casts every
  coordinate to `ℝ`.  Vertex lookup is total (origin out of range), exactly like `Polygon.vtx`.
* `QConfig` (`= Chazelle.Exec.QConfig`): program counter; natural registers, rational
  registers, natural memory, rational memory as `Std.HashMap ℕ ℕ` / `Std.HashMap ℕ ℚ` with
  default `0` (lookups `QConfig.nr`, `.rr`, `.nm`, `.rm`); output list.  `toConfig` reads the
  maps with default `0` and casts rationals to `ℝ`; natural parts and the output are unchanged.
* `qrun` and `qexec` convert the program and the vertex list to arrays once, so instruction
  fetch and vertex reads are constant-time (proved equal to list lookup:
  `qrun_eq_runStepsQ`, `Exec.runQOutcome_eq`).
* All interpreter functions are computable `def`s; `toPolygon`/`toConfig` (embeddings into
  `ℝ`) are proof-level and noncomputable.  No `implemented_by`, `native_decide` or `unsafe`.

## Theorems (namespace `Chazelle.Hardening.Rational`)

Simulation (step-for-step, faults included):

* `step_toConfig : step prog P.toPolygon (toConfig c) = (qstep prog P c).map toConfig`
* `run_toConfig : run prog P.toPolygon k (toConfig c) = (qrun prog P k c).map toConfig`
* `run_init_toConfig : run prog P.toPolygon k initConfig = (qrun prog P k qinit).map toConfig`
* `run_toConfig_eq_none_iff`, `exists_qrun_of_run`, `toConfig_qinit : toConfig qinit = initConfig`
* `atHalt_toConfig : AtHalt prog (toConfig c) ↔ qAtHalt prog c = true`
* `wordsBounded_toConfig : WordsBounded W (toConfig c) ↔ QWordsBounded W c`, and
  `toConfig_nreg`, `toConfig_nmem` (natural parts identical).

Fuel-bounded executor `qexec prog P fuel : Option (ℕ × List Triangle)`:

* `qexec_eq_some_iff : qexec prog P fuel = some (k, out) ↔ k ≤ fuel ∧ ∃ c, run prog
  P.toPolygon k initConfig = some c ∧ AtHalt prog c ∧ c.output = out`
  (`qexec_sound`, `qexec_complete` are the two directions);
* `qexec_eq_none_iff`: `none` iff no real run reaches `halt` within `fuel` instructions;
* `qexec_mono`: more fuel gives the same answer;
* `runsWithin_of_qexec`: a halting run with all configurations `W`-bounded gives
  `RunsWithin prog P.toPolygon W (k + 1) out`.

Words (`Words.lean`):

* `qexecW_runsWithin : qexecW prog P fuel = some (k, out, w) → RunsWithin prog P.toPolygon w (k + 1) out`
* `qexecW_word_le`: `w` is the *least* such bound (every word bound of every prefix bounds `w`);
* `runsWithin_iff_qexecW : RunsWithin prog P.toPolygon W S out ↔ ∃ k w, qexecW prog P S = some
  (k, out, w) ∧ k + 1 ≤ S ∧ w ≤ W`
* `checkRunsWithin_iff : checkRunsWithin prog P W S out = true ↔ RunsWithin prog P.toPolygon W S out`
  — a decision procedure for `RunsWithin` on rational inputs.

Output check (`Check.lean`): `det_toPolygon_vtx`, `qValidTriangle_iff`,
`checkTriangleList_iff` (`validTriangle` for all, `T.length + 2 = n`, every index `< n` is a
corner).  This is only the combinatorial/arithmetic part of `Triangulates`; coverage of the
filled region, disjoint interiors and conformity are not checked (no complete verified checker
of `Triangulates` is provided).

Certified execution (`Certified.lean`), for `MeetsSpec prog C K` (the body of
`LinearTimeTriangulation` for fixed `prog, C, K`):
`qexecW_of_spec`, `qexec_triangulates_of_spec`, `checkRunsWithin_of_spec`.

Explicit outcomes and guarded reads (`Guarded.lean`, matching
`Chazelle/Hardening/Machine/{Outcome,Guarded}.lean`):

* `qstep₂_toStepResult : (qstep₂ prog P c).toStepResult = step₂ prog P.toPolygon (toConfig c)`
* `qstepG_toStepResult : (qstepG prog P c).toStepResult = stepG prog P.toPolygon (toConfig c)`
  (same `FaultReason`s: `pcOutOfRange`, `divByZero`, `inputOutOfRange i`);
* `execWith_qstepG : execWith (stepG prog P.toPolygon) t (.cont initConfig) =
  (qexecWith (qstepG prog P) t (.cont qinit)).map QStepResult.toStepResult`;
* `qexecG_sound` (a reported `(t, out, w)` is `SucceedsExactlyWith (stepG …) W t out` for every
  `W ≥ w`, `t ≤ fuel`), `safeRun_of_qexecG`, `qexecG_complete`,
  `safeRun_iff_qexecG : SafeRun prog P.toPolygon W S out ↔ ∃ t w, qexecG prog P S = some (t, out, w) ∧ w ≤ W`,
  `checkSafeRun_iff` (computable decision of `SafeRun`);
* `qexecGOutcome_fault`: a reported fault `r` after `t` transitions is the real guarded state
  `fault r` after `t + 1` transitions.

The guarded executor counts transitions with the final `halt` included (`t = k + 1`).

All theorems: no `sorry`, axioms `propext, Classical.choice, Quot.sound`; kernel replay
(`scripts/replay_nanoda.py <module> --all-decls`: nanoda, leanchecker, con-ron) PASS for every
module above.

## Cost: native running time is not the real-RAM instruction count

The cost measure of the specification is the number of executed machine instructions
(`RunsWithin` charges `k + 1` for a run that executes `k` instructions and then sits at `halt`).
`qexec` returns exactly this `k` (`qexec_eq_some_iff`).  The *native* running time of the
interpreter is a different quantity and is **not** a measure of the algorithm's complexity:

* rational arithmetic is arbitrary-precision (`ℚ` = reduced fraction of big integers); the
  cost of one `addR`/`mulR`/`divR` grows with the bit size of the operands, while the real RAM
  charges `1` for it (the specification places no bound on the bit complexity of real cells);
* registers and memory are persistent hash maps: an access costs hashing plus possible
  rehashing/copying, while the real RAM charges `1` for a load/store and has no hashing
  primitive at all (hashing is an implementation device of the *interpreter*, not available to
  programs);
* the output list is appended with `++`, which is linear in its length natively; `emit`
  costs `1` on the machine;
* Lean's evaluation strategy, reference counting and the conversion of the program and of the
  input to arrays add costs unrelated to the machine.

Conversely, the number of executed instructions says nothing about the interpreter's wall-clock
time.  `Checks/RationalDemo.lean` prints both (`k`, charged `k + 1`, and the wall-clock time)
to make the distinction visible.  Proofs never refer to native time.

## Demo output (excerpt, `lake env lean Checks/RationalDemo.lean`)

Sample:

```
CASE fan square n=4
  STATUS halted STEPS 16 CHARGED 17 WORD 4
  TRIS (0,1,2) (0,2,3)
CASE divZero triangle n=3
  STATUS fault PC 1 STEPS 1
CASE badJump triangle n=3
  STATUS fault PC 7 STEPS 1
CASE earClip star n=10
  STATUS halted STEPS 2271 CHARGED 2272 WORD 10
  TRIS (1,2,3) (1,3,4) (1,4,5) (1,5,6) (1,6,7) (7,8,9) (7,9,0) (7,0,1)
CASE mountain zigzag-400 n=402
  STATUS halted STEPS 19027 CHARGED 19028 WORD 402
GUARDED outOfRangeRead triangle n=3
  fault Chazelle.Hardening.FaultReason.inputOutOfRange 3 at pc 1 after 1 transitions
GUARDED fan hexagon n=6
  halted after 27 transitions (halt included), max word 6, 4 triangles
  checkSafeRun (W = 7, S = 27): true
```

## Running the named Chazelle program (structured interpreter)

The named program is read-guarded: `chazelleProgram_eq : chazelleProgram = Stmt.compile
(guard chazelleT chazelleStmt) 0 ++ [halt]` (`≈ 5.4·10^9` instructions); the unguarded variant
is `chazelleProgramUnguarded = Stmt.compile chazelleStmt 0 ++ [halt]`.  Neither can be
materialised, so `qexec` cannot run them.  `qexecS … gt fuel s c k w` interprets the `Stmt` DAG
directly (`gt = some t`: the read guards of `guard t` are inserted on the fly, so the guarded
tree, which would unfold the DAG's sharing, is never built) and charges exactly what
`Machine.Exec` (hence the compiled code, `Machine.Exec.runsTo`) charges: `instr` 1, `if` true
`k+1` / false `k+2`, `while` exit 2 and `k_body + 2` per iteration.  Theorems
(`StmtInterp.lean`, `ChazelleRun.lean`, `ChazelleCertified.lean`):

* `effect_toConfig : ins.effect P.toPolygon (toConfig c) = (qeffect … ins c).map toConfig`
* `qexecS_ok_exec`: an `ok` outcome is `Exec P.toPolygon W (gmap gt s) (toConfig c) (toConfig c') j`
  for every `W ≥ w` (`gmap none s = s`, `gmap (some t) s = guard t s`);
* `qexecStmt_exec`, `qexecStmt_runsWithin` (unguarded) and `qexecStmtG_exec`,
  `qexecStmtG_runsWithin : qexecStmtG t s P qinit limit = .ok c' k w →
  RunsWithin (Stmt.compile (guard t s) 0 ++ [halt]) P.toPolygon w (k + 1) c'.output`;
* **named program**: `chazelle_runsWithin_of_qexecStmtG`, `chazelle_runsWithin_of_stagesG`
  (five guarded stage runs `Setup.prog`, `chzUp`, `chzDown`, `Output.prog`, `Final.finalStmt`
  give `RunsWithin chazelleProgram P.toPolygon (max wᵢ) (Σ kᵢ + 1) c₅.output`; proved by
  rewriting with `chazelleProgram_eq`, never by unfolding the program);
  `chazelle_qexecStmtG_triangulates`, `chazelle_stagesG_triangulates` (with
  `chazelleProgram_safe`: on a simple input the output triangulates it and is the output of the
  `SafeRun` within `chazelleC (n+1)` steps and words `chazelleK (n+1)`);
* unguarded: `chazelleUnguarded_runsWithin_of_qexecStmt`, `chazelleUnguarded_runsWithin_of_stages`,
  `chazelleUnguarded_qexecStmt_triangulates`, `chazelleUnguarded_stages_triangulates`.

Results (`Checks/ChazelleRun.lean`, IR interpreter of `lake env lean`; instruction
counts are exact, wall times are not the cost measure).  Every output passes `checkTriangleList`
and the independent exact checker `scripts/check_triangulation.py` (simple, count, valid, area,
disjoint, inside, conforming).

**Named program `chazelleProgram` (read-guarded)**

| polygon | n | setup | up | down | output | final | total k (charged k+1) | max word | wall | triangles |
|---|---|---|---|---|---|---|---|---|---|---|
| triangle | 3 | 66 | 151378 | 11009 | 294 | 578 | 163325 | 2^30+2 | 1.1 s | (0,1,2) |
| square | 4 | 82 | 301002 | 22750 | 425 | 1193 | 325452 | 2^30+2 | 2.2 s | (0,1,3) (1,3,2) |
| arrowhead | 4 | 82 | 303630 | 21790 | 430 | 1183 | 327115 | 2^30+2 | 2.0 s | (1,0,2) (3,0,2) |
| L-shape | 6 | 98 | 679888 | 52332 | 698 | 2067 | 735083 | 2^30+2 | 4.5 s | (0,2,1) (3,4,0) (3,0,2) (4,0,5) |
| collinear | 6 | 98 | 679153 | 52813 | 699 | 1645 | 734408 | 2^30+2 | 4.6 s | (3,4,0) (2,3,0) (1,2,0) (4,0,5) |
| star | 10 | 115 | 1624740 | 127277 | 1226 | 3764 | 1757122 | 2^30+2 | 11.9 s | (9,1,0) (3,8,9) (3,9,1) (3,1,2) (5,7,3) (4,5,3) (6,5,7) (7,3,8) |
| zigzag-20 | 22 | 131 | 5206685 | 427619 | 2904 | 9011 | 5646350 | 2^30+2 | 42.5 s | 20 triangles |

**Unguarded program `chazelleProgramUnguarded`** (same outputs)

| polygon | n | setup | up | down | output | final | total k (charged k+1) | max word | wall |
|---|---|---|---|---|---|---|---|---|---|
| triangle | 3 | 66 | 143932 | 9919 | 266 | 502 | 154685 | 2^30+2 | 0.9 s |
| square | 4 | 82 | 284346 | 20416 | 389 | 1029 | 306262 | 2^30+2 | 1.8 s |
| arrowhead | 4 | 82 | 286668 | 19528 | 394 | 1019 | 307691 | 2^30+2 | 1.8 s |
| L-shape | 6 | 98 | 636250 | 46718 | 646 | 1771 | 685483 | 2^30+2 | 4.3 s |
| collinear | 6 | 98 | 635923 | 47199 | 647 | 1401 | 685268 | 2^30+2 | 4.4 s |
| star | 10 | 115 | 1510698 | 113051 | 1142 | 3208 | 1628214 | 2^30+2 | 11.4 s |
| zigzag-20 | 22 | 131 | 4787579 | 378203 | 2724 | 7659 | 5176296 | 2^30+2 | 38.0 s |

The guards add 2 or 3 instructions per input read (`inputSize t; if a < t …`), i.e. 6–9 % here.
The largest natural word, `2^30 + 2 = 1073741826`, is the down phase's level cap constant
(written into a register by `chzDown`); every other stage stays below `~10^5`.  (That a run
completes is observed by evaluation; what is proved is that a completed run yields the stated
`RunsWithin`/`SafeRun`/`Triangulates` facts.)
