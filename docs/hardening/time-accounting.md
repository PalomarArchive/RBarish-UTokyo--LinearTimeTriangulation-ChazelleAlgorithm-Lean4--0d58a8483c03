# Stage-by-stage time accounting of the named program

This note explains how the global bound `chazelleC · (n + 1)` of `chazelleProgram_correct` is
made of the costs of the stages, and how every charged operation is connected to actual machine
transitions. In short:

* nothing is charged outside `Exec` derivations;
* `Exec` charges exactly the executed machine instructions (`docs/hardening/structured-refinement.md`);
* amortised and recurrence arguments are proved about the *cost index* of `Exec` derivations,
  never about an abstract cost function.

## 1. The constants (`Chazelle/Hardening/Program/Defs.lean`)

Write `core` for the step constant of the visibility-map stage. The constants of the named program
are read off the proof of the main theorem (`Chazelle/Hardening/Program/Correct.lean`):

```
core       = 64 + κU + κD + 700          setup, up phase, down phase, output of the trapezoid table
chazelleCUnguarded = core + 10000 + 1    + final stage + the final halt          (chzCf)
chazelleC  = 4 · (core + 10000) + 1      read guards cost at most 4× (Exec.guard)  (chzCfG)
chazelleK  = (core + 3) + core + 100 + 1 word bound: core words, allocator ≤ core steps,
                                         final-stage words, one spare             (chzKf)
```

with

* `κU = (312 · chzK1N κB κL κG κO + 3200) + 300`. This is the up phase (Lemma 3.4: grades,
  coarsenings, normal forms, ray-shooting structures). The pieces:
  * `κB` is the brute-force leaves;
  * `κL = L41.lvK (merge constant) (shooter constant) + 400` is the merge tree of Lemma 4.1;
  * `κG` is granularization;
  * `κO = OracleR.κq` is the query constant of the Lemma 3.6 oracle.

  The bound `upT ≤ (312 K1 + 3200) n` is `Up.upT_le_real`. It sums the per-grade costs over
  all grades: a geometric series in the grade, since the grade-`g` chains cost `O(Y g)` each
  (`Up.lemma41Nat_le`, `Up.Yg_le`).
* `κD = κT + topK(…) + 2 · potConst(…) + (2^30 + 2) + 300`. This is the down phase (Lemma 3.5
  recursion). The terms are:
  * `κT`: the transition from the up phase;
  * `topK`: the base case (region loop, host expansion, splitting, sorted normal forms);
  * `2 · potConst`: the level loop;
  * `2^30 + 2`: the level guard.

  The level loop is amortised by a potential (`DrvR.pot_lvlBudget_le`:
  `pot ≤ potConst C K₁ · 2^p`), with the per-level arithmetic `DrvLC.lvCostSpec`.
* The final stage costs `10000 (n + 1)` (`Final.finalStage`: diagonals, orientation, splitting
  into mountains, ear clipping, emission).

The merge (`MergeAsm.κM`) appears inside both phases. It is the fusion of Lemma 3.5 (sweep,
build), conformality restoration (`Restore.κRestore`), and granularization. Its constants are
functions of the degree cap `D`, so they are evaluated at `D = 4` (up phase) and `D = 130` (down
phase).

## 2. How each bound is attached to transitions

Every stage specification has the form `Meets s Bs Pre Post cost` or an explicit
`∃ c' k, Exec P W s c c' k ∧ k ≤ … ∧ …`. The cost `k` is the index of an `Exec` derivation. The
composition rules only add these indices:

* `Exec.seq` adds `k₁ + k₂`;
* a conditional adds `1` or `2`;
* a loop adds `2` per iteration plus the body.

Loops with amortised bounds use `Exec.loop_potential`, `Exec.loop_bounded` and
`Exec.whileLtN_bounded`. A potential `Φ` on configurations must pay for each iteration
(`Φ c' + k + 2 ≤ Φ c`), so the amortisation is a statement about the actual executed iterations.
Recurrences over levels (down phase) and grades (up phase) are proved about the cost indices
returned by the corresponding loop lemmas.

The top composition is `chz_assemble` / `chz_assemble_safe`
(`Chazelle/Hardening/Program/Assemble.lean`, `SafeAssemble.lean`): `Exec.seq` of the two
stages, `runsWithin_of_exec` (`+1` for `halt`), and for the guarded program `Exec.guard` (`≤ 4×`).

## 3. Every operation is an instruction

There is no operation the algorithm uses that is not a sequence of primitive instructions:

* **Input processing.** `inputSize`, `readX`, `readY`, one unit each (guarded reads: at most 5
  instructions).
* **Data structures and hierarchy.** Chain descriptors, normal forms, grade tables, oracle
  structures, trapezoid and chord tables all live in natural/real memory. They are built with
  `storeN`/`storeR` and read with `loadN`/`loadR`. Their layouts are the `…At` predicates of
  `Chazelle/Core/Spec*.lean`.
* **Allocation.** Bumping the allocator register `ALLOC` with `addN` is one instruction. Fresh
  memory reads `0` at no cost (`docs/hardening/unit-cost-convention.md`).
* **Searching, sorting, copying, traversal.** These are `Stmt` loops (`SweepIo.S0C.lsearchS`,
  `DownNF.sortedStmt`, the walk loops of the sweep, …), charged through `Exec`.
* **Degeneracy handling.** Symbolic comparisons are exact sign tests made of `subR`/`mulR`
  and branches (`docs/hardening/degeneracies.md`).
* **Output.** Each triangle is one `emit`.

The flat program has 5 379 788 170 instructions (`chazelleProgram_length`), so code size is not
a runtime cost. On a given input only the executed instructions are charged. In particular the
down-phase level loop is skipped unless `n ≥ 2^30 + 2` (the guard `DrvR.guardS`).

## 4. Size of the constants (`Chazelle/Hardening/Constants/Bounds.lean`)

The constants are closed expressions. Their size is certified without evaluating them:

```
2^(2^31 + 617673) ≤ chazelleC < 2^(2^31 + 617675)      chazelleC_log_bounds
2^(2^31 + 617672) ≤ chazelleK < 2^(2^31 + 617674)      chazelleK_log_bounds
2^(2^31) < chazelleC < 2^(2^32),  2^(2^31) < chazelleK < 2^(2^32)
```

So `chazelleC` has `⌊log₁₀ chazelleC⌋ + 1 ≈ log₁₀2 · (2^31 + 617674) ≈ 6.466 · 10^8` decimal
digits. The bounds pin it to exactly 646 642 932 digits, and the same holds for `chazelleK`
(`≈ chazelleC / 2`, one bit less). The dominant exponent is `2^31`, not `2^30`.

Where the exponent comes from (`chazelleC = 4 (core + 10000) + 1`; `core + 10000 = topK + S`):

* **`Γ² = 2^(2^31+30)`.** `topK κR κS κD κB Cc Γ` (the top level of the down phase,
  `DrvB.BTop.topK`) contains `κR (3Cc+1)(5Γ+9)(Γ+3)`. Here `Γ = 2^(2^30+15)` is the size cap of the
  base case, and it enters twice. So `15 κR Cc Γ² ≤ topK ≤ 16 κR Cc Γ²` (`cbTop_bounds`).
* **`Cc ≈ 2^617620`.** `Cc = ∑ λ < 2^30+3, lvCnt λ` lies in `[cntMax, 2 cntMax]` (`cbCc_bounds`).
  * `cntMax = G^[4005] base`: the count map `G` of `DownPhaseMathCount` multiplies by
    `2^135 · 591361 ≈ 2^154.17` at each of the `cntLam = 5 (5 · 157 + 16) = 4005` levels below the
    contraction threshold.
  * `base ≈ 2^154.2`.
  * Hence `2^540809 · 1182721 · 591361^4005 ≤ cntMax ≤ 2^540809 · 1182722 · 591362^4005`
    (`cbM_bounds`).
* **`4 · 15 · κR ≈ 2^23.8`.** `κR = DrvB.κR 3000 40 + 60 = 242590`, and `4` is the read-guard
  factor.
* **The rest is negligible.**
  * The up phase is `≤ 10^102 · 2^4144`. The merge constant at `D = 4` has
    `supTo (2^(d+1))² = 2^4144`.
  * The potential constant is `≤ 10^136 · cntMax · 2^2230816`. The merge constant at `D = 130`
    has `capF 130 = 1115407`.
  * `κT` and `2^30 + 2` are small.
  * Together, `4 S + 1 ≤ κR Cc Γ²` (`cb_S_le`).

The proofs never evaluate a tower:

* `chazelleC = 4 (core + 10000) + 1` is proved by rewriting with the equation lemmas of named
  pieces until both sides are syntactically equal (`Constants/Shape.lean`). A definitional
  comparison of two different arithmetic terms would make the elaborator or the kernel evaluate
  them, and with the towers inside that runs out of memory.
* Big powers are variables for `omega`, `ring` and `norm_num`. The numerals `591361^4005` are
  bounded in chunks (`(591361^89)^45`, `Constants/Numerals.lean`), so no numeral above about
  2800 bits is ever computed.
* Every sub-constant is computable and bounded. The oracle constants are their values
  (`κq = 2 · 10^12`), and none comes from `Classical.choose`.

These are bounds on the **constants of the proof**, not on the program's real cost. The `2^31`
comes from the worst-case accounting of the base case and the level guard of the down phase. The
22-gon run takes about 5.6 · 10^6 steps, about 245 000 per vertex.
