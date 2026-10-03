# WP-J design note: Lemma 4.1 and the up phase

Status: design record (written before the implementation). Files: `Chazelle/Core/Lemma41*.lean` and `Chazelle/Core/UpPhase*.lean`.

## Goals

1. `lemma41_of : MergeSpec → ShootCutSpec O → SignKernelSpec → Lemma41Spec O`.
   `FullDegSpec`, `Lemma23Spec` and `ShearInvarianceSpec` are proved, so they are used directly.
2. `upPhase_of : OracleSpec-witness O (O.Valid) → Lemma41Spec O → BruteSpec → UpPhaseSpec (gradeCtx O)`.
   `GranularizeSpec`, `SetupSpec` facts and `SignKernelSpec` are proved and used directly.
   `ShootCutSpec O` enters only through `Lemma41Spec O`.

## Lemma 4.1 (program `l41S`, band `bL41`)

Input: handle `h` (grade table, `Λ = m h ≥ λ`), start `a`, length `L = b - a` with `2^(λ-1) < L ≤ 2^λ`, grade `λ ≥ 7`.

1. **Host.** Write a fresh `Host.whole n` (one item `run 0 (n-1)`). All descriptors used by the merges point to it. Table hosts are not reused, for two reasons:
   * `JunctionAt` needs one host for the three descriptors.
   * `JunctionWF` needs `HostRegular`, which `GradeRaw` does not give for the table hosts.
2. **Dyadic cover.** Greedy from `x = a`: take the largest `g < λ` with `2^g ∣ x` and `x + 2^g ≤ b`, and emit the piece `(g, x / 2^g)`. This gives `j ≤ 2λ` pieces, and `j ≥ 2` because `L > 2^(λ-1)`. Each piece is a *full* table chain: `(i + 1) 2^g ≤ b ≤ n - 1`, so `gradeLen = 2^g`.
3. **Leaf records.** Each leaf gets a fresh chain descriptor on the common host, with `s, m, topIdx, sideBeta` copied from the table descriptor (same chain), and the table's NF handle. Its granularity is `gradeGran g ≤ gradeGran (λ-1)`.
4. **Balanced merge tree.** Pair neighbours level by level; an odd element is carried up. There are `D = ⌈log₂ j⌉ ≤ ⌈log₂ λ⌉ + 1` levels. At level `t` (1-based):
   * `γ₀ = gradeGran (λ-1) + (t-1)`;
   * the target is `γ₀ + 1`, except at the last level, where it is `gradeGran λ`. `gradeGran_step` gives `gradeGran (λ-1) + D ≤ gradeGran λ`.
   * The oracle cap: `γ₀ + 1 ≤ gradeGran λ ≤ 2^(λ-1) - 1 < 2^(Λ-1)` by `gradeGran_cap`.
   * The degree cap is `4` (`fullDegSpec`). `SharedGeneric` holds by distinct heights of `Q`. `Ok` is `OkModel` with the whole host.
   * No granularity reset is needed: the revised schedule absorbs the merge losses.
5. **Whole-chain descriptor.** `s = s₁`, `m = m₁ + m₂`.
   * `topIdx` is the higher of the two tops: one height test by the sign kernel.
   * `sideBeta` is **always** copied from the part that holds the top (`L41.whole_sideBeta`, proved). When the top comes from the right part, it is not the shared vertex, which belongs to the left part. Vertices are indexed cyclically in `P`, so the neighbours agree.
   * The only geometric test is therefore the height comparison of the two tops: sign test `1`.
6. **Cost.**
   * Leaves: `Σ K ≤ c · 2^((1-β)λ)`, by Lemma 2.3 on `gradeGran g`.
   * Each level: `Σ (K₁ + K₂ + 1) ≤ c 2^λ / gradeGran (λ-1) + λ`.
   * Each merge costs `κ(4) (K₁+K₂+1) F G (H + λ + 2)`, with `F, G, H` of `ShootCutSpec` evaluated at `γ₀ + 1 ≤ gradeGran λ`.
   * Bridge to `lemma41Nat`:
     * `cutGran γ = gradeGran (⌈log₂ γ⌉) ≤ 1201 · 2^(⌈βλ⌉+12)^β`-type bounds via `clog_gradeGran_le`;
     * `F ≤ c λ 2^((β² + 2β)λ/3)`, `G ≤ c λ`, `H ≤ c 2^(β²λ)`;
     * exponent `1 - β/3 + 4β²/3 = 74/75` (`Cost.lemma41_exponent`).
   * The existing arithmetic of `Cost/UpPhase.lean` (`lemma41_assembly*`, `mergeTree*`) is reused where it matches.

## Up phase (program `upS`, band `bUp`)

For `g = 0 … p`, where `p = topGrade n`:

* **Row `g`.** Allocate the row of `3 · gradeCount n g` words. For each chain `i`:
  * **Descriptor.** Grade 0: `topIdx` by one height test, `sideBeta` by `bitGen` or `0`. Grade `g ≥ 1`: combine the two descriptors of grade `g-1` (chains `2i`, `2i+1`), or copy chain `2i` when it is the only one.
  * **NF of the chain.**
    * If `g < 7`: `BruteSpec` with `γ = gradeGran g`, at cost `≤ κ · 129³`.
    * Else if the chain is full, or short with `len > 2^(g-1)`: `Lemma41Spec` at `λ = g`.
    * Else it is a **short last chain** with `len ≤ 2^(g-1)`. It is the same interval as the last chain of grade `g-1`, and `GranularizeSpec` coarsens that NF from `gradeGran (g-1)` to `gradeGran g`.
  * **Oracle.** `O.prep` on (descriptor, NF, `gradeGran g`).
  * **Entry.** Write the triple (descriptor, NF, oracle handle).
* **Header.** After each row, set `m h := g + 1`. The header is `m h = Λ`, `m (h+1) =` setup handle, `m (h+2) =` row table.
* **Outputs.**
  * `coreReg 1 := h`;
  * `coreReg 2 :=` the NF of row `p`, chain `0` (the top chain; `gradeCount n p = 1`);
  * `cap = 2^p ≥ n - 1`.
* **Cost.**
  * `Σ_g gradeCount n g · (lemma41Nat g + oracle prep + O(1))`;
  * short-chain coarsenings `Σ_g c 2^((1-β)g) g`;
  * together `≤ κ (n+1)`, using `Cost/UpPhase` series lemmas (`chains_mul_lemma41Bound_le`, `chains_mul_lemma36PrepBound_le`, `upPhase_series_le`).
  * The budget gives `W ≥ κ (n+1) ≥ hostWords n` for `κ ≥ 128`.

## Spec review findings

| # | Finding | Disposition |
|---|---|---|
| J1 | `Lemma41Spec` needs `2^(λ-1) < b - a`. The short last chain of a grade (`gradeLen < 2^g`, the input is not padded) can be `≤ 2^(g-1)`. Such a chain needs a `gradeGran g`-canonical NF that neither `Lemma41Spec` nor `BruteSpec` gives within budget: brute force costs `(len+1)³`, summing to `Θ(n³)` over the grades. Counterexample shape: `n - 1 = 2^p + 1` makes the last chain of every grade `g ≤ p` a single edge. | **No spec change.** Use `GranularizeSpec` (proved): the chain is the last chain of grade `g-1`, whose `gradeGran (g-1)`-canonical NF is `gradeGran g`-semigranular. Obligation: semigranularity is monotone in `γ`, and granular implies semigranular. |
| J2 | Table hosts (`GradeRaw`) are only `HostWF`, not `HostRegular`, but `MergeSpec` needs `HostRegular` (via `JunctionWF`). | No spec change: Lemma 4.1 uses its own `Host.whole` host. |
| J3 | `ChainDescAt` stores `topIdx` and `sideBeta`, so every new chain descriptor needs geometry. A scan costs `O(m)` per merge, which exceeds `lemma41Nat` (`2^λ ≫ λ² 2^(74λ/75)`). | Constant time: compare the two part tops, and use `bitGen`'s six tests only when the top is the shared vertex. |
| J4 | `Lemma41Spec`/`MergeSpec` are consistent with the revised schedule. The merge depth `⌈log₂ j⌉ ≤ ⌈log₂ λ⌉ + 1` matches `gradeGran_step` exactly (`j ≤ 2λ`). | ok |

| J5 | **`Lemma41Spec`'s cost looks unachievable on this RAM.** The bound `κ (lemma41Nat λ + 1)` is independent of `n`, but the start `a` is arbitrary. Every canonical submap Lemma 4.1 can afford comes from the grade table: piece `(g, i)` is at `m (m (T + g)) + 3 i` with `i = ⌊x / 2^g⌋`. The machine has no natural division or shift (only `+`, truncated `-`, `<`, load/store). The memory outside the cells pinned by `GradeRaw` and `SetupAt` is arbitrary, and the setup record holds only `2^i` and `⌈βi⌉`. So the program cannot compute `⌊a / 2^g⌋` in a number of steps independent of `a`. Argument (not formalised): fix `λ = 7`. A run of `K` steps with `+`, `-`, `<` has at most `2^K` comparison outcomes. On each outcome class (an interval of values of `a`) the computed addresses are affine in `a`, and loads from unpinned cells return adversarial constants. `⌊a / 64⌋` is not affine on any interval longer than `64`, so `K ≥ log₂ (n / 128)`. Binary search over a row, or doubling with the `2^i` table, costs `Θ(log (n / 2^λ))` per call. With `≈ n / 2^λ` calls per grade, the up phase would cost `Θ(n)` per grade, i.e. `n log n` in total. | **Spec change needed** (SpecPhases, not WP-J-owned). Preferred fix: a halving table in the grade record. `GradeRaw` gets a clause `m (h + 3) = D ∧ ∀ x ≤ n, m (D + x) = x / 2`, built by the up phase in `O(n)`. Then `⌊x / 2^g⌋` costs `g ≤ λ` lookups, and the cover costs `O(λ²)`. The down phase (WP-M), which calls Lemma 4.1 on arbitrary region-boundary pieces, gets the same table. Alternative: `Lemma41Spec` takes the start as `(g₀, i₀)` with `a = i₀ 2^(g₀)`. That suffices for the up phase but not for WP-M. |

`J1`–`J4` need no spec change; `J5` does.

## Memory discipline of the merge loop (added during M2)

`MergeSpec` returns `NFWithin … (ALLOC')`, which is robust only below the new allocator. Its representation may use any cell below `ALLOC'`, including cells the caller wrote earlier. So after a merge, Lemma 4.1 **never writes below the current allocator**.

* The whole-chain descriptor `TD` is written at the allocator, which is then bumped by `5` before the merge.
* After the merge, a node cell `[descriptor, NF, previous cell]` is written at the allocator, which is bumped by `3`.
* At the end of a level, the level array `L_{t+1}` (two words per node) is written at the allocator by walking the back links.
* Every cell written earlier stays readable: all later writes are at or above every earlier allocator value, so robustness transfers (`Robust` below `A` is preserved by writes at `≥ A`).
* Leaves: the cover records (`[host, s, m, top, bit, NF]`) and `L₀` are written before any merge.

## Progress

M1 done (no `sorry`):
* `Lemma41Cover.lean`: `nextG`, `cover`, `mem_cover`, `cover_sum`, `cover_length_le` (`≤ 2λ` pieces).
* `Lemma41Levels.lean`: `lvlCount`, `lvlCount_clog`, `two_le_lvlCount`, `clog_le_of_le_two_mul`.
* `Lemma41Desc.lean`: `whole_topIdx`, `whole_sideBeta`.
* `UpPhaseGran.lean`: `Semigranular.mono`, `Granular.semigranular_of_le`.


M2/M3 (Lemma 4.1), files and main results:
* `Lemma41Ram6`–`Ram12`: one merge step (`pairS_exec`), the pair loop (`pairL_exec`), the carry,
  the rebuild of the level array, one level (`level_exec`) and the merge tree (`tree_exec`),
  with the ALLOC growth bounded by the step count.
* `Lemma41Cost1`: the combinatorial cost of the tree (`totCost_le`): leaves are tracked as a
  sublist of the first level, merged nodes have granularity `> γ'_{λ-1}`.
* `Lemma41Tab`: robust facts pin their cells below the bound (`tab_lt`).
* `Lemma41Pro`, `Lemma41Leaf`, `Lemma41Main`, `Lemma41Exec`: the prologue (constants, table
  reads, `Gλ` by a clog loop and a multiplication loop, the whole host), the leaves as a level,
  `l41_exec`.
* `Lemma41Cover2`: at most two cover pieces per grade (`cover_weight_le`).
* `Lemma41Bridge`: `l41Big ≤ K (lemma41Nat λ + 1)` (all bounds in `E = 2^(λ/75)`).
* `Lemma41Of`: `lemma41_of : MergeSpec → ShootCutSpec O → Lemma41Spec O`.

## Up phase: implementation plan (M4/M5)

Registers in band `bUp = 17` (`170000 …`); calls: `BruteSpec` (band 18), `GranularizeSpec`
(band 9), `Lemma41Spec O` (bands of Lemma 4.1), `O.prep` (`O.bands`). Memory from the entry
allocator `A₀`:
1. halving table `D = A₀`, `n + 2` words, `m (D + x) = x / 2` (loop, ALLOC `+2` per step);
2. the whole host (7 words) shared by all table descriptors;
3. the grade record `h = [Λ, S, T, D]` and the row table `T` (`p + 1` words);
4. for `g = 0 … p` (with `m h = g` during grade `g`): the row (`3 · gradeCount n g` words), and
   for each chain `i`: descriptor (grade 0: one height test and `bitS` of WP-K; grade `g ≥ 1`:
   the union of the children `2i`, `2i+1` by `descS` of Lemma 4.1, or the child `2i` itself),
   NF (`g < 7`: brute force; `len > 2^(g-1)`: Lemma 4.1; else `GranularizeSpec` on the child's
   NF with a model descriptor `[0, desc]`), oracle (`O.prep`), entry `[desc, NF, oracle]`;
   then `m h := g + 1`;
5. outputs: `coreReg 1 := h`, `coreReg 2 :=` NF of chain `(p, 0)` (the top chain).
`gradeCount` is carried by halving (`(n-2)/2^(g+1) = ((n-2)/2^g)/2`), `γ'_g` by the setup tables
and a `⌈log₂ g⌉` loop. Cost: halving `O(n)`, brute `O(n)` (grades `< 7`), Lemma 4.1
`Σ_g count_g lemma41Nat g = O(n)`, coarsenings (one per grade) and preprocessing
`Σ_g count_g 2^((1-β)g) g = O(n)`.

## Milestones

- **M1.** Math files: `Lemma41Cover` (the dyadic cover), `Lemma41Sched` (levels and targets), descriptor lemmas.
- **M2.** Lemma 4.1 RAM: host, cover, leaves, merge loop, descriptors.
- **M3.** `Lemma41Spec` cost bridge.
- **M4.** Up-phase RAM.
- **M5.** Up-phase cost.

## Up phase: files (M4/M5)

* `UpPhase1`–`UpPhase8`: the halving table, the grade-0 descriptor, the union of two
  descriptors, the calls (brute force, Lemma 4.1, oracle preprocessing, coarsening with a model
  descriptor), `lenS`, `descU`, `nfU` (three cases).
* `UpPhase9`: `UpEntry`, `UpTab` (the grade record with every descriptor on the whole host
  `hp`, plus bounds of the setup record, the halving table and the rows below `A`), `Cells` (the
  linked cells of the current grade); `upTab_gradeRaw`, `holds_of_upTab`.
* `UpPhase10`–`UpPhase13`: `URegs` (the registers of a grade), `Kept` (the register frame),
  `cellB`, `descU_exec`, `nfU_exec`, `chainS_exec` (one chain, cost `stepB g`).
* `UpPhase14`: `chainsL_exec` (all chains of a grade).  `UpPhase15`: `rowS_exec` (the row of
  three words per chain, rebuilt from the back links).  `UpPhase16`/`17`: the new record
  `[g + 1, S, T', D]`, the copied row table, the registers of the next grade (the chain count
  by the halving table, `γ'_{g+1}` by `clogS`/`mulS`).
* `UpPhase18`/`19`: `GradeInv`, `gradeB_exec` (one grade).  `UpPhase20`: `gradesL_exec`.
* `UpPhase21`: initialisation.  `UpPhaseCost`/`Cost2`: `stepB g + 19 ≤ K₁ 2^g 2^(-g/76)`
  and `upT n ≤ K n`.  `UpPhaseOf`: `upPhase_of`, `upPhase_of'`.

Finding J6 (accepted): `OracleIface.Valid`'s preprocessing post needs the oracle triple below
the new allocator (`rd c' bOPrep 3 + 3 ≤ c'.nreg ALLOC`), otherwise `GradeRaw` cannot be kept
robust.
