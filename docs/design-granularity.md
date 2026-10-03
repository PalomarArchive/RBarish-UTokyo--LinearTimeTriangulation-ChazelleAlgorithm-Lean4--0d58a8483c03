# WP-F design note: merge-layer assembly (`fuseSpec_of`, `mergeSpec_of`)

Status: F-G3, F-G2 (a), F-G6 and the `OkModel` hypothesis of `RestoreSpec` were
adopted in the specs (design doc §10.o).  `mergeSpec_of` is in `MergeAsm*.lean`, the fusion
assembly in `FuseAsm*.lean`; §5 records the fusion's implementation notes.

## 1. `mergeSpec_of : FuseSpec → RestoreSpec → GranularizeSpec → MergeSpec`

### Program `mergeMk sh cu`

1. **Model descriptor.**  Allocate 6 words at `B = ALLOC`: `m B = 0`, then copy the five words
   of the whole-chain descriptor (`rd bMerge 2`) to `B+1 … B+5`.  This gives `ModelDescAt m B
   (Qof P) (chainModel J.whole)`, and `ModelDescWF` from `JunctionWF`, which gives `ChainWF` of
   the copied words.
2. **Fuse.**  Set `bFuse 0..6, 8` from `bMerge 0..5, 7, 9`, with `γ := γ₀` and `D := D`.  Run
   `fuseMk sh`.  The inputs are `γ₀`-semigranular because `γᵢ ≤ γ₀` (`Semigranular.mono`) and
   `DegLe D` holds by canonicity.  Output: `K ≤ 2(K₁+K₂)+7` chords, `DegLe (capF D)`,
   semigranular at `γ₀ + 1`.
3. **Restore.**  `bRestore 0 := B`, `1 :=` the fused NF, `2 := capF D`, `3 := D`,
   `4 := γ₀ + 1`, `6 :=` the context.  The preconditions come from `GoodModel` (`J.P.Simple`),
   `Ok`, `FullDegLe`, and `γ₀ + 1 ≤ cap`.  Run `restoreMk sh cu`.
4. **Granularize.**  `bGran 0 := B`, `1 :=` the restored NF, `2 := D` (≥ 1), `3 := γ` (≥ γ₀+1,
   `Semigranular.mono`).  Copy output `bGran 4` to `bMerge 8`.

Frames: all bands used are in `mergeBands ∪ oracleBands`, and `bMerge` survives every call.  The
context `X.holds` survives the allocations by `MemCtx.mono`/`local_` and `CapLocal`.  NF and
descriptor facts survive via `Robust.frame`.  The ∀/∃ shape of the posts composes: each post is
instantiated with the `J` of `MergeSpec`'s post.

### Cost: the pieces do not compose as stated

The merge budget is `κ D (K₁+K₂+1) · F(γ₀+1) · G(γ₀+1) · (H(γ₀+1) + ⌈log₂(m+1)⌉ + 1)`.

* **F-G1 (Restore's `⌈log₂ γ⌉`).**  `RestoreSpec`'s cost has a term `⌈log₂ γ⌉` (at
  `γ = γ₀ + 1`); `MergeSpec`'s budget has none, and nothing bounds `γ₀` by `m`.
  *Counterexample:* take `F, G, H` constant, `m` fixed and `γ₀ → ∞`.  A restore that pads to its
  full bound satisfies `RestoreSpec` and exceeds any `κ(D)·(K₁+K₂+1)·(c + log m)`.
  *Implementation fix:* pass `γ_R := min(γ₀+1, size M)` in `bRestore 4`.  Every region weight is
  at most `M.size ≤ 2m+7` (needs the easy lemma `arcWt ≤ size`, hence `weight ≤ size`), so the
  fused map is `γ_R`-semigranular and `⌈log₂ γ_R⌉ ≤ ⌈log₂(m+1)⌉ + 3`.  But then the oracle costs
  are `F(γ_R)` etc., not `F(γ₀+1)`: see F-G2.
* **F-G2 (non-monotone `F, G, H`).**  Fuse costs `F(γ₀)` and restore (with the fix above) costs
  `F(γ_R), G(γ_R), H(γ_R)`, while the budget has `F(γ₀+1), …`.  The functions are arbitrary, so
  this is not comparable.  Two possible fixes:
  - (a) *spec:* add `Monotone F → Monotone G → Monotone H →` to `MergeSpec`.  This is harmless
    for the real oracles.
  - (b) *implementation:* wrap the oracles.  Define `sh' :=` "load `γ₀+1` via the context handle
    into `bShoot 9`; restore handle; `sh`".  Use a per-call context `X'` (a 2-word block
    `[g, γ₀+1]`, `X'.cap ≡ γ₀+1`, `X'.holds` requiring `γ₀+1 ≤ X.cap`), and constant cost
    functions `F' := F(γ₀+1)+c`, etc.  Instantiate `FuseSpec`/`RestoreSpec` with `F', G', H', X'`
    chosen after the configuration is fixed.  This is sound but heavy (it re-proves
    `ShooterOK`/`CutterOK` for the wrappers).
* **F-G3 (no bound on the restored chord count) — needs a spec change.**  `GranularizeSpec`
  costs `κ D (K'(⌈log₂ K'⌉+1)+1)`, where `K' = c.nmem (rd bGran 1)` is the chord count of
  restore's output.  `RestoreSpec`'s post does not bound `K'`.  The post allows `N'` to be the
  full augmented map: it is conformal by `FullDegLe D`, contains `N.F`, and is semigranular by
  monotonicity.  `K'` is then `Θ(m)`, while the merge budget has no factor linear in `m`.
  *Counterexample:* `γ₀ ≥ size`, so `K₁ = K₂ = 0` is canonical; `F, G, H` constant.  The budget
  is `O_D(log m)`, and a granularize allowed `Θ(m log m)` steps on `Θ(m)` chords exceeds it.
  The cost of restore does not bound `K'` either: the output's records may lie in old memory,
  since `NFWithin` only needs them below the new allocator.
  *Proposed fix:* add to `RestoreSpec`'s post
  `N'.nChords ≤ cR (rd c bRestore 2) (rd c bRestore 3) * (N.nChords + 1)`, with an existential
  `cR` next to `κ`.  Lemmas 3.2–3.4 add `O_D(K)` chords, and `restoreSpec_of_find` should
  provide it.  Alternatively, bound `K'` in `MergeSpec`'s cost.
* **F-G4 (log factors).**  These are fine once the pieces above are in place.
  - `⌈log₂(K₁+K₂+1)⌉` (fuse) and `⌈log₂(K+1)⌉` (restore): Lemma 2.3 (`lemma23`) on the canonical
    inputs gives `Kᵢ ≤ c(D)(sizeᵢ+1) ≤ c(D)(2m+8)`.
  - `⌈log₂ K'⌉` (granularize): use F-G3, or a chord-family bound `|F| ≤ c·W.n` (from
    `ncard_chords_at_le`).
  - `1 ≤ F(γ₀+1)` and `1 ≤ G(γ₀+1)`: `RestoreDrvPos.oracle_pos`.

## 2. `fuseSpec_of : SweepSpec → BuildNFSpec → (sort kernel) → FuseSpec`

### Program `fuseMk sh`

1. Write the query lists.
   - **Side 0:** for each chord record `(h, lp, rp)` of `N₁`, the left end `(lp, h+1)` with
     direction `1` and the right end `(rp, h+1)` with direction `-1`.  Add the shared vertex and
     the top of `C₁`, both directions: at most `2K₁ + 3` queries.
   - **Side 1:** likewise for `N₂`, plus the top of `C₂` and the cap origin.
2. Run the sweep twice (sides `0`, `1`).
3. Collect the records with flag `1`, sort them, and remove duplicates (`ChordTriplesOK` needs
   `Nodup` of the chord *sets*, so equal sets must have equal triples: to check for `Attached`
   records).
4. Run BuildNF on the whole-chain model descriptor.
   - `N.F = J.fusion S₁ S₂ ∪ glueChords J`: from `SeesInWhole`, the definitions of `fusion`,
     `topChords`, `capChords`, and a completeness argument over the query list.
   - `nChords ≤ 2(K₁+K₂)+7`.
   - Weight: `FuseMath.fusionWeightSpec`.
   - Degree: `FuseDeg.fusionDegSpec` (its `capF` becomes `FuseSpec`'s `capF`).
   - Cost: two sweeps with `L ≤ 2K+4`, plus `O(K log K)`.

### Composition gaps

* **F-G6 (`ChainTopStrict`) — needs a spec change.**  `SweepSpec` requires
  `ChainTopStrict J.left ∧ ChainTopStrict J.right`; `FuseSpec` (and `MergeSpec`) do not provide
  it.  It is not derivable in the down phase: a host item `.pt (.onEdge e h)` at the height of
  the top vertex `h`, adjacent to it on the host curve, gives a horizontal top edge.  Then every
  point of that edge is at the top height and `ChainTopStrict` fails, while `J.P.Simple` and
  `SharedGeneric J` can still hold.  *Fix:* add `ChainTopStrict J.left ∧ ChainTopStrict J.right`
  to the preconditions of `FuseSpec` and `MergeSpec` (automatic in the up phase, where heights
  are distinct), or drop it from `SweepSpec`.
* **Resolved (no spec problem).**  Chord-end queries are valid (`FuseAsm.queryOK_ends`: an
  attached admissible record's ends are proper positions at a height `≤ top(Cᵢ)` (`augChords`),
  and the chord enters their left sectors, hence the horizontal direction along the chord).  Equal
  chord sets have equal triples (`FuseAsm.rec_eq_of_toSet`: distinct vertex heights of `Q` fix
  `h`, `WalkAx.attach_unique` fixes `lp`, `rp`), so deduplicating triples gives `Nodup` of the
  chord sets.
* **Queries at points (shared vertex, tops, cap origin).**  The query position is found at run
  time by the WP-D2 primitive `arrivalPos` (the position of the point whose left sector contains
  the direction); if there is none, the direction is not free in `Cᵢ`, hence not in `C`, and the
  query is dropped (no chord).
* **Previously listed to check:** `QueryOK` needs each query's height code `≥ 1`, height
  `≤ top(C_i)`, and direction into the left sector.
  - Chord ends of `Sᵢ` satisfy the first two if chain-model chords lie at vertex heights of
    `Cᵢ` (to confirm from `Model.Adm`).
  - The direction condition may need the companion walk edge (the other side of the same chain
    edge) for the right end, the tops and the cap origin; `QueryOK`'s docstring (m2) says so.
  - The shared vertex (vertex `m₁` of `C`) is queried from `C₁`'s walk at its last vertex.

## 3. Plan

- Files `Chazelle/Core/MergeAsm*.lean`:
  - the descriptor copy and its `ModelDescAt`/`ModelDescWF`;
  - band marshalling;
  - `weight_le_size`;
  - the cost algebra;
  - `mergeSpec_of`, after the F-G1/F-G2/F-G3 decision.
- Files `Chazelle/Core/FuseAsm*.lean`:
  - query-list generation;
  - result collection and dedup;
  - the query-completeness math (`N.F = fusion ∪ glue`);
  - `fuseSpec_of`, after the F-G6 decision.

## 4. The fusion driver (`FuseAsm*`), detailed plan

Bands used: `bFuse` (registers `70000 …`), `bSweep` (sweep arguments), `bLocate`/`bSign`
(`arrivalPos`), `bBuild`/`bSort` (BuildNF, sort), oracle bands (inside the sweep).

1. **Query lists.**
   - Side 0: `endQL N₁.chords`, written by `qlLoop` (`FuseAsmList`); `endQL_ok` gives validity
     and `geoQ = endQ S₁`.
   - Then the point queries of side 0: the shared vertex (both directions) and the top of `C₁`
     (both directions).  If the cap's far arm is on `C₁` and the shared vertex is an extremum,
     also the cap origin.
   - Each point query is placed with `arrivalPos` (`queryOK_of_arrival`, height code of the host
     point) or dropped when there is no position (`arrival_of_free` shows the direction is then
     not free in `C`).
   - Side 1 is the same with `N₂`, the top of `C₂`, and the cap origin if its far arm is on `C₂`.
     The shared vertex is queried once, from side 0.
2. **Two sweeps** (`SweepSpec`, side `0` then `1`).  The results `R₀`, `R₁` satisfy
   `SeesInWhole`.
3. **Collection** (`clLoop`, `FuseAsmColl`): the triples with flag `1`.  `collect_eq` gives
   chords = `shots (geoQ …)`.  `shots_eq_of` accounts for the dropped queries, and
   `fused_eq_shots` gives chords = `J.fusion S₁ S₂ ∪ glueChords J`.
4. **Deduplication.**
   - Sort the collected triples (`SortR.sortStmt`, lexicographic comparator on the three words),
     then keep a triple iff it differs from its predecessor.
   - `rec_eq_of_toSet` gives that distinct triples are distinct chords (`Nodup` for
     `ChordTriplesOK`).
   - The admissibility and attachment conditions come from `SeesInWhole` and `FuseDeg.fuse_adm`.
5. **BuildNF** on a model descriptor of `C` (as in `descS`, on `bFuse` registers).
6. **Postconditions.**
   - `N.F = fusion ∪ glue`.
   - `N.nChords ≤ 2 (K₁ + K₂) + 7`: at most `2K₁ + 2K₂` end queries, plus 2 shared, 4 top and
     1 cap query; the output count is at most the number of queries.
   - Degree from `FuseDeg.fusionDegSpec`; weight from `FuseMath.fusionWeightSpec`.
7. **Cost.**
   - Two sweeps with `L ≤ 2K + 5` queries each.
   - Collection and deduplication are `O(K log K)`; BuildNF is `O(K log K)`.
   - All of this fits within `κ D (K₁ + K₂ + 1) (F γ + ⌈log₂ (K₁ + K₂ + 1)⌉ + 1)`.

## 5. Implementation status of the fusion (`FuseAsm*`)

- Record heights: `SeesInWhole` does not bound the record's height index, so the collection
  takes `h` from the query's height code minus 1 (`collectQ`, `FuseAsmHt`, `FuseAsmCollQ`).
  This workaround was approved; the specs are unchanged.
- Point queries (`FuseAsmPtRam`, `FuseAsmPtStage`, `FuseAsmCapStage`): `arrivalPos` at
  `(6 + tpos C k, 0)` for chain vertices, and at `(6 + tpos C k, code)` for the cap origin on
  the far arm (`capPos₀`, `capPos₁`). The height index comes from `hvPrim` or `capPrim`.
- Query lists (`FuseAsmSide*`): side 0 is `endQL N₁ ++ v₁ v₀ t₁ t₀ k₀`; side 1 is
  `endQL N₂ ++ t'₁ t'₀ k₁`. `cover_of` proves that the geometric queries cover the query set
  of `fused_eq_shots`.
- Driver (`FuseAsmMain.fuseRun`): `sideQ₀`, sweep 0, `sideQ₁`, sweep 1, `collectS`,
  `ddRun`, then `bldStage` (a model descriptor plus `BuildNF`). The costs are in
  `FuseAsmCost.fuse_total`.
- `fuseSpec_of : SweepSpec → BuildNFSpec → FuseSpec` (`FuseAsmSpec`).
- Toolchain note: `omega` hits the maximum recursion depth on hypotheses of the form
  `x + (y + c) ≤ W` with large literals. Left-associate them first
  (`simp only [← Nat.add_assoc]`).
