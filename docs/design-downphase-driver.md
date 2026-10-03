# The down-phase driver: design for `downPhase_of`

Work package: WP-M (driver). Files: `Chazelle/Core/DownPhaseDrv*.lean`.

Status: design record, written before the RAM code (now implemented in the files above; they
are the reference where they differ).  **§8 lists the spec problems found.**

Background:
* the overall plan is `docs/design-downphase.md` (§§2–9);
* the already-proved pieces are in `docs/design-downphase-nf.md`:
  * `HostFullDegSpec`;
  * `BuildNFSortedSpec`;
  * `DropAugSpec`;
  * `DownStep.downStep` and `downStep_level`.

## 0. Goal statement

```lean
theorem downPhase_of (O : OracleIface) (hO : O.Valid) (hsc : ShootCutSpec O)
    (h41 : Lemma41Spec O) (hbr : BruteSpec) (hme : MergeSpec) (hgr : GranularizeSpec)
    (hbu : BuildNFSpec) (hbs : BuildNFSortedSpec) (hda : DropAugSpec) (hsk : SignKernelSpec)
    (hlo : LocateSpec) (hhd : HostFullDegSpec) (hfind : Restore.FindSpec)
    (hio : IOrc.InteriorOraclesSpec O)    -- the E7-B adapters, see §5.3
    : DownPhaseSpec (gradeCtx O)
```

About the hypotheses:
* All of them are existing specs, except `hio`, which is the adapters' final statement
  (`design-downphase.md` §9).
* `BuildNFSpec`, `SignKernelSpec` and `LocateSpec` are proved already. They are listed for
  uniformity; they may be discharged inside the theorem.
* `DownPhaseSpec`'s precondition has no `hostWords`. It comes from the budget `κ ≥ 136`, as in
  the other phases.

## 1. Re-deriving γ₁

Merge plan per region (wpm §2.3 (c)–(e) and M6):

1. **Pieces.**
   * At level `λ`, (I2) gives arc weight `≤ 2^(⌈βλ⌉+12) = 2 · 2^μ`, where `μ = ⌈βλ⌉ + 11`.
   * So every arc splits into `≤ 2` Q-portions of `≤ 2^μ` edges each.
   * The one arc that passes the index wrap `v_{n-1} v_0` gets one more cut, because
     `Lemma41Spec`/`BruteSpec` need `a + len + 1 ≤ n`.
   * Long leaves: `≤ 2 · 5 + 1 = 11`. There are `≤ deg + 1 = 5` arcs (`ArcsPerRegionSpec`).
2. **Connectors.**
   * There is one connector per chord edge of `R*` other than `g`, plus the two half-connectors
     at the ends of the chain `C_R` (at `g`).
   * Connectors: `≤ 3 + 2 = 5`.
   * So there are `≤ 16` leaves and `≤ 15` merges.
3. **Leaf granularity.**
   * A long leaf of grade `g ≤ μ` is `γ'_g`-canonical (Lemma 4.1 or Brute; for Brute take
     `γ = γ'_μ` directly).
   * B3′ (`boxTransport_nf`, dropping wall chords) makes it `2γ'_g`-semigranular.
   * Granularize in the `R*`-chain model, with target `2γ'_μ` and cap `D_H`, gives a
     `2γ'_μ`-canonical leaf. `gradeGran` is monotone because `ceilBeta_mono` holds.
   * A connector of `m` edges is the empty map. It is `2m`-canonical, and `2m ≤ 2γ'_μ`.
4. **Merges.**
   * The accumulation is sequential. Merge `j` has `γ₀ = 2γ'_μ + j - 1` and target
     `2γ'_μ + j` (`fuseLoss = 1`).
   * After `≤ 15` merges: **γ₁ = 2γ'_μ + 15**.
   * This is `DownStep.gamma1 μ`, so **the formula stands**.
   * `gamma1_le`: `γ₁ ≤ 2^(⌈βμ⌉+12)`, which is the (I2) bound of index `μ`. The factor 2 is
     absorbed at the next level by the 2-piece split (M6 point 4), so the recursion index stays
     `μ`.
   * Transition: T3 gives `2γ'_p + 1 ≤ 2^(⌈βp⌉+12)`. The first level is the same.

The oracle weight needed by a merge is `γ₀ + 1 ≤ γ₁`. Restoration needs `γ ≤ 2^(⌈βμ⌉+12)`.
Both must be `≤ X.cap ≥ n - 1`. This holds once `n ≥ n₀`, a constant. For `n < n₀` the
driver goes straight to the base case (§4.4): the whole interior is then one region of bounded
size.

## 2. Level invariant `Inv(λ)`

This is wpm §2.1, made precise.

### 2.1 Memory

Below the allocator, robust:
* an interior NF `N` (`IsNF I Q N`, `N.dec = []`);
* its chord triple list `L` (`ChordListAt`, `L = N.chords.map (h, lp, rp)`);
* its event list `E` (`seg`, a `codeLe`-sorted permutation of `range (2K)`, with
  `N = buildNF I Q L E`);
* the context handle and the setup data, which are untouched.

### 2.2 Math

Let `S = N.F I Q`.
* (I1) `I.DegLe S 4`.
* (I2) `I.Semigranular S (2^(⌈βλ⌉+12))`.
* (I3) `K ≤ c₁ (2^p / 2^⌈βλ⌉ + 1)`.
* (I4) is contained in `IsNF`.

The augmented-chord list of wpm §2.1 is **not needed**. `dropAug` recomputes "vertex chord"
from the record (`mem_full_iff`).

## 3. Top-level driver

```
downDrv := transition ; λ := p ;
           while 16 ≤ λ ∧ n ≥ n₀ : level(λ) ; λ := ⌈λ/5⌉ + 11   -- the ⌈i/5⌉ table of SetupAt
           base ; write coreReg 3
```

The cost follows `Cost.DownRecurrence T a b p 16` for `T λ` = the cost from `Inv(λ)` to the
end:
* the step is `downStep_cost_le`;
* the base is `≤ b 2^p`;
* `DownRecurrence.le_linear` gives `≤ (b + 4500³·3000·a) 2^p ≤ C (n + 1)`;
* the transition costs `O(n)`.

## 4. Components

### 4.1 Transition (band `bTrans`; the math is `Trans.transition`, T1–T4, proved)

1. **LeftInside.** Find the lowest vertex by a scan of `n` reads, then do one sign test. Write
   the interior descriptor `[1, bit]`.
2. **Filter / clip.** One pass over the records of the top-chain NF (in `coreReg 2`):
   * keep the chords whose ends are on the inner side and which do not cross `e_{n-1}`;
   * clip a chord that crosses `e_{n-1}` (one sign test) to `.onEdge (n-1) h`;
   * map chain walk edges `6 … 2m+5` (side A/B by the bit) to interior walk edges. This is
     index arithmetic.
3. **Sort.** Use `BuildNFSpec`: `K₀ log K₀ ≤ n^{4/5} log n`.
4. **Output.** `Inv(p)` holds with `E` = the events of the output. `BuildNFSpec` only gives
   *some* sorted `E`, so the events are rebuilt by one linear pass that reads the NF arcs
   (§4.2(g)).

New math:
* (T-R1) the RAM filter computes `pieces Q F₀`: its records are the pieces' records;
* (T-R2) the index map from the chain walk to the interior walk.

### 4.2 One level: the region loop (bands `bDown`, `bDownDrv`)

The loop runs over the regions `r < N.nRegions` of the current NF. The cost per region must be
`O(lemma41Bound μ)`, and the global work per level `O(K_λ)`. **Nothing may be linear in the
region's size.** `Σ |R*| = n + 2K` would cost `O(n)` per level, which `downOverhead λ` does not
absorb at the high levels.

**(a) Region data.** Read from the NF region record (`RRec.arcs`, `.chords`): `≤ 5` arcs and
`≤ 4` exits.

**(b) The chord gap `g`.**
* Take the exit chord at the maximum height; ties are fine.
* Math: `exit_chordGap` gives consecutive host keys, hence `ChordGap`. This needs `2 ≤ nk`,
  which comes from `three_le_nk`.

**(c) The host `R*` and the chain `C_R`.**
* **Items.** For every arc: its start point `.onEdge e h` (a vertex end is written with an
  incident edge), the run of Q vertices strictly inside, and its end point. That is `≤ 15`
  items, so `HostOk` and `HostWF` hold.
* The chain starts after `g` and has `m = |R*| - 1`.
* **`topIdx`.** It is **not** found by a scan. The top of each run comes from the grade table:
  * cover the run by `O(log w)` grade chains (`Cost.dyadic_cover`);
  * each grade chain's descriptor stores its `topIdx`;
  * take the highest top, one height comparison per piece, as in the E7-B adapter (O5).

  So `topIdx` of `C_R` is the highest of `≤ 5` run tops and `≤ 10` item points.
* **`sideBeta`.** One sign test at the top.
* Math obligations:
  * (H-R1) `Host.poly Q H` is the host polygon `hostPoly Q S R`, and `C_R` is `hostChain Q S R g`
    (host-key order; rotation by `g`);
  * (H-R2) `HostRegular`, via the `.onEdge` form. It is wpm §2.3 (a), still to be proved;
  * H1, `(hostPoly Q S R).Simple`: `DownHost.hostPts_simple` (done).

**(d) Leaves.**
* **Long leaves.** Take a Q-portion `v_a … v_{a+len}` (`len ≤ 2^μ`, not wrapping).
  * If `len > 64`: `Lemma41Spec` at grade `⌈log₂ len⌉ ≥ 7`.
  * Otherwise: `BruteSpec` with `γ = γ'_μ`.
  * Then transport the result to the `R*`-chain `C'` (a `Twin` sub-chain):
    * drop the wall-to-wall records. This is a new small filter, **(L-R1) `dropWalls`**, RAM,
      `O(K)`;
    * `BuildNFSpec` in `chainModel C'`, with the descriptor of `C'` pointing at the shared host
      `H`;
    * `GranularizeSpec(target 2γ'_μ, cap D_H)`.
  * The math is `BoxT.boxTransport_nf` (done), plus **(L-M1) `Twin`**: `C'` and the Lemma 4.1
    chain have the same vertices. This is host arithmetic.
  * Cost: `κ(lemma41Nat μ + 1) + O(K_leaf log K_leaf)`, where
    `K_leaf ≤ c(4)(2^μ+1)/γ'_g` (Lemma 2.3). That is `o(lemma41Bound μ)`.
* **Connectors.**
  * `BuildNFSpec` with `K = 0`, then `GranularizeSpec`.
  * Math **(L-M2)**: the empty family of a chain of `m` edges is `2m`-semigranular with
    degree 0. Its only region is the whole domain, whose arcs have weight `≤ 2m`.

**(e) Merges.** There are `≤ 15` `MergeSpec` calls along the chain order, starting from the
leaf holding the top (F2 dropped `ChainTopStrict`, so the order only matters for determinism).
For each call:
* **Descriptors.**
  * Three chain descriptors on the one host `H`.
  * `JunctionWF`: `ChainWF` for all three, and `HostRegular` from (H-R2).
  * `JunctionAt`.
* **Preconditions.**
  * `J.P.Simple`: this is H1.
  * `SharedGeneric`:
    * the junction vertex is a Q vertex whose host neighbours are Q vertices; this is the
      padding rule M2;
    * then **(M-M1)**: M2 plus distinct heights imply `SharedGeneric`.
  * `Ok = OkModel` for left, right and whole. This takes `HostOk`, `HostRegular`, `C.P = H.poly`
    and simplicity.
  * `FullDegLe D_H`: from `hhd`.
  * `γ₀ + 1 ≤ cap`: from §1.
* The oracles are `hsc`'s `sh`/`cu`, on `gradeCtx O` with `OkModel`; `gradeCtx` is `CapLocal`.
* Result: `IsCanonicalNF (chainModel C_R) Q N_R γ₁ D_H`.

**(f) Extraction.** One pass over the records of `N_R`. Keep the records whose chord meets `R`,
and translate their ends to interior walk positions.
* **(X-R1) the RAM test for `kept`.** A chain chord meets `R` iff both its ends are side-A
  (inner) positions of arc runs of `R*`. One direction is `kept_of_attach`. The converse is
  new math: chords on side B, on the box, on the slit, or along `g` do not meet `R`.
* **(X-R2) positions.** The interior position of a kept end is `kmap`/`brk` host-index
  arithmetic, `O(1)` per record (the extraction notes, X-6).
* The kept list is appended to `newL` for the level.
* The math of the whole level is `DownStep.downStep_level` (done): the new family is an
  interior chord family with degree `≤ D_H + 4` and weight `≤ 2^(⌈βμ⌉+12)`, and its new chords
  come from the `N_R`.

**(g) Splice and rebuild.**
* The kept chords of region `R` have their ends on the arcs of `R`, so their events belong in
  the gaps of those arcs.
* Per region, the new events are ordered by key along each arc. The extraction already walks
  them in inner-side walk order (`N_R.seq`), so no sort is needed.
* Splice: one pass over `E` that inserts, at each gap, the bucket of that arc.
  * **(S-M1)** Arc `j` of `buildNF I Q L E` is the `j`-th gap of `E` in `seq` order. This is a
    fact about WP-C's `buildNF` (`gapStarts`) and has to be proved from `NFBuild*`.
  * With it, the gap index of an arc is the inverse of `seq`. It costs `O(K)` per level, once.
* Rebuild with `BuildNFSortedSpec`.
* **(S-M2)** The spliced list is a `codeLe`-sorted permutation for the new `L ++ newL`. The new
  chords get codes `2K + …` in order.

### 4.3 Restoration rounds (E7-B; interior model)

`Inv(μ)` needs (I1), degree `≤ 4`. The family after 4.2 has degree `≤ D_H + 4`, so the driver
runs `t* = D_H + 1` rounds. `round_degLe` gives degree `≤ max 4 (d - t)` after `t` rounds.
Each round does:

```
for r < nRegions:  if 4 < |RRec.chords r| :
     FindOK(model = interior descriptor, N, r, γ = 2^(⌈βμ⌉+12), d = D_H+4, D = 4)
     with the interior oracles shI/cuI (hio) → flag, triple
     if flag: locate the arc of r containing each end (≤ 5 key comparisons, keyCmp kernel)
              → bucket
splice buckets into E ; BuildNFSorted
```

* **Correctness.** `round_classify`/`round_degLe` (WP-E, done, model-generic) take `RoundData`
  from FindOK's soundness, and `round_all` from its completeness.
  * Completeness needs `I.FullDegLe Q 4`, which is `FullDegSpec`'s interior half (`fullDegSpec`,
    proved).
* **Invariants.** Restoration only adds chords (`N ⊆ N'`). The weight never grows when chords
  are added, since semigranularity is monotone under refinement (the WP-E fact used by
  `RestoreSpec`'s post). So (I2) is kept.
* **Count.** Each round adds `≤` #high regions `≤ 2K_t/5`, so the chord count grows by a
  constant factor `c_R = (7/5)^{t*}` per level.
  * The (I3) contraction then needs `⌈βλ⌉ - ⌈βμ⌉ ≥ log₂(2c_R) + O(1)`, that is `λ ≥ λ*` with
    `λ*` a few hundred.
  * Below `λ*` only `O(1)` levels remain, since `λ ↦ ⌈λ/5⌉ + 11` drops below 16 after a bounded
    number of steps. Their blow-up is a constant.
  * wpm §3's factor 3 (`restore_exists`: `|T \ S| ≤ 2|S|`) is for the existential restoration,
    not for the round driver. Only the constants change.
* **Cost per round.** `O(K)` plus, over the high regions, `κ d F(γ)G(γ)(H(γ)+log γ+1)`, with
  `F G H` from `hio`. These are `2^{(β+2)μ/3 + o(μ)} ≤ lemma41Bound μ`, so the round fits the
  same per-region budget. With `t*` constant, restoration is `O(1)` times the step bound.

### 4.4 Base case (`λ < 16`, or `n < n₀`)

Every region has `≤ 5 · 2^16` walk edges (weight bound times arcs), a constant.

1. **Region-local brute force (new RAM, (B-R1)).**
   * For every Q vertex `v` on an arc of `R`, and each horizontal direction `σ` into `R`, find
     the nearest hit on the arc edges of `R`. That is `O(size²)` sign tests, so `O(1)` per
     region.
   * Emit the vertex chord `(h_v, lp, rp)` unless it is already in `S`. Detect the duplicates
     within the region's exits, where there are `≤ 4`.
   * **(B-M1)** The shot inside `R` equals `chordSet Q v σ`. A vertex chord never crosses an
     old chord: chords at other heights are parallel, and an equal-height chord shares `h`
     (distinct heights), so it is the same chord. With (B-M2) this gives `Full ⊆ S ∪ new`.
   * **(B-M2)** Every vertex chord of `Q` is found by some region, namely the region that its
     open part meets.
2. **Splice** the new events (as in 4.2(g)).
3. **`dropAug`** (`DropAugSpec`, done): the family becomes `(S ∪ new) ∩ Full = Full`.
4. **`buildNFSorted`** (done). Write the handle into `coreReg 3`, which is robust because
   `NFWithin` holds below the allocator.

If `n < n₀`, the transition's output is the input of the base. There is then one region of
bounded size, or a few.

## 5. Oracles

### 5.1 Merges

`hsc`'s `sh cu` on `gradeCtx O` with `Ok = OkModel`, `Bs = Bc = oracleBands`. `MergeSpec`
needs `∀ P M, Ok P M → OkModel P M` (`id`) and monotone `F G H` (easy).

### 5.2 Leaves

Lemma 4.1 uses the oracles internally (`h41`). Brute uses none.

### 5.3 Restoration

The interior adapters are taken in the form of wpm §9:

```
IOrc.InteriorOraclesSpec O :=
  ∃ shI cuI κI, ShooterOK shI ioBands F' (gradeCtx O) OkI ∧ CutterOK cuI ioBands G' H (gradeCtx O) OkI
  where OkI P M := OkModel P M ∨ M = interiorModel (Qof P),  ioBands := insert bUp oracleBands
```

## 6. Bands and registers

* **Driver state:** `bDownDrv` (`λ`, the handles of `N`/`L`/`E`, round and region counters,
  bucket tables).
* **Per-region scratch:** `bDown`. `dropAug` uses `bDown` only at the base, after the level
  loop.
* **Called procedures:**
  * `bTrans` for the transition;
  * the merge, oracle, L41 and brute bands;
  * `bUp` for the interior adapters. The up phase is over, so `bUp` is free.
* Everything is inside `phaseBands = Icc 1 24`.
* Allocator discipline:
  * every level allocates fresh blocks;
  * `Inv` is robust below the allocator;
  * `X.CapLocal` keeps `cap` valid across allocations.

## 7. Proof plan and files (`DownPhaseDrv*.lean`)

| # | Piece | Kind | Estimate |
|---|---|---|---|
| D1 | `Inv(λ)` and `downPhase_of` skeleton (level loop, cost via `DownRecurrence`) | RAM+cost | 2–3k |
| D2 | Transition RAM (T-R1, T-R2) | RAM+math | 2–3k |
| D3 | Region data, gap, host items, `topIdx` via the grade table, `sideBeta` (H-R1, H-R2) | RAM+math | 3–4k |
| D4 | Leaves: L41/Brute calls, `dropWalls` (L-R1), BuildNF + Granularize in `C'` (L-M1, L-M2) | RAM+math | 2–3k |
| D5 | Merge chain: junction descriptors, M2 padding, `SharedGeneric` (M-M1) | RAM+math | 2–3k |
| D6 | Extraction RAM (X-R1, X-R2) and level math (`downStep_level`, done) | RAM+math | 2–3k |
| D7 | Splice (S-M1, S-M2) and rebuild | RAM+math | 1.5–2.5k |
| D8 | Restoration rounds (FindOK loop, arc location, buckets) | RAM | 2–3k |
| D9 | Base: region brute force (B-R1, B-M1, B-M2), dropAug, buildNFSorted | RAM+math | 2–4k |
| D10 | (I3) count bookkeeping (Lemma 2.3 per region, restoration factor, contraction) | math | 1–2k |

Total: about 20–30k lines. Suggested order:
1. The math obligations first: S-M1, X-R1, H-R1/2, B-M1/2, M-M1, D10.
2. Then D1 with the level body as an abstract `Meets` hypothesis.
3. Then the RAM pieces.

## 8. Spec problems and flags

* **F-D1, blocking restoration.** `Restore.FindSpec` requires `Bs ⊆ oracleBands` and
  `Bc ⊆ oracleBands`. The interior adapters live in `ioBands = insert bUp oracleBands`
  (finding E7-B1, interior adapters), so `FindSpec` cannot be instantiated with them.
  * Proposed fix: quantify over the oracle bands, `Bs Bc ⊆ insert bUp oracleBands`, and add
    `bUp` to `FindOK`'s frame. `bUp ∉ restoreBands`, so FindOK's own state is unaffected.
  * `RestoreSpec` (chain models only) is unaffected.
* **F-D2.** The adapters assume `CutterOKP` (G12: proper piece ends). Either `ShootCutSpec`'s
  cutter is strengthened (G12), or `hio` is taken over `CutterOKP`. The WP-G cutter already
  proves the extra conjunct.
* **F-D3, docstring.** `DownPhaseSpec`'s docstring on M2 and m5 is outdated:
  * the missing edge is now a chord gap `g`, not a non-horizontal edge;
  * "at most 5 arcs and 4 chords" holds after E7-B restoration.

  No change to the statement is needed.
* **F-D4, clarification.** `Lemma41Spec` needs `a + len + 1 ≤ n` (no wrap). The driver cuts
  pieces at `v_{n-1}`/`v_0`, which costs one extra leaf per level. It is already counted in §1.
* **F-D5, not a spec issue.** `BuildNFSpec` returns an unspecified sorted `E`. The driver needs
  `E` for later splices. At the transition it recovers `E` in linear time from the NF (S-M1
  read backwards). Alternatively, the transition's filter output could be sorted by
  `BuildNFSortedSpec` after an explicit sort; that is `K₀ log K₀`, which is affordable.
* **F-D6.** No problem found in `MergeSpec`, `GranularizeSpec`, `Lemma41Spec` or `BruteSpec`
  for this use:
  * `MergeSpec` no longer has `ChainTopStrict`;
  * its cap `D = D_H` is served by `hostFullDegSpec`.

* **F-D7 (ruled: option (b), mirror symmetry).**
  * **Problem.**
    * A host item `.run a ℓ` lists the vertices `a, a+1, …`, so runs always increase in
      `Q`-index.
    * When `¬ LeftInside Q`, the interior walk runs in decreasing index. So the region host can
      only be written in reverse walk order, with `R` on side `B` of the chain.
    * The extraction results (X1–X4, `kept_iff_host`) are proved for the host polygon in walk
      order, with `R` on side `A`.
    * Reversing the chain is not harmless: least-index top ties (horizontal top chord edges) can
      move the slit.
  * **Ruling.** Reflect by `x ↦ -x`, which keeps the index order. The reflected polygon is
    counterclockwise, and a counterclockwise result is carried back through a model
    isomorphism. That isomorphism must preserve:
    * the domain, `Adm`, `Full`, regions and degrees;
    * arcs and arc weights under walk reversal.

    It must also show that `chainModel (reflect C)` is the reflected chain model with the walk
    reversed, with the least-index top preserved.
  * Files: `DownPhaseMirror*.lean`.

## 9. Status (math obligations)

All compile, no sorry:
* **S-M1, S-M2** (`DownPhaseDrvSplice`): the arcs of `buildNF` are the gaps of `E`, and merge
  splicing is valid.
* **X-R1** (`DownPhaseDrvKept`, `DownPhaseDrvOrient`):
  * `region_eq_intHost`;
  * `kept_iff_intAdm`, `kept_iff_attach` and `kept_iff_right`;
  * `hostPoly_orient`, which says `orient H = 1`;
  * `kept_iff_host`.
* **B-M1** (`DownPhaseDrvBase`): `full_in_region`.
* **D10, part 1** (`DownPhaseDrvCount`):
  * `attachKeys_ncard_le`: at most 2 keys per chord;
  * `exitKeys_ncard_le`;
  * `vtxIdx_disjoint`;
  * `sum_nk_le`: `Σ_R nk ≤ n + 4|F|`.
