# WP-G design note: the ray-shooter and the arc-cutter (`ShootCutSpec`)

Author: WP-G. Status: design and spec review, written before the implementation. Two spec
findings (G1 and G2, below) blocked the shooter until the specs were revised; the cutter could be
implemented as specified.

Sources: paper p. 501 (oracles (i) and (ii)), pp. 516–517 (they are built on the grade table).
`ShooterOK`, `PieceWalk` and `CutterOK` are in `SpecKernels.lean`. `GradeRaw`, `gradeCtx`,
`OkModel`, `cutGran` and `ShootCutSpec` are in `SpecPhases.lean`. `OracleIface.Valid` (WP-H) is
taken as a hypothesis. The halving table of finding J5 (`m (m (h + 3) + x) = x / 2`) is
assumed.

## 1. Setting

The model is `M = chainModel C`, where `C` is a chain of `C.P = H.poly Q` and the host `H` has
at most 64 items. The walk of `M` is:

* the box block: walk edges `0 … 4` (box, at `±R`, with `R = coordBound C.P + 1`) and `5` (down
  the slit);
* the double boundary: walk edges `6 … 2m+5`, the side tour of `C` from its top;
* the closing edge `2m+6`, up the slit.

Each double-boundary walk edge is a host edge between two consecutive host points. There are
three kinds:

* a **run edge**: between consecutive vertices of one `run` item, so a whole edge of `Q`;
* the edge between two items;
* an edge inside a `pt` item.

The up-phase data (`gradeCtx O`, `Λ = m h` grades processed, `cap = 2^(Λ-1)`) provides, for each
aligned block `[i·2^g, (i+1)·2^g)` of `Q`-edge indices with `g < Λ`, three things:

* a chain descriptor;
* a `gradeGran g`-canonical normal form;
* an oracle structure (`O.At`).

Only blocks inside `[0, n-1)` exist: the closing edge `n-1 → 0` of `Q` is in no grade chain.

## 2. The cutter

**Input:** subarc ends `s = ⟨e₁, h₁⟩` and `e = ⟨e₂, h₂⟩` (proper positions), with `arcWt ≤ γ ≤
cap`.

**Step 1: split the walk edge range into stretches.** Walk the cyclic range of walk edges from
`e₁` to `e₂` and cut it into maximal stretches of the following kinds:

* (a) the box block, meaning any stretch of edges `2m+6, 0, …, 5`;
* (b) one non-run host edge;
* (c) a monotone run stretch.

A monotone run stretch lies inside one `run` item and stays within one direction of the side
tour. It is cut at the two chain ends (the turnarounds) and at the top (walk vertices `6` and
`2m+6`). A run stretch is therefore a contiguous interval `[a, b)` of `Q`-edge indices, taken
modulo `n`, traversed up or down. The number of stretches is bounded by a constant: about four
per host item, plus the box block.

**Step 2: turn each stretch into pieces.**

* **(a) box stretches:** one kind-0 piece. Box and slit edges are not counted, so `arcWt = 0`.
  A partial box edge at either end is merged into the same piece. This removes the only
  undecidable comparison, which is whether `y_h = ±R` on edges `1`, `3` and `5` (see G2).
* **(b) non-run edges:** one kind-0 piece each (`arcWt ≤ 1`).
* **(c) run stretches:**
  * a partial first or last edge becomes a kind-0 piece;
  * the edge `n-1` becomes a kind-0 piece;
  * the rest of the interval `[a, b)` gets the canonical dyadic cover by aligned blocks. Grade-0
    blocks become kind-0 pieces. A block of grade `g ≥ 1` becomes a kind-1 piece with the
    grade-table entry `(g, a/2^g)`.

The dyadic cover is computed in `O(log w)` steps: an ascending phase, then a descending phase.
It keeps `q = x / 2^g` up to date: `q + 1` after a block, `q / 2` (halving table) when `g`
rises, and `2q` when `g` falls. Powers `2^g` come from the `SetupAt` table.

**Kind-1 piece guarantees.** Consider a block of size `2^g ≤ w`, where `w ≤ arcWt ≤ γ`:

* `g ≤ Λ - 1`, so the entry exists;
* `g ≤ ⌊log₂ γ⌋ ≤ ⌈log₂ γ⌉`, so its granularity satisfies `gradeGran g ≤ cutGran γ`
  (`gradeGran_mono`);
* its ends are walk vertices (`hgt = 0`);
* `arcSet = Cα.set` and `arcWt = Cα.m = 2^g`;
* `PieceWalk` holds. The side tour of `Cα` visits `T, T±1, …, m, …, 0, …, T`. An up traversal
  `0 → m` is one stretch of `Cα`'s walk, or two stretches split at `T` (`2m+6` / `6`). A down
  traversal is one stretch, or two, depending on `sideBeta`. `M`'s walk agrees vertex by vertex,
  because run points are `Q` vertices.

**Count and cost.** The number of pieces is at most `c₀ · (⌈log₂ γ⌉ + 1)`: a constant number of
stretches, each with at most `2⌈log₂ γ⌉ + 4` pieces. The cost is the same order: host lookups
are `O(64)` (`NFLoc.look_exec`, `cntLoop`), and grade-table reads are `O(1)`. This gives
`G(γ) = κ (⌈log₂ γ⌉ + 1)`.

**Degenerate end (`s` and `e` on the same box edge).** Take `s = ⟨1,0⟩` and `e = ⟨1,h+1⟩`. The
keys are equal if and only if `y_h = R`, which cannot be decided. The cutter reads `γ`:

* if `γ < 2m`, the whole-walk reading is impossible, so it emits one piece;
* otherwise it emits the wrap-around list, which is valid under both readings (see §5).

## 3. The shooter

The shooter runs the cutter's decomposition inline. It keeps the pieces in registers or scratch
memory, and records the oracle handle (entry `+2`) for each kind-1 piece. For each piece it finds
the first hit:

* **Kind-1 pieces:** `O.query`. The query origin is:
  * `QOrigin.sym p` when the origin is a symbolic point of `Q`: a sym origin, a chain vertex
    (host point), or a position at height `y_h` on a chain edge;
  * `QOrigin.box h` for a position on a box side opposite to `σ`. This is valid because
    `Cα.set ⊆ C.set ⊆ open box(R_M) ∩ box(R_α)`.

  Origins above `top(C)` (slit points) and box points on the `σ` side have no chain hit. The
  hit edge `e'` is mapped to the walk edge of the piece:
  * if `e'` is in the block, by its offset in the traversal direction;
  * if `e'` is adjacent to the block, to the block's end vertex (compare heights when
    `2^g = n - 1`).

  The output is `⟨p, h+1⟩`, where `h` is the height index of the origin.
* **Kind-0 pieces:** direct sign tests on the (partial) segment. Box sides give
  `⟨1 or 3, h+1⟩`, the slit gives `⟨5, h+1⟩`, and horizontal edges give their near endpoint.

The nearest hit is chosen by x-order of symbolic points; box hits are extreme.

**Cost.** Each query costs `κ_O ⌈(gradeGran g)^{1/3} (2^g+1)^{2/3} + 1⌉`, which is at most
`κ_O (rpowCeil (cutGran γ (γ+1)²) (1/3) + 1)`. Summed over `c₀ (⌈log₂ γ⌉ + 1)` pieces, this fits
`F(γ) = κ (⌈log₂ γ⌉+1) rpowCeil(…) + κ`, using `rpowCeil(…) ≥ 1`.

## 4. Reused material

* `NFLocateHost` (`HostEnv`, `cntLoop`, `look_exec`): host points by index.
* `NFLocateChain`, `WalkEmbedChain` (`Agree` lemmas), `TopIdx`: the side tour and `sideIdx`.
* `WalkKey` (`keyDec_iff`, `sig_exec`): key comparison on one walk edge.
* `Cost/Grades` (`dyadic_cover`, for the counting argument).
* `gradeGran_mono`, `GradeCtx` (`gradeCtx_capLocal`, holds/robustness).
* The WP-K patterns: `andS`/`orS`/`testS`, `whileLtN_lb`.

## 5. Spec findings

### G1: `OkModel` lacks `HostRegular`, so the shooter cannot answer origins on non-regular host edges

`OkModel` allows any simple host with at most 64 items. Take a host with an edge between two
`pt` items that is not part of a `Q` edge, for example the diagonal `[Q.vtx 0, Q.vtx 2]`. The
origin `.walk ⟨p, h+1⟩` on that edge (proper, `o.Lt`) is the point of the diagonal at height `y_h`.
It is neither a symbolic point nor a box point, so no Lemma 3.6 query can be issued from it.

Now let the subarc contain a run stretch of `w ≤ γ` edges of `Q`. The first hit from the origin
among those `w` edges then needs `Ω(w)` reads. An adversary can move any unread vertex of the run
so that it becomes the first hit. `F(γ) = O(log γ · γ^{2/3 + β/3})`, which is `o(γ)`.

This is the same obstruction as finding S1, which was fixed for the merges (`JunctionWF`) but
not for `OkModel`.

**Fix:** `OkModel P M := ∃ H C, HostOk H ∧ HostRegular (Qof P).n H ∧ C.P = H.poly (Qof P) ∧
C.P.Simple ∧ M = chainModel C`. The consumers get this from `JunctionWF`: left, right and whole
share the host. The down-phase `R*` are regular by design.

### G2: origins and subarc ends at, or beyond, the box sides need a comparison with `R`

`R = coordBound (H.poly Q) + 1` sums the absolute coordinates of **all** host points. In the
down phase, `H` is a small region `R*`, and other `Q` vertices can lie outside its box.

Two inputs meet all the current preconditions:

* **Sym origin outside the box.** A sym origin `vtx k`, with `k` not a host point and `y_k` near
  `R`, shoots at the subarc "box edge 3" (the right side). The ray hits `(R, y_k)` if and only if
  `|y_k| ≤ R`. The same happens horizontally: an origin with `x_k < -R` hits edge 1 going right.
* **Degenerate subarc end.** Take the subarc end `⟨1, h+1⟩` with `y_h = R`. That is the corner
  `(-R, R)`, so the subarc `[⟨1,0⟩, ⟨1,h+1⟩]` is the whole walk minus a point. With
  `y_h < R`, it is a short piece of edge 1. The answers differ: `NoHit` versus a hit.

The answer depends on a sum over all host vertices, which cannot be read in `F(γ)` steps. An
adversary can move an unread run vertex far from the subarc and so shift `R` across `y_k`. That
comparison is also not a sign fact, and `GoodShear` does not stabilize it.

A related problem: a walk origin with height code `h+1` need not be proper. On the slit line
below the top it is a non-symbolic interior point, which is again the G1 obstruction.

The consumers never produce these inputs:

* sweep queries (`QueryOK`) are proper and lie below the top;
* chord ends and host points lie strictly inside the box;
* the restore cost probe uses the walk vertex `⟨2, 0⟩`.

**Fix (shooter; the cutter does not need it, see §2).** Add a generic condition on the model:

```lean
/-- `z` lies strictly between the lowest and highest walk heights and weakly between the
leftmost and rightmost walk abscissae (for a chain model: in the closed box, off its top and
bottom sides). -/
def Model.InnerPt (M : Model) (z : Point) : Prop :=
  (∃ p q, p < M.W.n ∧ q < M.W.n ∧ (M.W.vtx p).2 < z.2 ∧ z.2 < (M.W.vtx q).2) ∧
  (∃ p q, p < M.W.n ∧ q < M.W.n ∧ (M.W.vtx p).1 ≤ z.1 ∧ z.1 ≤ (M.W.vtx q).1)
```

In `ShooterOK`'s precondition, require the following:

* **The origin:** `(∃ p, o = .walk ⟨p, 0⟩) ∨ (M.InnerPt (o.eval M (Qof P)) ∧ ∀ x, o = .walk x
  → ProperPos M (Qof P) P.n x)`.
* **Each subarc end `x`:** `x.hgt = 0 ∨ M.InnerPt (M.pos (Qof P) x)`.

The `oracle_pos` probe in `RestoreDrvPos` (origin `⟨2,0⟩`, subarc `[⟨0,0⟩, ⟨1,0⟩]`) still
satisfies this.

## 6. Plan of files (after the spec decisions)

1. `ShootCutWalk.lean`: walk ↔ host-point correspondence for regular hosts, symbolic points of
   walk positions, and stretches.
2. `ShootCutPieces.lean`: a pure piece list with its `CutterOK` postconditions (`PieceWalk`
   included).
3. `ShootCutHit.lean`: first hit of the subarc from first hits of the pieces.
4. `ShootCutRam*.lean`: the RAM programs, then `ShootCutMain.lean` with `shootCut : ∀ O, O.Valid →
   ShootCutSpec O`.

### G3: the Lemma 3.6 query may write band `bOPrep`, which the shooter's frame does not allow

`OracleIface.Valid` states `O.bands ⊆ oracleBands ∪ {bOPrep}` and `Meets O.query O.bands …`. A
valid oracle may therefore let its **query** write band `bOPrep = 11`. But `ShootCutSpec`
requires the shooter to meet the frame `oracleBands`, which does not contain `11`. The shooter
could only respect that frame by saving and restoring all 10,000 natural and 10,000 real
registers of band 11 around every query: constant cost, but absurd.

**Fix:** give the query its own band set, for example `Meets O.query (O.bands.erase bOPrep)`,
or a separate field `O.qbands ⊆ oracleBands`.

### G4: `gradeCtx` gives `Robust (∃ N, NFAt …)`, but `CutterOK` needs `∃ N, NFWithin …`

`gradeCtx O = MemCtx.ofRaw (GradeRaw O) …` holds as `Robust A m (fun m' => GradeRaw O P m' h)`.
For each memory `m'` that agrees below `A`, this yields *some* normal form `N'` with
`NFAt m' B N'`, where `N'` may depend on `m'`.

A kind-1 piece of `CutterOK` needs a single `N` with `NFWithin m B A' N`, that is
`Robust A' m (NFAt · B N)`. The same holds for `ChainWF P A' m desc`: the descriptor words and
the host layout must lie below the allocator. Neither follows from the context without a
garbage-injection argument over every word that `NFAt` reads, which is infeasible.

**Fix:** let the grade record take the bound. In `GradeRaw O P m h A`:

* replace `NFAt m nf N` with `NFWithin m nf A N`;
* add `ChainWF P A m desc`;
* keep everything else.

Then define `gradeCtx.holds P m h A := Robust A m (fun m' => GradeRaw O P m' h A)`:

* `local_` follows from `Robust.transport`;
* `mono` follows from `Robust.mono`, `NFWithin` monotonicity in the bound, and `ChainWF.mono`.

The producers of the grade table (WP-J) already obtain `Robust … NFAt` for one `N` from
`BruteSpec` and `Lemma41Spec`.

### G5: the shooter cannot keep state across a Lemma 3.6 query whose frame is `oracleBands`

After G3, `OracleIface.Valid` reads `Meets O.query oracleBands …`. The shooter's own frame is
also `oracleBands`, so it may write only registers of `oracleBands` and memory at or above its
entry allocator. A query may clobber every one of those registers, since `bShoot` and `bCut` are
both in `oracleBands`. What survives a query is only:

* memory below the allocator at the query's entry;
* the registers the shooter may not write;
* `ALLOC`, which has grown by an unknown amount.

The shooter makes several queries and must remember its loop state and its best hit between
them. A save area in memory would work only if its address could be found again after the
query, and no surviving word can hold that address. Scanning memory for a marker fails too: the
query may write arbitrary words above its entry allocator, so it could forge the marker.

**Fix:** narrow the query's frame to what a leaf query needs,
`Meets O.query (kernelBands ∪ {bOQuery}) …`. WP-H's `query_meets` already holds for any band set
containing `bSign`, `bLocate` and `bOQuery`.
