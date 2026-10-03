# WP-M design note: the down phase (Lemma 4.2) and the transition to the interior model

Status: design record (phase 1, written before any Lean file of the down phase); implemented
since, the Lean files are the reference where they differ.  §7 and §9 record the findings made
during implementation.
Target: `downPhase_of : … → DownPhaseSpec (gradeCtx O)`, conditional on the package specs, so
that with `upPhase_of` (WP-J) it gives `CorePhasesSpec`.

## 0. Verdict in one page

* **`DownPhaseSpec` itself is true and implementable as stated** (§5). Nothing to change in its
  Prop. One piece of docstring advice is wrong: m5 says "choose a non-horizontal missing edge".
  The better choice is a horizontal missing edge, namely an exit chord of `R`: then the extraction
  loses no weight at all (§2.3 (b)).
* **The down phase cannot be composed from the package specs as they stand.** It needs two
  decisions:
  * **F-G6 (blocking).** No choice of junctions or merge order makes every merge input
    `ChainTopStrict`. A region with a *ceiling* exit chord below the top of `R*` is a
    counterexample (§4.1). The sweep, `FuseSpec` and `MergeSpec` must accept non-strict tops.
    Exempting sides whose normal form is empty is **not** enough: a region whose `R*` reaches its
    maximum height at two separate places defeats every merge tree.
  * **E7 (blocking).** No restoration is needed for the transition. But **every down step needs a
    conformality restoration in the interior model of `Q`**, as the paper does on p. 520. Without
    it, region degree and host size grow from level to level (§4.2). The recommended fix is small
    on the spec side: `FindSpec` (WP-E, one splitting step) must also accept the interior model.
    WP-M then writes the per-level driver. The interior oracles come from an adapter over the
    existing `ShootCutSpec`, which needs no change.
* **Four further obligations are not covered by any existing spec.** WP-M must prove them; all are
  true in my analysis.
  * **B3′ box transport.** Lemma 4.1 and Brute return normal forms of chains of `Q`, but the
    merges need them as chains of the host `R*`, whose box is different.
  * **Simplicity of `R*`.** `OkModel` and `J.P.Simple` require the host polygon to be simple.
  * **A linear normal-form builder.** `BuildNFSpec` sorts, which costs `n log n` on the final map
    and at the low levels. WP-C's phase B (`phaseB_exec`) already handles any presorted event
    order, so WP-M maintains the sorted order by splicing.
  * **Removing augmented chords at the end.** `OutputSpec` needs `N.F = Full` exactly.
* **`HostFullDegSpec` is true as stated**, with `D ≈ 130` (`≤ 2·(64+1)`). It needs the trapezoid
  theory generalized to horizontal edges and ties (§4.5).
* **M2 (junction placement) works with no spec change**, using the "empty map" leaves of §2.3
  (c).
* **Transition weight (`2γ + 1`) needs no extra cuts.** The down step splits arcs into at most 2
  pieces at the first level. The recurrence of `Cost/DownPhase` applies unchanged, with index
  `⌈βλ⌉ + 11`.
* **Size estimate for WP-M after the decisions: 25–40k lines** (§6). This is comparable to the
  sweep.

## 1. The paper's down phase (pp. 518–520), briefly

The input is a `2^⌈βλ⌉`-granular conformal submap `S` of `V(C)`. For each region `R`:

1. The arcs of `R` split into a constant number of single edges and vertex-to-vertex pieces of
   `≤ 2^⌈βλ⌉` edges. Lemma 4.1 gives canonical submaps of the pieces. The 3-edge curves
   `a' a b b'` around each exit chord `ab` get direct maps; the chord `ab` is tilted symbolically.
2. A constant number of merges (Lemma 3.5) gives a `2^⌈β²λ⌉`-granular conformal submap of
   `V(R*)`. Here `R*` is `∂R` minus a vertex, so that it is a non-closed curve.
3. The chords `ab` are reinterpreted as chords, and conformality is restored where a region now
   has more than four exits (§3.2).
4. **Extraction.** Keep the chords of `V(R*)` with both ends on the arcs of `R`. This gives
   `S* ⊇ S`, semigranular and conformal. Granularity is re-enforced by a linear check.
5. Recurse with `λ' = ⌈βλ⌉`. When `λ` is constant, the missing chords are added directly in
   constant time per region.

## 2. The formal pipeline

Notation:
* `Q = Qof P`, `n = Q.n`, `p = topGrade n`, `I = interiorModel Q`.
* `γ'_g = gradeGran g`, `μ(λ) = ⌈βλ⌉ + 11`.
* `D_H` is the constant of `HostFullDegSpec`.
* The oracles are `sh, cu` from `ShootCutSpec O` (`Ok = OkModel`), on the context
  `X = gradeCtx O`, handle `coreReg 1`, capacity `≥ n − 1`.

### 2.1 Level invariant `Inv(λ)`

The memory holds the following, below the allocator:
* an `IsNF I Q N` for an interior submap `S = N.F`;
* its event list `E`: the `2K` attachment events in `codeLe` order (the order phase B of
  `BuildNF` consumes; see `NFBuildSpec`);
* the list of the augmented chords of `S` (those that are not in `Full`).

`S` satisfies:
* **(I1)** `I.DegLe S 4`;
* **(I2)** `I.Semigranular S w`, with `w ≤ 2^(⌈βλ⌉+12)`;
* **(I3)** `K ≤ c₁ (2^p / 2^⌈βλ⌉ + 1)` chords;
* **(I4)** every chord is admissible at a vertex height (`ChordFamily`, part of `IsNF`).

`S` need **not** be granular. Only the chord count (I3) is used, and it comes from the
granularity of the per-region maps (Lemma 2.3 in each host chain model). So the paper's global
re-granularization (and `GranularizeSpec`'s `K log K`) is avoided.

### 2.2 The transition `T` (band `bTrans`)

The input is the `γ'_p`-canonical normal form `N₀` of the top chain `C` (`s = 0`,
`m = n − 1`) in `chainModel C`. The missing edge is `e_{n−1} = [v_{n−1}, v₀]`.

1. **Orientation.** Compute `LeftInside Q` in `O(n)`: at the lowest vertex, one orientation
   test. Write the interior descriptor (finding C3).
2. **Filter.** For each chord of `N₀`, keep the part inside `Q`:
   * if both ends are on the inner side of the double boundary (the side facing `int Q`,
     determined by `sideBeta` and `LeftInside`) and the chord does not cross `e_{n−1}`, keep it
     unchanged;
   * if it crosses `e_{n−1}` (one orientation test per chord), keep the piece inside `Q`. The
     new end is `.onEdge (n−1) h`.
   * Otherwise drop it: it is outside `Q`, or has an end on the box or slit without meeting
     `int Q`.
   Each chord crosses the non-horizontal segment `e_{n−1}` at most once, so it leaves at most
   one piece.
3. **Sort.** Put the events in walk order. The inner-side order of the chain walk is the
   interior walk order, or its reverse. The pieces ending on `e_{n−1}` nest, so their order on
   `e_{n−1}` follows from the order of their other ends. At this level `K log K ≤ n^{4/5} log n`,
   so plain `BuildNFSpec` is also affordable.

**Facts to prove (math `Trans*`):**
* (T1) the kept pieces form an admissible family of `I`;
* (T2) **degree is preserved**. A region `V` of the result is a component of `U ∩ int Q` for a
  region `U` of `N₀`. Its exits are pieces of distinct exits of `U`: a chord has one piece, and
  the thin strip beside that piece lies in one component. So `deg V ≤ deg U ≤ 4`. **No
  restoration is needed (E7: the transition is fine).**
* (T3) weight `≤ 2γ'_p + 1`. An interior arc is a sub-arc of an inner-side chain arc, except the
  arc through `e_{n−1}`, which is a chain arc ending at `v_{n−1}`, plus `e_{n−1}`, plus a chain
  arc starting at `v₀`.
* (T4) `K ≤ K₀`.

So `Inv(p)` holds with `w = 2γ'_p + 1 ≤ 2^(⌈βp⌉+12)`.

### 2.3 One down step at level `λ ≥ Λ = 16` (bands `bDown`, `bDownDrv`)

For every region `R` of `N` (region records give its arcs and exit chords):

**(a) The host `R*`.** Walk around `R` in increasing `Q`-index order. `R` lies on the left if
`LeftInside Q`, otherwise on the right. Each arc becomes up to three host items: its start point,
the run of `Q` vertices, and its end point. Each exit chord becomes a horizontal edge between
consecutive points.
* Chord ends are written as `.onEdge e h`, including a vertex end `h`, which is written as
  `.onEdge e' h` with `e'` an edge incident to `h`. This makes every host edge satisfy
  `HostEdgeOK`, so `HostRegular` holds. A vertex chord `.vtx h → .onEdge e h` violates
  `HostEdgeOK`; the `.onEdge` form avoids this.
* By (I1) there are at most 4 chords and at most 5 arcs (`ArcsPerRegionSpec`), so at most 15
  items: `HostOk` and `HostWF` hold.
* **Obligation H1: `(H.poly Q).Simple`.** Proof idea: a pinch of `∂R` could only occur at a
  vertex `h` carrying both of its chords, with two sectors of `h` in one region. Then a closed
  path in `int Q ∪ {h}` would enclose either the exterior wedge at `h` or the far end of a chord
  of `h`, and in both cases a point of the exterior. This contradicts the exterior being
  unbounded and connected. This is Jordan-type work (§6).

**(b) The chain `C_R` and the missing edge `g`.** `C_R = R*` minus one host edge `g`.
**Recommendation: `g` is a horizontal chord edge of `R*`.** Take the chord at the maximum height
of `R*` if there is one (this helps F-G6), otherwise any exit chord.
* No chain-model chord of `C_R` can cross `g` except along its line: chords at other heights
  are parallel to it.
* In the interior model, `g`'s ends are cuts (they are ends of an old chord).
* So every interior arc of a new region is a sub-arc of an inner-side arc of the chain map,
  **with no `+1` and no `2γ + 1`**. The m5 advice (a non-horizontal missing edge) would create
  exactly the `2γ + 1` defect of the transition at every level.
* `R` always has an exit chord, except when `S = ∅`. That case is `n ≤ 2γ'_p + 2`, a constant,
  and is handled by the base case.

**(c) Leaves.** Along `C_R`, the leaves alternate between two kinds.
* **Long leaves.** The `Q`-portions `v_x … v_y` inside the arcs, cut at `e_{n−1}` (Lemma 4.1
  needs `a + len + 1 ≤ n`) and into at most 2 pieces of at most `2^μ` edges each. The first level
  has `w ≤ 2^(⌈βλ⌉+12)` and needs 2 pieces; later levels need 1. Each piece gets `Lemma41Spec`
  at grade `⌈log₂ len⌉` if `len > 64`, else `BruteSpec` (with `γ = γ'_μ`). Each leaf is
  `γ'_{≤μ}`-canonical with cap 4, hence also with cap `D_H` (`DegLe` and `IsDecomp` depth are
  monotone).
* **Connectors.** Small host chains, of at most 6 edges plus any arc shorter than a few edges.
  A connector runs from the last `Q` vertex of one long leaf, through one full `Q` edge, the rest
  of the arc, the chord edge(s) and the next arc's start, to one full `Q` edge before the next
  long leaf. **A connector gets the empty normal form.**
  * For a chain of `m` edges, the empty submap has one region, one arc of weight `2m`, and
    degree 0.
  * `ContractionCond` is vacuous, and `IsDecomp` of the empty NF is trivial.
  * So it is `γ`-canonical for every `γ ≥ 2m`. It is built by `BuildNFSpec` with `K = 0` plus
    `DecompSpec`.
  * This replaces the paper's "direct" maps of `a' a b b'`. No brute force for host chains is
    needed, and **no tilt**: chord edges are genuine horizontal host edges.

**(d) Box transport (obligation B3′).** Lemma 4.1 and Brute outputs are canonical normal forms
for `chainModel C` with `C.P = Q`. The merge needs them for the chain `C'` of `R*` with the same
vertex sequence. `C.radius = coordBound C.P + 1` depends on the host, so the boxes differ.
* `BoxTransportSpec` is known false (finding B3), because of wall-to-wall chords outside the
  chain's height range.
* Restated for **granular** maps, it is true. A chord of a granular map lies at a height in
  `[min_C y, top_C y]`: heights above the top are excluded by `augChords`, and a chord entirely
  below the chain bounds a degree-1 box-only region, which contradicts `ContractionCond`. At
  those heights both models have the same combinatorics: the same walk edge indices, keys
  ordered alike on box edges, the same `sideBeta` and `topIdx`.
* Proof route: combinatorial, via `CutStructureSpec`, `UpSideSpec` and `AttachFaceSpec` (both
  models are `GoodModel`s). The `NF` record is literally the same, so no RAM work is needed.

**(e) Merge tree.**
* Descriptors: one fresh host `R*` for all descriptors (`JunctionAt` needs one host), with
  `JunctionWF` (`HostRegular` from (a)).
* Junction vertices: `Q` vertices whose two host neighbours are `Q` vertices. This is rule M2,
  guaranteed by the "one full edge" padding of connectors; `SharedGeneric` then follows from
  distinct heights.
* The accumulation is sequential, starting from the leaf that contains the highest point of `R*`
  (this helps F-G6, §4.1). There are at most 16 leaves, hence at most 15 merges.
* Merge `j` has target `γ'_μ + j`, with `fuseLoss = 1` per merge. The final `γ₁ = γ'_μ + 15`
  satisfies `2^⌈βμ⌉ ≤ γ₁ ≤ 1201·2^⌈βμ⌉ + 15 ≤ 2^(⌈βμ⌉+11)`.
* `MergeSpec` preconditions:
  * the degree cap `D = D_H` (`HostFullDegSpec` for every chain of `R*`);
  * `γ₀ + 1 ≤ cap` (`cap ≥ n − 1`);
  * `Ok = OkModel` (`HostOk`, `HostRegular`, H1);
  * `ChainTopStrict` of both inputs: **not achievable in general, F-G6**.

**(f) Extraction (math `Extract*`, the core topology of the down step).** The final merge gives a
`γ₁`-canonical `N_R` of `chainModel C_R` with degree `≤ D_H`. Keep exactly its chords with both
ends on inner-side positions of the arcs of `R`. Drop chords on the outer side, the box, the slit,
along chord edges, and along `g`. Then prove:
* (X1) the kept chords are interior chords of `Q` (`IsHChordIn`);
* (X2) the regions of `S ∪ kept` inside `R` are the chain-model regions inside `R`, with their
  interior arcs equal to the chain arcs cut at chord edges, so the weight is `≤ γ₁`;
* (X3) the interior degree is at most the chain degree plus the exits of `R` touched, so at most
  `D_H + 4`;
* (X4) the number of kept chords is `≤ c(D_H)(2|C_R| + 1)/(γ₁ + 1)` (Lemma 2.3 in
  `chainModel C_R`).
The kept chords come in inner-side walk order from `N_R.seq`. Map them to interior walk positions
by host index arithmetic.

**(g) Splice and rebuild.** Insert the new events into `E`, inside the gap of the arc they lie
on, in order. The total cost is linear. Then rebuild `N'` with **`BuildNFSorted`**, a WP-M
wrapper around WP-C's `phaseB_exec`. `BuildNF.isNF_goodModel` already covers any `codeLe`-sorted
order, so only the RAM wrapper and the linear cost bound are new.

**(h) Interior restoration (E7, §4.2).**
* Rounds: in each round, every region of `N'` with `I.deg > 4` gets one splitting chord from
  `FindOK` in the model `I`.
* After each round, splice and `BuildNFSorted` again.
* The number of rounds depends only on `(D_H + 4, 4)`; the math is WP-E's `RestoreDrv*`
  (`round_classify`, `round_degLe`, `restore_exists`), all model-generic.
* Restoration only adds chords of `Full` (`restore_exists`: `T ⊆ M.Full ∪ S`), so (I2) is kept.
  (I1) holds again at the end.

The result is `Inv(μ(λ))`, the recursion index of `Cost.DownRecurrence`.

### 2.4 Base case (`λ < 16`) and the final map

Arcs have weight `≤ 2^(⌈16/5⌉+12)`, so every region has at most `4·2^16` edges.

1. For each region, list the `Q` vertices on its arcs and their arc-end points. For each
   direction into `R`, shoot by brute force against all arc edges of `R`. This is enough: a
   vertex chord of `Q` never crosses a chord of `S`, since distinct heights mean equal-height
   chords share `h`. The cost is a constant per region.
2. Add these chords, which are all of `Full` not already in `S`. Now `S ∪ new ⊇ Full`.
3. **Drop the augmented chords** (the list kept in `Inv`) from the event list. Their events are
   removed from `E`; the order is kept.
4. `BuildNFSorted` gives `N` with `IsNF I Q N` and `N.F = Full`. Put its handle in `coreReg 3`,
   robust below the allocator.

### 2.5 What `OutputSpec` needs

Exactly `DownPhaseSpec`'s post: `Robust (ALLOC) NFAt (coreReg 3) N`, `IsNF I Q N`, and
`N.F I Q = I.Full`. `outputSpec` is proved, so there is no further obligation. **Why the removal
in 2.4 (3) is needed:** the merges create augmented chords (fused middle pieces, cap chords,
truncations). The paper's final map is the augmented `V(P)`, but `OutputSpec` asks for the
vertex-chord map exactly.

## 3. Cost accounting (to `O(n)`)

Let `l = p`, so `n − 1 ≤ 2^p ≤ 2(n − 1)`. Write `T(λ)` for the cost from `Inv(λ)` on.

* **Per region at level `λ ≥ 16`**, with `μ = ⌈βλ⌉ + 11`:
  * at most 8 Lemma 4.1 or Brute calls. Lemma 4.1 at grade `≤ μ` costs `κ_41(lemma41Nat μ + 1)`,
    which is at most a constant times `lemma41Bound μ` for `μ ≥ 2`. Brute costs `≤ κ·65³`.
  * At most 15 merges on at most `8·2^μ + 16` host edges. With inputs `K ≤ c(D_H)(m+1)/γ'_μ`,
    each costs `κ D_H (K₁+K₂+1) F G (H + ⌈log₂(m+1)⌉ + 1)` at `γ₀ + 1 ≤ γ'_μ + 16`. By
    `clog_gradeGran_le`, `gradeGran_le_real` and `oracle_chain_cost_le` (all proved), this is
    `≤ c·lemma41Bound μ`. It is the same computation as one merge level of Lemma 4.1.
  * Restoration: `O(1)` `FindOK` calls, `κ d F G (H + log γ + 1)`, dominated by the merges.
  * Host, extraction and splice: `O(K_R + |R*|)`.
  So the per-region cost is at most `k·lemma41Bound(⌈βλ⌉ + 11)`.
* **Regions at level `λ`**: `≤ K(2^l/2^⌈βλ⌉ + 1)` by (I3). This is exactly the hypothesis of
  `Cost.downStep_cost_le`, which gives a step cost `≤ 4096 K k · 2^l · downOverhead λ`.
* **Global linear work per level**: `BuildNFSorted` and the splice cost `O(K_λ)`, with
  `K_λ ≤ c 2^l / 2^⌈βλ⌉`. We have `2^{−⌈βλ⌉} ≤ 2^{−λ/375} ≤ downOverhead λ` for `λ ≥ 16`, so this
  term is absorbed into the same bound.
* **(I3) at the next level.** The new count is at most (X4) summed over regions, plus the old
  count, times 3 for restoration (`(T \ S).ncard ≤ 2 S.ncard`). That is
  `K' ≤ 3(c'(n + K)/γ₁ + K)`.
  * The first term is `≤ c''(2^p/2^⌈βμ⌉ + 1)` by `γ₁ ≥ 2^⌈βμ⌉`.
  * The old chords give `3K ≤ 3c₁(2^p/2^⌈βλ⌉ + 1)`. This is `≤ (c₁/2)(2^p/2^⌈βμ⌉ + 1)` once
    `⌈βλ⌉ − ⌈βμ⌉ ≥ 3`, which holds for `λ ≥ λ* ≈ 40`.
  * Below `λ*` only a bounded number of levels remain (`λ → ⌈βλ⌉ + 11` reaches `< 16` in at
    most 2 steps), so the constant grows by a bounded factor there.
  So one fixed `c₁` works for all levels.
* **Recurrence.** `T λ ≤ a 2^l downOverhead λ + T(⌈βλ⌉ + 11)` for `λ ≥ 16`, and `T λ ≤ b 2^l`
  for `λ < 16` (base case: `≤ 4·2^16` edges per region, brute force `O(size²)`, and at most
  `2^l` regions). This is `Cost.DownRecurrence T a b p 16`, so
  `DownRecurrence.le_linear` gives `T ≤ (b + 4500³·3000·a)·2^p ≤ C(n + 1)`.
* **The first level** has `w ≤ 2γ'_p + 1`, handled by 2 pieces per arc: a constant factor in
  `k`, with the same index.
* **The transition** is `O(n)`: orientation, one pass over the `K₀ ≤ c n^{4/5}` chords, and the
  sort. **Total down phase:** `≤ κ(n + 1)` with an explicit `κ`. `κ ≥ 128` also provides
  `hostWords n ≤ W` from the budget, which `DownPhaseSpec`'s precondition does not state
  directly.

No change to `Cost/DownPhase.lean` is needed. `downStep_cost_le` and `DownRecurrence` are used
as they stand. Only a bridge from the per-region RAM costs to `k · lemma41Bound μ` is new
(pure arithmetic, similar to WP-J's `C₀`).

## 4. Decisions needed

### 4.1 F-G6 (`ChainTopStrict` in `SweepSpec` / `FuseSpec` / `MergeSpec`) — blocking

**Claim: no choice of junctions and merge tree makes every merge input strict.**

*Counterexample (shape).* Take a region `R` of an interior submap with an exit chord
`c = [a, b]` at height 5 that is a **ceiling** (`R` lies below `c`, and both arcs leave `a` and
`b` downwards for more than `γ₀/2` edges), while `∂R` rises to height 10 elsewhere.

In any merge tree, the leaf containing the host edge `[a, b]` must carry a canonical normal form
that can be computed. The only candidates are:
* `Q`-portions, from Lemma 4.1 or Brute: these contain no chord edge;
* host chains built directly (the empty map): these have `≤ γ₀/2` edges.

So this leaf stays inside the descending stretches. Its maximum height is attained on all of
`[a, b]`, so it is not `ChainTopStrict`, and every leaf is an input of its parent merge.
Choosing `g = c` removes only one such chord; a region with two ceiling chords (common for
degree 3–4 regions) still fails.

*Partial relaxation F1: "`ChainTopStrict` or empty normal form on that side".* This handles all
ceiling chords below the top: connectors are exempt, and the accumulation starts at the unique
highest point of `R*`, so every non-empty accumulated chain is strict. It **fails** when `R*`
reaches its maximum at two separate places, for example:
* two collinear ceiling chords at the same height (one of them augmented);
* a ceiling augmented chord at `y_h` together with the vertex `h` as an isolated local maximum of
  `∂R`.
* If `g` is the chord of one place, `C_R` has at least three separated topmost places: the two
  ends of `g` and the other place. The root merge must then give one non-empty child two of
  them.
* If `g` is elsewhere, the root must separate the two places. The child containing a chord
  place is then non-strict and non-empty, because the places are far apart.

Augmented chords
occur in our maps (fused pieces, cap chords, truncations), so this case cannot be excluded.

**Options.**
* **F2 (recommended).** Drop `ChainTopStrict` from `SweepSpec`, `FuseSpec` and `MergeSpec`. The
  top is then `C.top` at `topIdx` (least index, `TopIdxSpec`), and other points at the top height
  are allowed, including horizontal top runs and separated topmost points.
  * The sweep work package costed "first topmost walk vertex, possibly with a horizontal top edge" at
    ~600–900 lines plus the mirror.
  * The general case (separated topmost points) should be re-costed; estimate
    1.5–3k lines including the mirror.
  * WP-D's `FusionWeightSpec`/`FusionDegSpec` do not assume strictness, but their glue-chord
    arguments at tied tops (merge-v2 risk R3) must be re-checked.
* F1 plus a proof that `R*` never has two separated topmost places: **not provable** (see above).
* Keep the specs and make the down phase avoid merges: not possible (the down phase *is*
  merges).

A lexicographic `(y, x)` tie-break in the choice of junctions does not help. `ChainTopStrict` is
geometric, and the counterexample is about geometry.

### 4.2 E7 (restore only on `OkModel`) — blocking for the down step, not for the transition

* **Transition: no restoration needed** (T2 of §2.2).
* **Each down step: restoration in `I` is needed.** After extraction, a region has interior
  degree up to `D_H + 4`: `MergeSpec` restores only to its cap `D = D_H`, and `D_H > 4` because
  of the horizontal chord edges (ties). Restoring to 4 in `chainModel C_R` is impossible, because
  the full map of `C_R` has degree `> 4` outside `R`.
* Without restoration, the next host has up to `3(D_H + 5)` items. That exceeds 64, and ties grow
  with the number of chord edges, so `D_H` grows: the bounds compound over the levels.
* The paper does the same restoration (p. 520: "apply the conformality-restoring procedure of
  §3.2 to each region that might have more than four chords").
* `RestoreSpec` itself is unusable here for two reasons: its cost contains `(K+1)⌈log₂(K+1)⌉`
  (the global `BuildNF`), which is superlinear at the low levels; and E7 forbids the interior
  model.

**Recommendation (E7-B).**
1. WP-E: `Restore.FindSpec` (`FindOK`) is stated for `Ok` with
   `∀ P M, Ok P M → OkModel P M ∨ M = interiorModel (Qof P)`. This needs interior-walk
   primitives in the search. WP-C already has interior key comparison and direction
   (`NFLocateDir`, `WalkKey`). Estimate: 1–3k lines for WP-E. `RestoreSpec` can stay as it is.
2. WP-M: **interior oracles by an adapter**, with no change to `ShootCutSpec`.
   * A subarc `A` of the interior walk (weight `≤ γ ≪ n`) is one side of a chain `C_A` of
     `Host.whole` (`OkModel`).
   * `FirstHit` is about the point set, so a shot in `chainModel C_A` answers the interior query.
   * Cutter pieces satisfy `PieceWalk` for the interior walk by composing `WalkAgree`.
   * Sym origins are `InnerPt`s of `chainModel C_A`, because the box band contains all of `Q`.
   * Estimate: 1.5–3k lines.
3. WP-M: the per-level driver of §2.3 (h), linear per round. Estimate: 2–3k lines.

Rejected **E7-A**: a region-local restore inside `C_R` with a modified degree. It re-implements
Lemma 3.2's search (WP-E's 15–25k lines).

### 4.3 M2 (junction placement)

Adopt as recorded, with the leaves of §2.3 (c):
* junctions at `Q` vertices with `Q`-vertex host neighbours;
* connectors padded by one full `Q` edge on each side;
* short arcs folded into connectors, which carry the empty normal form.
`SharedGeneric` then follows from `DistinctHeights`. **No spec change.** The `≤ 64`-item cap is
comfortable (at most 15 items).

### 4.4 Transition weight (`2γ + 1`, review m5)

**Decision: no extra cuts and no extra granularity step.** Keep the semigranularity bound of
`Inv` at `2^(⌈βλ⌉+12)` and split arcs into at most 2 pieces at the first level. Later levels have
weight `≤ γ₁` exactly, because of the horizontal `g`, so the defect does not recur. Update the
`DownPhaseSpec` docstring: m5's "choose a non-horizontal missing edge" should read "choose an
exit chord as the missing edge". The cost is nil.

### 4.5 `HostFullDegSpec`

**True as stated**, with `D = 2·65 + O(1)` (about 130).
* A simple host with `≤ 64` items has `≤ 64` vertices at any height: run vertices have distinct
  heights, `.pt` items give one point each, and repeated points are excluded by `Simple`.
* A region of `Full ∪ F` lies in a trapezoid between consecutive obstacle heights. Its top side
  has `≤ 64` obstacle vertices, hence `≤ 65` chord pieces, and similarly at the bottom. If a
  crossing chord of `F` lies above the region, that replaces the top side.
* Proof: generalize `Facts2Trap`/`Facts2TrapDeg` (`SegObs`) to allow horizontal segments and
  ties. `Good` loses distinct heights and gains "at most `t` vertices per height", with bound
  `2(t+1)`.
* Estimate: 2–4k lines (WP-B).
* Only `MergeSpec`'s `κ D` constant depends on `D`; with E7-B the region degree is 4 again after
  every level.

### 4.6 New obligations with no spec (for information; WP-M owns them)

| # | Obligation | Why | Estimate |
|---|---|---|---|
| L1 | `BuildNFSorted`: phase B of BuildNF on presorted `codeLe` events, cost `κ(K+1)` | `BuildNFSpec` sorts: `n log n` on the final map and at levels with `2^⌈βλ⌉ < log n` | 1–2k |
| B3′ | Box transport for granular (canonical) normal forms with the same vertex sequence | Lemma 4.1 and Brute give `Q`-chain normal forms, while merges need `R*`-chains | 2–4k |
| H1 | `(Host.poly Q H_R).Simple` for the host of a region | `OkModel`, `J.P.Simple` | 2–5k |
| X | Extraction and localization (X1–X4), transition (T1–T4) | core topology of the step | 5–9k |
| A1 | Augmented-chord bookkeeping and removal; base-case completeness (`⊇ Full`) | `N.F = Full` in the post | 1–2k |

## 5. Check of `DownPhaseSpec`

* **Pre.** It provides:
  * `SetupAt`, with `p` and the `⌈i/5⌉` table (`⌈βλ⌉`);
  * `gradeCtx O` holding at `coreReg 1`, with `n − 1 ≤ cap`, which covers every oracle weight
    used (`≤ 2^(⌈βp⌉+12) + 16`);
  * the top-chain NF, robust, `γ'_p`-canonical with cap 4.
  `hostWords n ≤ W` is not stated but follows from the budget (`κ ≥ 128`), exactly as for the
  other phases. `n ≥ 3` follows from `Simple`. Sufficient.
* **Post.** It matches `OutputSpec`'s precondition exactly (checked). `KeepsCore` is not
  required, and nothing later needs `coreReg 0…2`. `phaseBands = Icc 1 24` contains
  `bTrans`, `bDown`, `bDownDrv`, `bCore` and all merge and oracle bands.
* **Cost.** `κ(n + 1)` is achievable (§3).
* **Truth.** `V(Q)` in the interior model has an `IsNF` with `F = Full` (`OutputSpec` consumes
  exactly this), and §2 computes it. The spec is **true and implementable**, conditional on the
  package specs plus the F-G6 and E7 decisions.
* **Docstring.** Update m5 (see §4.4). The "at most 5 arcs and 4 chords" in the M2 paragraph is
  right after E7-B; without it, it is false from the second level on.

## 6. Plan and size (after the decisions of §4)

Files (all `Chazelle/Core/DownPhase*.lean`, `Lemma42*.lean`):
1. `DownPhaseTrans*` (math T1–T4, then RAM);
2. `DownPhaseHost*` (the host of a region, `HostRegular`, `HostWF`, H1);
3. `DownPhaseBox*` (B3′);
4. `DownPhaseExtract*` (X1–X4);
5. `DownPhaseSorted*` (L1, the wrapper over `phaseB_exec`);
6. `DownPhaseLeaves*` (Lemma 4.1 and Brute calls, empty-map connectors, merge chain);
7. `DownPhaseRestore*` (interior oracle adapter, driver; after E7-B);
8. `DownPhaseBase*` (brute force, A1);
9. `Lemma42Cost*` (bridge to `downStep_cost_le`, `DownRecurrence`);
10. `DownPhaseMain` (driver, `downPhase_of`).

Estimate: **25–40k lines** for WP-M. Beyond that, other packages need:
* WP-D: F2;
* WP-E: `FindSpec` on the interior model;
* WP-B: `HostFullDegSpec`.

**Suggested order** while the decisions are pending (math only, no dependency on them): B3′, H1
and the extraction/transition topology (X, T). These are the largest risks.

**Statement of the goal theorem (planned).**
```
theorem downPhase_of (O : OracleIface) (hO : O.Valid) (hsc : ShootCutSpec O)
    (h41 : Lemma41Spec O) (hbr : BruteSpec) (hme : MergeSpec) (hbu : BuildNFSpec)
    (hde : DecompSpec) (hlo : LocateSpec) (hsk : SignKernelSpec) (hfd : FullDegSpec)
    (hhd : HostFullDegSpec) (hfind : Restore.FindSpecI)   -- E7-B
    (hgood : GoodShearExistsSpec) … : DownPhaseSpec (gradeCtx O)
```
`MergeSpec` here is the F2-weakened one.

## 7. Findings during implementation

### M6: box transport needs a filter (approved)

**Problem.** `Chain.radius = coordBound C.P + 1`, and `coordBound` sums `|x| + |y|` over **all**
host vertices, so the box of an `R*`-chain is strictly smaller than the box of the same
`Q`-portion as a chain of `Q`. A γ-canonical normal form of a `Q`-chain may contain
**wall-to-wall chords below the chain**, at the height of a far vertex of `Q`.
* Such a chord may lie outside the smaller box, where it is not admissible (finding B3).
* `ContractionCond` does not exclude these chords: removing the lowest one merges the two arcs of
  the region above it, which may weigh up to `2γ > γ`.
* `Lemma41Spec` and `BruteSpec` say nothing about chord heights.
So the box transport (B3′) of their outputs is unprovable as stated.

**Decision (option 1, no spec change).**
1. Drop the wall-to-wall chords of the leaf normal form: the records with both ends on box
   walls `1` and `3`.
   * Every remaining chord has an endpoint on the chain, since an end on the slit is at a height
     `≥ top`, hence at the top vertex.
   * So the remaining chord heights lie in `[min, top]` of the chain, strictly inside both boxes.
2. BuildNF in the `R*`-chain model on the filtered chord list. This needs per-chord transport
   only: admissibility and attachment.
3. Run `GranularizeSpec` to `2γ` in the `R*`-chain model. This needs the transport of regions,
   degree and weights.
4. Absorb the factor 2 at the next level by splitting each arc into 2 pieces, as for the
   transition. The recursion index stays `⌈βλ⌉ + 11`.

**Why the filtered map is `2γ`-semigranular with an unchanged degree bound.**
* A horizontal line at a height inside the chain's vertex-height range meets the chain, so a
  wall-to-wall chord lies strictly below the chain's lowest vertex.
* The wall-to-wall chords therefore form a nested stack below the chain. The regions between
  consecutive stack chords, and below the lowest one, have only box edges (uncounted) on their
  arcs and degree `≤ 2`.
* Removing the stack merges these layers with the region `V` directly above the topmost stack
  chord `c`, and changes no other region.
* The merged region has
  * the exits of `V` except `c`, so its degree is `≤ deg V ≤ D`;
  * the arcs of `V`, except that the two arcs of `V` ending and starting at the two ends of `c`
    are joined through box edges into one arc. Its weight is at most the sum of the two weights,
    by the arc-splitting lemmas `Model.arcWt_le_split`/`_vertex` and `arcWt_mono`, so `≤ 2γ`.

**Transport.** Use `φ = σ × σ`, where `σ` is the piecewise-linear increasing bijection that is
the identity on `[-B, B]` and maps `±R` to `±R'`, with `B = min(R, R') - 1/2`. Then `φ` fixes
the chain and maps the box, the slit and the domain of `C` onto those of `C'`. It maps
horizontal chords at heights in `(-B, B)` to horizontal chords at the same height, and each walk
edge onto the corresponding walk edge, monotonically. Hence `φ` preserves regions (components),
`TouchesIn`, degrees, cuts, arcs (through a key map that is monotone on each edge) and weights.

**Status (M6 / B3′): proved.** No sorry; axioms are propext, Classical.choice and Quot.sound only. The main theorem is `BoxT.boxTransport_nf` in `Chazelle/Core/DownPhaseWallChain.lean`:
* **Inputs.** `Twin C C'` (same vertex sequence), both hosts simple, and `IsNF (chainModel C) Q N` with `DegLe d` and `γ`-semigranular.
* **Output.** The triples of `N` without wall-to-wall records form a `ChordTriplesOK` list for `chainModel C'`. Its family is `DegLe d` and `2γ`-semigranular there, which is the input `BuildNF` and then `Granularize` need.

The route differs from the region-transport sketch above:
* **Per-chord transport** (`DownPhaseBoxChord`, `…Attach`, `…Transfer`). The chord and its `SideAttach` go through `φ`. The key order, arc weights and edge directions agree (`KeyCongr`). So `buildNF` gives the **literal same record** in both models (`KeyCongr.buildNF_eq`, `DownPhaseBoxBuild`). Degree and weight bounds then transfer as record properties (`IsNFRec.transfer`), with no region topology under `φ`.
* **Filter, weights** (`DownPhaseDropWt.semigranular_drop`, key-only). Wall cuts lie in a key interval `I ⊂ (1, 4)`. Kept cuts avoid `I`, and counted edges lie after it. So an arc of a kept region either is an arc of a region of the full family, or its counted edges lie in its first and last pieces.
* **Filter, degrees** (`DownPhaseDropDeg.degLe_drop`, slab topology). A kept region either misses the slab below the lowest kept level, and is then a region of the full family, or lies in slab ∪ `X`. In the second case all its exits touch `X`, the region of the full family above the highest wall chord.
* **Heights of wall-to-wall chords** (`DownPhaseWallChain`): `wall_shape` shows the chord is full-width, and `chain_above` (IVT along the chain) shows it lies below the chain.

## 8. X (extraction and transition topology): formal plan and status

**Done** (all compile; no sorry):
* `DownPhaseArcT`: `ArcT.ArcCorr` and `arcWt_le`, the abstract arc transfer.
  * `ArcCorr` holds when a strictly increasing key map `κ` from an unwrapped key range of the
    interior model onto a range of chain keys satisfies: vertices ↔ vertices; chain cuts give
    interior cuts; interior facing `V` gives chain facing `U`; chain edges are counted.
  * Then every cut-free interval facing `V` inside the range weighs at most `weight U`.
  * This is the weight half of X2 and of T3.
* `DownPhaseArcBrk`: the piecewise linear map `brk` over breakpoints (host keys), with its
  monotonicity, surjectivity and the rule that only breakpoints map to integer keys.
* `DownPhaseLocal`:
  * `near_sub_region` (interior model): near a non-cut position, the domain lies in the region
    faced just after it.
  * Localization, when the added chords lie inside a region `R` of `S`:
    * each new region is inside `R` or is an old region;
    * old regions keep their exits and weights (`weight_other`, via `Gran.weightLocal`);
    * exits inside `R` are added chords or exits of `R`, which gives X3: degree `≤ D_H + 4`.

**Remaining**:
* X-4, tour side `A` of a chain:
  * the walk edge of chain edge `k` traversed in increasing index, and its contiguity (split
    only at the top when `sideBeta = true`);
  * the points and left sectors there, in chain vertices.
* X-5, the host chain `C_R`: `hostPts` minus a chord edge `g`. Chain vertex `k` has host key
  `ξ k`.
* X-6, per `R`-arc: breakpoints `β` are the unwrapped host keys of the arc. Then `ArcCorr` for
  `K := {c ∈ N_R.F | c meets R}`:
  * points agree;
  * left sectors are positively scaled (`sideCcw_smul`);
  * cuts: a chain chord attached on side `A` meets `R` (by `near_sub_region`), so it is kept
    and attached in the interior walk;
  * facing: offsets are positively scaled.
* X-8, top: `R` lies below its highest host point (walk axiom `reach` plus `near_sub_region`).
  So when the top vertex is strictly inside an arc, the up direction is not in the side-`A`
  corner, `sideBeta = false`, and side `A` is contiguous.
* X-7, assembly:
  * `K` is admissible in the interior model, with its open parts in `R`;
  * degree via `exits_inside`, weight via `arcWt_le` on each arc of `V`, which lies in an arc of
    `R`;
  * `K ≤ |N_R.F|` for X4;
  * independence across regions.
* T (transition): the same with host `Q` and chain `Q` minus `e_{n−1}`. Side `A` or `B` depends
  on `LeftInside Q`. Arcs through `e_{n−1}` are split into two ranges, giving `2γ + 1`.

**Status update (X extraction core done).**
* Built since the plan above:
  * `DownPhaseHost*`, `DownPhaseTourA`, `DownPhaseExtract{Geom,Piece,Top,Corr}`: X-4 to X-6 and
    X-8.
  * `DownPhaseExitEdge`: every exit chord joins two consecutive host keys.
  * `DownPhaseFrontier`, the Jordan argument:
    * `H.filled ⊆ Q.filled`;
    * `R ⊆ int H`;
    * the frontier of `R` lies on `∂H`;
    * kept chords are interior chords, with open part in `R` (`kept_adm`).
  * `DownPhaseExtractMain`:
    * X1: `chordFamily_kept`, `kept_local`;
    * `exists_chain_region`;
    * X2: `weight_kept`, weight `≤` the chain region's weight;
    * X3: `deg_kept`, degree `≤` chain degree plus `deg R`.
* **Hypothesis: `g` must be a chord gap** (`ChordGap … g`). With an arc gap, a chain chord can
  cross the gap edge out of `R`. A chord gap always exists (`exit_chordGap`).
* X4 is immediate: `kept R F₁ ⊆ F₁`.
* Remaining: the E7-B adapter and the per-level driver.

**Status update (transition T1–T4 done).**
* Files: `DownPhaseTourB`, `DownPhaseTrans{Dom,Clip,Deg,Side,Wt,Main}`.
* Main theorem `Trans.transition`. Assumptions:
  * `Q` simple;
  * `Top Q C`: `C.P = Q`, `C.s = 0`, `C.m + 1 = Q.n`;
  * `DistinctH Q`;
  * `F₀` a chord family of `chainModel C` with `Semigranular γ` and `DegLe d`.
* Conclusions, with the pieces `pieces Q F₀` (the interior chords of `Q` inside chords of `F₀`):
  * T1: the pieces form a chord family of the interior model.
  * T2: `DegLe d`.
  * T3: `Semigranular (2γ + 1)`.
  * T4: at most `|F₀|` chords.
* Key facts behind the proof:
  * **One piece per chord.** A chain chord meets `∂Q` at most once, on the open last edge, and
    crosses it (`cross_sides`, from Jordan `strip` + `edge_sides`).
  * **One run of the chain walk.** The inner side (side A if `LeftInside`, else side B) is a
    single run with a constant shift `c₀` (`exists_shift`). The tour start never falls inside
    the inner side: the up direction is not in the interior corner at the top (`up_not_corner`).
    So `κ x = x + c₀`, with no breakpoints.
  * **The weight bound.** Arcs split at the last edge into at most two straight pieces
    (`arcWt_le_trans`).

## 9. E7-B: interior oracles from the chain-model oracles (plan)

**Target.**
* `ShooterOK sh' Bs F' (gradeCtx O) Ok'` and `CutterOK cu' Bc G' H' (gradeCtx O) Ok'`, with
  `Ok' P M := OkModel P M ∨ M = interiorModel (Qof P)`.
* These are built from `ShootCutSpec O`, whose oracles `sh`, `cu` serve `OkModel`.
* On a chain descriptor (kind 0), `sh'` and `cu'` just run `sh` and `cu`.
* Files: `DownPhaseOracle*.lean`.

**The chain of a subarc.** An interior subarc of weight `w ≤ γ` spans the input vertices
`a, a+1, …, a+ℓ` (mod `n`), with `ℓ ≤ w + 1`. The adapter uses the chain `C_A` of `Q` with
host `Host.whole`, `s = a` and `m = ℓ`.
* `C_A.P = Q` is simple, and the host is regular and of length 1, so `C_A` is an `OkModel`.
* `C_A` may pass `e_{n-1}`: chain indices are taken mod `n`.
* The interior walk runs along one side of `C_A`: side A if `LeftInside`, else side B
  (`TourA`/`TourB`).
* **Its descriptor needs `C_A.topIdx`, which cannot be computed by scanning.**
  * A scan costs `O(γ)`, but `F γ ≈ κ log γ · (h(γ) γ²)^{1/3}` and `h(γ) ≈ γ^β` with `β < 1`,
    so `O(γ) ⊄ O(F γ)`.
  * Instead, `topIdx` is read from the grade table (`GradeRaw`): the dyadic cover of
    `[a, a+ℓ]` (two covers when it wraps past `n-1`) has `O(log γ)` grade chains, whose
    descriptors hold their tops.
  * The top of `C_A` is the highest of these tops, found by one height comparison per piece.
  * `sideBeta` then follows from one sign test at the top (the `Brute` orientation kernel), or
    from the part holding the top (`L41.whole_sideBeta`).
* **Split at the top.** The top `T_A` of `C_A` need not be a convex peak of `Q`. When the up
  direction lies in the interior corner at `T_A`, the chain walk's inner side is split there by
  the slit (the second case of `PieceWalk`). An interior subarc through `T_A` then becomes two
  chain subarcs.
  * The shooter shoots at both and keeps the nearer hit: `ShotListG` on `chainModel C_A` with
    the two arcs and no holes.
  * The cutter cuts both and concatenates the two piece lists.

**Math layer.**
* O1. `C_A`, its vertices and its `OkModel` facts.
* O2. The inner-side correspondence of the interior walk with the chain walk of `C_A`, keys
  shifted by a constant on each run. This generalizes `Trans.exists_shift`, now with the
  possible split at the top.
* O3. The interior `arcSet` of the subarc equals the union of the chain `arcSet`s of its one or
  two pieces, so `FirstHit`/`NoHit` transfer; `ProperPos` and `InnerPt` transfer too. Chain
  `InnerPt` is implied by being inside the box band.
* O4. The cutter pieces:
  * `PieceWalk` for the interior model, by composing `WalkAgree`;
  * interior `arcSet`/`arcWt` of each piece.

**RAM layer.**
* O5. The top of `C_A` by the grade-table cover loop.
* O6. Allocating the host record and the descriptor above `ALLOC`.
* O7. Marshalling the registers:
  * translating positions between the interior walk and the chain walk: arithmetic on the edge
    index with the shift, and reversal for `¬LeftInside`;
  * the calls to `sh` / `ShotListG`, or to `cu` twice;
  * translating the hit or the piece list back.
* O8. Assembly for `Ok'`.

Estimate: 4–6k lines; the math layer O1–O4 comes first.

**E7-B status.**
* Done:
  * `DownPhaseOracleChain` (O1, O2):
    * `subChain Q a m`;
    * `okModel_sub`: `OkModel` via `Host.whole`, which is regular;
    * `iw_tour`: the interior walk read from `uStart` visits the tour of the chain from
      `jStart` (upward if `LeftInside`, else downward);
    * `pieceWalk_sub`: `PieceWalk (interiorModel Q) (subChain …)`, one stretch or two meeting
      at the top (via `ShootCut.pieceWalk_tour`).
* Next:
  * O3, the `arcSet` transfer along an `Agree` stretch (`WalkEmbed.Agree`, `off`, `dOf`;
    compare `ShootCut.arcSet_nat`). Positions `⟨(g+d) mod n, h⟩ ↔ ⟨g'+d, h⟩` keep `param` and
    `pos`, because `wa`/`wb` agree.
  * Then O4 and the RAM layer O5–O8.
* Inputs the RAM adapter must also handle:
  * Arcs of weight `≥ n - 1`: the capacity `2^(Λ-1)` can exceed `n`. Split the subarc at a
    vertex into two chains of `≤ n - 1` edges.
  * Sub-edge arcs (`w ≤ 1`): one edge, whose top is an end, so there is no split.

**E7-B target statement and two findings (WP-M, continued).**

* Target (`DownPhaseOracle*.lean`), with `OkI P M := OkModel P M ∨ M = interiorModel (Qof P)`
  and the adapter bands `ioBands := insert bUp oracleBands`:
  * `IOrc.interiorShooter_of : ShooterOK sh oracleBands F (gradeCtx O) OkModel →
    ShooterOK (shI sh) ioBands (fun γ => 4 * F γ + κI * (⌈log₂ γ⌉ + 1)) (gradeCtx O) OkI`;
  * `IOrc.interiorCutter_of : CutterOKP cu oracleBands G H (gradeCtx O) OkModel →
    CutterOK (cuI cu) ioBands (fun γ => 4 * G γ + κI * (G γ + ⌈log₂ γ⌉ + 1)) H (gradeCtx O) OkI`;
  * `IOrc.interiorOracles_of (hSC : ShootCutSpec O) (G12 for its cutter) : ∃ shI cuI κ, …` both.
  * On a chain descriptor (kind `0`) `shI`/`cuI` run `sh`/`cu` unchanged.
* **Finding E7-B1 (bands).** An adapter that calls `sh` (frame `oracleBands`) must keep its own
  state (the translation data of the query) across the call.  `sh` may overwrite every register
  of the oracle bands, and the adapter cannot locate a memory record after the call (the
  allocator moves by an unknown amount), so the state must live in a register band outside
  `oracleBands`: the adapters use band `bUp = 17` (the up phase is over when they run).  The same
  holds for `ShotListG` (its block `R` must be outside the oracle bands).  **Consequence for
  WP-E:** `Restore.FindSpec` requires `Bs ⊆ oracleBands`; for the interior oracles it must accept
  `Bs, Bc ⊆ insert bUp oracleBands` (and `FindOK`'s frame then includes `bUp`), e.g. by
  quantifying over the oracle bands `B₀ ∋ …` with `bRestore ∉ B₀`.  `RestoreSpec` is unaffected.
* **Finding E7-B2 = proposed G12 (cutter piece ends).** `CutterOK`'s post fixes only the *keys*
  of the piece ends.  A piece end between two kind-0 pieces may be an improper position
  (parameter outside `[0, 1)`, e.g. `⟨p - 1, h⟩` with parameter `1 + t`) whose key has no
  counterpart on the interior walk: its walk edge lies outside the stretch where the chain walk
  and the interior walk agree, and the parameter it encodes is relative to that other edge.  The
  adapter can then not translate the piece list.  Proposed fix (like G6/G9 for the shooter): add
  `∀ i, i < q → ProperPos M (Qof P) P.n ⟨pc i 0, pc i 1⟩ ∧ ProperPos M (Qof P) P.n ⟨pc i 2, pc i 3⟩ ∧
  pc i 0 < M.W.n ∧ pc i 2 < M.W.n` to `CutterOK`'s post.  The WP-G cutter already proves it
  (`PcOK` has `ProperPos` and `edge < 2m + 7` for both ends).  Until then the adapter assumes
  `CutterOKP` (= `CutterOK` with that conjunct), defined in `DownPhaseOracleCut*.lean`.
  (Without G12 the adapter would have to re-cut every run of kind-0 pieces edge by edge, about
  +1k lines.)
