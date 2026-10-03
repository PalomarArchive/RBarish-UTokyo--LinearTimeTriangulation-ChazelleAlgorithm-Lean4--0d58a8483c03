# Merging layer, revision 2: glue chords, additive loss, revised granularity schedule

Status: **adopted** (with the review changes M1, M2 and m1–m4) in the consolidated spec revision,
`design-chazelle-core.md` §10. The draft file `Chazelle/Core/SpecMergeV2.lean` has been
folded into the official specs and deleted: the merge layer is in `Core/SpecMerge.lean`, the schedule in
`Core/SpecPhases.lean`. The `V2` suffixes were dropped (`FuseSpecV2` is now `FuseSpec`, `gradeGranV2` is
now `gradeGran`, and so on; see the table in §10.2 of the core design). This document was written as a
proposal answering findings D1–D4 of `design-chazelle-core.md` §9.5–9.6.

## 0. Decision in one paragraph

D1 holds: the fusion of two γ-semigranular submaps is not γ-semigranular in the formal chain model.
We take **option 2** of §9.6, in the following precise form:

* The fusion adds **at most 5 glue chords**, `Junction.glueChords`:
  * the vertex chords of `C` at the tops of `C₁` and `C₂`, where their slits were (`topChords`, at most 4);
  * when the shared vertex `v` is a local extremum of `C`, one **cap chord** (`capChords`). It is shot from
    the higher arm of `v` at the height of the lower neighbour, into the inner sector.
* Assume the shared vertex and its two neighbours have pairwise distinct heights (`SharedGeneric`). This is
  automatic for chains of `Q`. Then the result is **(γ + 1)-semigranular** (`FusionWeightSpec`), so
  `c₀ = fuseLoss = 1`.
* A merge therefore needs a target `γ ≥ γ₀ + 1` (`MergeSpecV2`).
* The canonical granularity becomes `γ'_λ = 2^⌈βλ⌉ + λ(⌈log₂ λ⌉ + 2)` (`gradeGranV2`). This satisfies
  `γ'_{λ-1} + ⌈log₂ λ⌉ + 1 ≤ γ'_λ`, the loss of the at most `1 + ⌈log₂ λ⌉` merge levels of Lemma 4.1.
  It also satisfies `2^⌈βλ⌉ ≤ γ'_λ ≤ 1201 · 2^⌈βλ⌉`, all proved.
* All costs change by constant factors only. The pure-λ arithmetic in `Cost/UpPhase.lean` is reused
  unchanged. `Cost/DownPhase.lean` needs its recursion index shifted, from `⌈βλ⌉` to `⌈βλ⌉ + 11`.

A loss of `c₀ ≥ 1` is **unavoidable** with real chords (§3.2). Option 1 (null chords) is correct, but it
changes the proved `Chain/*`, `Core/Facts*` and the normal form.

## 1. D1 confirmed by hand

Take `P = [(-1,2), (0,0), (1,1), (0,3)]` and the junction `s = 0`, `m₁ = m₂ = 1`, so `C₁ = a→v`,
`C₂ = v→b` and `C = a→v→b`, with `a = (-1,2)`, `v = (0,0)`, `b = (1,1)`. Let `S₁ = S₂ = ∅` and `γ = 2`.
The box radius is `R = coordBound P + 1 = 4`.

**Inputs.** Each input chain has 2 counted edges. The empty map has the whole walk as its only arc, so
its weight is `2 ≤ γ`.

**Fusion.** `J.fusion ∅ ∅ = J.sharedChords` (proved: `fusion_empty`). These are the two horizontal chords
at `v`, namely `[(-4,0),(0,0)]` and `[(0,0),(4,0)]`. Both directions are free, because the chain lies
above `y = 0` except at `v`.

**The walk of `C`** (`sideWalk`, `m = 2`, 11 vertices):

| Walk edge(s) | Runs | Notes |
|---|---|---|
| 0–4 | box | |
| 5 | slitTop → a | |
| 6 | a → v | |
| 7 | v → b | |
| 8 | b → v | |
| 9 | v → a | |
| 10 | a → slitTop | |

The top of `C` is the endpoint `a`, so the tour is `a, v, b, v, a`. The counted edges are 6–9.

**Sectors at `v`.**
* At walk vertex 7 (corner a→v→b), the left sector is the counter-clockwise arc from the direction of
  `b - v` (45°) to the direction of `a - v` (116.6°). This is the **inner** companion: it contains no
  horizontal direction.
* At walk vertex 9 (corner b→v→a), the sector contains 180°, 270° and 0°. This is the **outer**
  companion, and both chords attach there.

**Cuts and arcs.** The cuts are at keys `1.5` (left wall), `3.5` (right wall) and `9`. The arcs are:

| Arc | Edges met | Counted edges | Region |
|---|---|---|---|
| (1.5, 3.5) | box only | none | lower |
| (3.5, 9) | 3, 4, 5, 6, 7, 8 | 6, 7, 8 | upper |
| (9, 1.5) | 9, 10, 0, 1 | 9 | upper |

The upper region therefore has weight `3 > γ = 2`. **D1 is confirmed.**

The same shape with monotone arms of `m` edges gives the ratio `3m` against `γ = 2m`. The arc through
the inner companion carries one side of `C₁` and both sides of `C₂`.

**The same example with the glue chords.**
* Cap chord: `v` is a minimum, `b` is the nearer neighbour (height 1) and `a` is the farther one. The
  origin is `(-0.5, 1)` on `[v, a]`, and the chord is `[(-0.5,1), (1,1)]`, attached at key `6.5` and at
  `b` (key `8`).
* Top chords: two at `a` (to both walls) and two at `b`. The left chord at `b` coincides with the cap
  chord.

The largest arc is now `(6.5, 8)`, with counted edges {6, 7}, so the weight is `2 ≤ γ + 1`.

## 2. Where the fused arcs glue pieces of old arcs

Notation:
* `C = J.whole` and `W = sideWalk` of `C`; `Wᵢ` is the walk of `Cᵢ`.
* `v` is the shared vertex, with neighbours `u` (on `C₁`) and `w` (on `C₂`).
* `S' = J.fusion S₁ S₂ ∪ glueChords J`.

### 2.1 The glue points

Compare the walk `W` with `W₁` and `W₂` position by position. At any position that is not listed below,
the corner `prev → point → next` is the same in `W` and in `Wᵢ`, so a chord attaches (`SideAttach`) there
in one walk if and only if it does in the other. There are four kinds of exceptions.

**(G1) The two companions of `v`.**
* In `Wᵢ`, `v` is an endpoint, so it is one turnaround position with a full-turn sector.
* In `W`, it becomes two positions: `A` (corner u→v→w) and `B` (corner w→v→u).
* The stretches of `W` on either side of `{A, B}` are exactly "the tour of `C₁` (with the box of `C`,
  if `top(C) ∈ C₁`)" and "the tour of `C₂`". The two sides of the walk meet only at `A` and `B`.

**(G2) The slit copy of `top(C₂)`**, when `top(C) ≠ top(C₂)`.
* In `W₂`, the box is inserted at the copy of `top(C₂)` whose sector contains "up" (`SideGood`).
* In `W`, that copy is a single position with no box.
* An arc of `S₂` can be cut inside the box. For example, an `S₂` chord can end on the left wall. The
  corresponding stretch of `W` then glues two different `S₂` arcs, of weight up to `2γ` in total.

**(G3) The same for `top(C₁)`**, when `top(C) ≠ top(C₁)`. With ties in hosts, `top(C₁)` can differ from
`top(C)` while being topmost. `topIdxs` covers every case by using both tops.

**(G4) Chain endpoints `v₀` and `v_M`** are turnarounds in both walks, so they are **not** glue points.
The box of `C` is inserted where the box of `C_{top}` was, and it is not a glue point either.

### 2.2 Which glue points are cuts

**(G1), monotone case.** Suppose `u`, `v`, `w` have distinct heights and `v` is monotone (one neighbour
above, one below). Then each companion's open sector contains exactly one horizontal direction, and that
direction is free: the edges at `v` are not horizontal, and the slit and box are not horizontal
obstacles at `v`. Both companions are cuts through `J.sharedChords`.

**(G1), extremum case.** If `v` is an extremum:
* The **outer** companion contains both horizontals, both shared chords attach there, and it is a cut.
* The **inner** companion contains no horizontal direction. It is never a cut, and this is exactly where
  the paper puts its null chord.

**(G2), (G3).** The slit copy of a top vertex `t ∉ {v, top(C)}` has a sector that contains "up" and at
least one horizontal direction that is not along an edge. That direction is free for `C`: near `t` the
only obstacles are the two edges at `t`, because the slit of `C` sits at `top(C) ≠ t`. The vertex chord
of `C` in that direction attaches at this copy, so `topChords` makes it a cut. If `t = v`, the case is
(G1). If `t = top(C)`, the chords are harmless extra cuts.

### 2.3 The cap chord

Let `v` be a local extremum; by symmetry, a minimum. Let `near` be the neighbour with the smaller height
difference, `far` the other one, and `h = near.y`. `SharedGeneric` gives `v.y < h < far.y`.

* **Origin.** `p = capOrigin` is the point of the open edge `(v, far)` at height `h`.
* **Direction.** `capDir` points towards `near`. `near` is strictly on the inner side of the line
  `(v, far)`, because the inner sector is the convex angle between the two arms. Since `near` is at the
  height of `p`, the open segment from `p` to `near` lies on that side.
* **The ray is free.** `p` is an interior point of a non-horizontal edge. No other obstacle passes
  through `p`: the chain is simple, `p` lies below `top(C)`, and `p` is inside the box.
* **The chord is admissible.** `shoot C p σ` is an augmented chord (`Merge.shoot_mem_augChords`). Its
  height `h` is a vertex height (`HeightsIn`).
* **Where it attaches.** It attaches at `p`, on the copy of the walk edge `(v, far)` whose left side is
  the inner side. That copy is the walk edge immediately after (or before) `A`.

### 2.4 The weight bound (`FusionWeightSpec`, paper proof)

Let `I` be an arc of a region of `S'`: a maximal cut-free open key interval.

**(a) Arcs that do not contain `A`.** By §2.2, `I` contains no glue point, so it lies in one side of the
walk. Map it into `Wᵢ`; the map is order-preserving, and counted edges go to counted edges.
* Every `Sᵢ`-cut on this stretch is an `S'`-cut. By `Merge.end_mem_fusion`, the fused chord contains the
  old chord near the common endpoint. Attachment is local, and the corners agree off the glue points
  (§2.1).
* So `I` lies inside a maximal `Sᵢ`-cut-free interval `I₁`.
* `I₁` is an arc of one region `U` of `Sᵢ`: no chord separates two keys of `I₁`, so
  `CutStructureSpec` (3) applies. If `Sᵢ = ∅`, `I₁` is the whole walk and `a = b = 0`.
* Hence `arcWt I ≤ arcWt I₁ ≤ weight U ≤ γ` (`Model.arcWt_mono`).

**(b) The arc that contains `A`.** Here `v` is an extremum. Let `k` be the natural key of `A` and `q` the
key of the cap chord's attachment, which lies on the walk edge adjacent to `A`. Say it is the edge after
`A`; the other case is symmetric. Split `I = (a, b)` at `k` (`Model.arcWt_le_split_vertex`):

  `arcWt (a, b) ≤ arcWt (a, k) + arcWt (k, b)`.

* `(a, k)` contains no glue point, so by (a) it is at most `γ`.
* `(k, b)` lies in `(k, q)`, which meets exactly one walk edge, so it is at most 1.

Hence `weight ≤ γ + 1`.

The formal proof needs one library lemma that does not exist yet. See §8, gap O1.

## 3. Options, checked against the library

### 3.1 Option 1: model null chords

This is faithful to the paper, and it is the only way to get `c₀ = 0`. It requires changing:
* `Model` (a null-cut field), `IsCut` and `IsArc`;
* the WP-B facts `CutStructureSpec`, `ArcsPerRegionSpec`, `Lemma23Spec` and `AttachFaceSpec`, all proved
  against the present `IsArc`;
* the normal form (arc records split at null cuts), `BuildNF`/`Locate` (WP-C, proved) and the oracle
  interfaces.

**Rejected** as too invasive for no asymptotic gain.

A lighter variant, "null cuts in the weight only", is also rejected. Normal-form arcs, and the arcs the
oracles shoot at, would remain the long formal arcs. A zig-zag coil, where every vertex on one side is an
inner extremum copy, makes them unbounded, so the oracle costs `F`, `G`, `H` would blow up.

### 3.2 Option 2 with exactly γ is impossible

In the D1 example, the arc `(6.5, 8)` has weight 2. It meets edges 6 and 7 only at heights in `(0, 1)`
and at the inner copy of `v`. No vertex of `Q` has a height strictly between 0 and 1, and the inner copy
has no horizontal direction. So no real chord at a vertex height is attached inside this arc, and no
chord can split it.

Now scale the example: a coil on the far side, where the inner copies have no vertex chords, gives an arc
of weight `γ + 1` through `A` that no admissible chord splits. So `c₀ ≥ 1`.

### 3.3 Option 2 with `c₀ = 1` (chosen)

It needs only:
* 5 extra chords, which the sweep finds as extra query points (§5.1);
* `SharedGeneric`;
* the revised schedule (§6).

### 3.4 Chains with ties (down-phase hosts)

Here `SharedGeneric` may fail. Case analysis:
* `u.y = w.y` with `v` below: either a vertex chord at `u` or `w` attaches next to `A`, or a chain vertex
  pokes into the triangle `uvw`. In the second case its height lies strictly between `v.y` and `u.y`, and
  a cut lands on an arm.
* Only if the two edges beyond `u` and `w` are **both horizontal** does the cut move out to 2 edges.
* A run of collinear horizontal edges is unbounded in general.

Hosts avoid this if the down phase uses as junction vertices the `Q`-vertices `a'ᵢ`, `b'ᵢ` (non-horizontal
incident edges) and brute-forces regions whose `R*` is tiny. A tie at `a'ᵢ` needs the chord `aᵢbᵢ` to be
at the height of the arc-neighbour of `a'ᵢ`. That makes `R` a one-arc triangle, which brute force
handles. This is recorded as obligation O5 for WP-M.

## 4. Degrees (D4) and restoration

`FusionDegSpec` is stated existentially (`∃ capF`). Only `RestoreSpec`'s constant `κ d₀ D` depends on the
cap. Paper-level sketch in the formal model, for a region `R` of `S'`:

1. **At most one run per side.** Arcs of `R` appear around `R` in walk order (Lemma 2.2 /
   `side_lemma21`). The two sides are contiguous stretches of `W` meeting at `A` and `B`. The arc through
   `A`, if any, belongs to both runs.

2. **One `S₁` region per run.** Inside the side-1 run, a chord joining consecutive arcs has both
   endpoints on side 1. It is one of the following:
   * (α) a chord of `S₁`. Use `fusion_mem_left` for chain endpoints. For box endpoints, an `S₁` chord
     that does not cross `C₂` is unchanged, and one that crosses has pieces ending on `C₂`.
   * (β) a wall-derived piece `[wall, q]` of an `S₂` chord, lying inside one `S₁` region.
   * a shared or glue chord.

   In cases (α) and (β), the arcs on `R`'s side of the chord lie in the same `S₁` region. So all arcs of
   the run lie in one region `U₁`, and the (α) chords are exit chords of `U₁`: at most `D` of them.

3. **At most 4 (β) chords.** Horizontal wall chords separate the domain (Lemma 2.1). So `R` faces each
   wall inside a single gap between consecutive wall-attached chords, which gives at most 2 (β) chords
   per wall.

4. **Totals.** At most 2 run-crossing chords, 2 shared chords and 5 glue chords. The side without the box
   has no (β) chords. So `deg R ≤ 2D + 4 + 2 + 7 = 2D + 13`.

**Restoration** (`RestoreSpec`, unchanged) takes degree `capF D` and full degree `≤ D`, and returns
degree `≤ D`. It only adds chords, so arcs shrink and `(γ + 1)`-semigranularity is kept. Granularity
enforcement (`GranularizeSpec`, unchanged) then removes chords towards any target `≥ γ + 1`. This is why
`MergeSpecV2` requires `γ₀ + 1 ≤ γ`.

## 5. Revised statements (compiled in `SpecMergeV2.lean`)

The Lean names use `V2` instead of primes.

| Paper / old name | New statement |
|---|---|
| — | `glueChords J = topChords J ∪ capChords J`; `SharedGeneric J`; `HeightsIn Q C` |
| (math of Lemma 3.1) | `FusionWeightSpec`: γ-semigranular inputs ⇒ `J.fusion S₁ S₂ ∪ glueChords J` is `(γ + fuseLoss)`-semigranular, `fuseLoss = 1` |
| D4 | `FusionDegSpec`: `∃ capF, DegLe D` inputs ⇒ `DegLe (capF D)` |
| sweep pp. 503–507 | `SweepSpecV2` (band `bSweep = 24`) |
| `FuseSpec` | `FuseSpecV2` |
| `RestoreSpec`, `GranularizeSpec` | unchanged |
| `MergeSpec` | `MergeSpecV2` |
| `gradeGran`, `cutGran`, `topGran` | `gradeGranV2 λ = 2^⌈βλ⌉ + fuseLoss·λ(⌈log₂ λ⌉+2)`, `cutGranV2 γ = gradeGranV2 ⌈log₂ γ⌉`, `topGranV2` |
| `GradeRaw`, `gradeCtx`, `ShootCutSpec` | `GradeRawV2`, `gradeCtxV2`, `ShootCutSpecV2` (`h = cutGranV2`) |
| `Lemma41Spec` | `Lemma41SpecV2`: output `gradeGranV2 λ`, needs `λ ≥ lemma41Start = 7` (below 7: `BruteSpec`) |

### 5.1 `SweepSpecV2`

This is a separate procedure, because the fusion driver calls it twice, once per side.

**Input.**
* The two normal forms, with degree `≤ D` and `γ`-semigranular.
* A side `i`.
* An arbitrary list of `L` **query points**: walk positions of `Cᵢ` with a direction. The procedure sorts
  them itself.

**Output.** For each query, a flag (is the direction free for `C`?) and a correctly attached record of
the chord `Merge.shoot C z σ` seen in `C` (`SeesInWhole`).

**Cost.** `κ D (K₁ + K₂ + L + 1)(F γ + ⌈log₂ (K₁ + K₂ + L + 1)⌉ + 1)`.

**What the fusion queries.**
* The endpoints of the `Sᵢ` chords.
* The companions of `v` (the shared chords).
* The tops of `C₁` and `C₂` (the top chords).
* `capOrigin` (the cap chord).

Box points are included: they lie on both walks.

**Shooting.** Only `Ok left` and `Ok right` are used. This resolves D3, which reported that the fusion
needs to shoot in the whole chain's model. `FuseSpecV2` still assumes `Ok whole`, which is harmless:
`MergeSpecV2` has it.

### 5.2 `FuseSpecV2`

Changes from `FuseSpec`:
* The output is exactly `J.fusion S₁ S₂ ∪ glueChords J`, with at most `2(K₁ + K₂) + 7` chords.
* It has degree `≤ capF D` and is `(γ + fuseLoss)`-semigranular.
* It additionally assumes `Ok whole` and `SharedGeneric`.
* The cost is `κ D (K₁ + K₂ + 1)(F γ + ⌈log₂ (K₁ + K₂ + 1)⌉ + 1)`. This resolves D2: `BuildNF`'s
  `K log K` is paid by `log K`, because semigranularity alone does not bound `K` by `m`.

### 5.3 `MergeSpecV2`

Changes from `MergeSpec`:
* It requires `γ₀ + fuseLoss ≤ γ` and `γ₀ + fuseLoss ≤ X.cap`, plus `SharedGeneric`.
* Its cost is `κ D (K₁ + K₂ + 1) F(γ₀+1) G(γ₀+1) (H(γ₀+1) + ⌈log₂ (m+1)⌉ + 1)`.
* `⌈log₂ (m+1)⌉` is kept: the inputs are *canonical*, so Lemma 2.3 gives `Kᵢ ≤ c(D)(mᵢ + 1)` and
  `log K ≤ log m + O_D(1)`.

## 6. The cost check

Write `γ'_λ = gradeGranV2 λ`. The schedule facts, all proved in Lean:

| Label | Statement | Lean name |
|---|---|---|
| (R) | `γ'_{λ-1} + ⌈log₂ λ⌉ + 1 ≤ γ'_λ` | `gradeGranV2_step` |
| (M) | `γ'` is monotone | `gradeGranV2_mono` |
| (L) | `2^⌈βλ⌉ ≤ γ'_λ` | `two_pow_ceilBeta_le_gradeGranV2` |
| (U) | `γ'_λ ≤ 1201 · 2^⌈βλ⌉` | `gradeGranV2_le_real`, via `λ(⌈log₂ λ⌉ + 2) ≤ 3λ² ≤ 1200 · 2^{λ/5}` |
| (O) | `⌈log₂(γ'_λ + 1)⌉ ≤ ⌈βλ⌉ + 11` | `clog_gradeGranV2_le` |
| (C) | `γ'_λ + 1 ≤ 2^{λ-1}` for `λ ≥ 7` | `gradeGranV2_cap`, with `γ'_{λ+1} ≤ 2γ'_λ` for `λ ≥ 2` |

### Lemma 4.1' (grade `λ ≥ 7`, portion `D`, `2^{λ-1} < b - a ≤ 2^λ`)

1. **Partition.** `dyadic_cover` gives `j ≤ 2λ` grade chains of grades `g < λ`, with `γ'_g`-canonical maps.

2. **Reset.** Reset each map to `G = γ'_{λ-1}` with `GranularizeSpec`. This is legal by (M): a
   `γ'_g`-granular map is `G`-semigranular.
   * The chord counts are `Kᵢ ≤ c(4)(2^g + 1)/(γ'_g + 1) ≤ 2c(4) 2^{g - ⌈βg⌉}` by (L).
   * Cost: `Σ Kᵢ(⌈log Kᵢ⌉ + 1) ≤ 2c(4)(λ+2) Σ_{k<λ} 2^{k-⌈βk⌉} ≤ 20c(4)(λ+2) 2^{(4/5)λ}`, by
     `resetCost_le`.
   * This is dominated by `λ²⌈log₂ λ⌉2^{(74/75)λ}`.
   * Note that the existing `lemma41_assembly` charges the reset linearly. The log factor comes from
     `GranularizeSpec`'s `K log K`, independently of D1, so a log-weighted `resetCost_le` is needed (§7).

3. **Merge tree.**
   * It has `L = ⌈log₂ j⌉ ≤ 1 + ⌈log₂ λ⌉` levels (`clog_le_one_add_clog`).
   * Level `ℓ` merges inputs with `γ₀ ≤ G + ℓ - 1` to the target `G + ℓ`.
   * The last level targets `γ'_λ ≥ G + L`, by (R).
   * Oracle availability: `γ₀ + 1 ≤ γ'_λ < 2^{λ-1} ≤ cap`, by (C), since the grades `< λ` are processed.

4. **One merge**, with `m` vertices and `γ = γ₀ + 1 ≤ γ'_λ`:
   * `Kᵢ ≤ c(4)(mᵢ+1)/(G+1)` and `G ≥ 2^{βλ}/2`, so `K₁ + K₂ + 1 ≤ 4c(4)(m/2^{βλ} + 1)`.
   * `⌈log₂ γ⌉ ≤ ⌈βλ⌉ + 11` by (O).
   * `H(γ) = γ'_{⌈log₂ γ⌉} ≤ 1201 · 2^{⌈β(⌈βλ⌉+11)⌉} ≤ 1201 · 2^4 · 2^{β²λ}`, by (U), (M) and
     `⌈β(βλ + 12)⌉ ≤ β²λ + 3.4`.
   * `F(γ) ≤ κ(βλ + 13) (1201 · 2^4 · 1202² · 2^2)^{1/3} 2^{β²λ/3 + 2βλ/3} + κ`.
   * `G(γ) ≤ κ(βλ + 13)`.

   So one merge costs at most `C₀ · mergeCostFull λ m` for an explicit `C₀`. `mergeTreeFull_le` and
   `lemma41_assembly` then give `C₁ λ²(⌈log₂ λ⌉ + 1) 2^{(74/75)λ}`. **Lemma 4.1's bound holds up to a
   constant.**

### Up phase

At grade `λ ≥ 7` there are `2^{p-λ}` chains, each paying Lemma 4.1' plus Lemma 3.6 preprocessing
`m log m/γ'_λ ≤ lemma36PrepBound λ` (by (L)). Grades `< 7` use brute force (`BruteSpec`, any γ), a
constant per chain, which is `c₀` in `upGradeCost`. `upGradeCost_le_slack` and `upPhaseCost_le` apply
unchanged: **the up phase is linear.**

### Down phase (Lemma 4.2')

**Invariant at parameter `λ`.** The current map of a grade-`l` chain is γ-granular and conformal, with
`2^⌈βλ⌉ ≤ γ ≤ 2^{⌈βλ⌉+11}`. The up phase establishes it at `λ = l = p`, by (L) and (U).

**One step.**
* Arcs have at most `2^μ` edges, where `μ = ⌈βλ⌉ + 11`.
* The pieces get `γ'_{≤μ}`-canonical maps from Lemma 4.1'.
* `≤ k₀ = 8` sequential merges per `R*` (≤ 5 arcs, ≤ 4 tilted chord edges) raise the granularity by at
  most `8`.
* Extract, then granularize to `γ₁ = γ'_μ + 8`.
* Since `2^⌈βμ⌉ ≤ γ₁ ≤ 1201 · 2^⌈βμ⌉ + 8 ≤ 2^{⌈βμ⌉+11}`, the invariant holds at `λ₁ = ⌈βλ⌉ + 11`.

**Step cost.**
* The region count is `≤ 2c(4) 2^l / 2^{⌈βλ⌉}`.
* Per region, the cost is `≤ const · μ²⌈log μ⌉ 2^{(74/75)μ}`, with `2^{(74/75)μ} ≤ 2^{12 · 74/75} 2^{(74/75)⌈βλ⌉}`.
* Total: `≤ a' 2^l downOverhead λ` (the `downStep_cost_le` computation with `μ` shifted by 11).

**Recurrence.** `T λ ≤ a' 2^l downOverhead λ + T(⌈βλ⌉ + 11)` for `λ ≥ Λ ≥ 16`: here `⌈λ/5⌉ + 11 < λ`
holds for every `λ ≥ 15`. The base case is `T λ ≤ b 2^l` for `λ < Λ`, because regions have bounded size.
The proofs of `le_sum`, `le_linear` and `paper_form` go through unchanged in substance: they use only
`index < λ` and `1 ≤ index ≤ λ - 1`. **The down phase is linear; Theorem 4.3 holds.**

## 7. Downstream changes

1. **`Core/SpecKernels.lean`.** Add `bSweep = 24` and `sweepBands`. Extend `fuseBands`, `mergeBands` and
   `l41Bands` by `bSweep`, or adopt `fuseBandsV2` and `mergeBandsV2`.
2. **`Core/SpecMerge.lean`.**
   * Replace `FuseSpec` by `FuseSpecV2` and `MergeSpec` by `MergeSpecV2`.
   * Add `SweepSpecV2`, `glueChords`, `SharedGeneric`, `HeightsIn` and `fuseLoss`.
   * Drop `fuseCap`.
   * Put `FusionWeightSpec` and `FusionDegSpec` here or in `SpecFacts` as WP-D math obligations.
   * `RestoreSpec` and `GranularizeSpec` are unchanged.
3. **`Core/SpecPhases.lean`.**
   * `gradeGran → gradeGranV2` in `GradeRaw`/`gradeCtx`.
   * `topGran → topGranV2` in `UpPhaseSpec`/`DownPhaseSpec`.
   * `cutGran → cutGranV2` in `ShootCutSpec`: `h(γ)` becomes `gradeGranV2 ⌈log₂ γ⌉ ≤ 1201 · 2^{⌈β⌈log₂ γ⌉⌉}`.
   * `Lemma41Spec`: output `gradeGranV2 λ`, precondition `7 ≤ λ`, bands `∪ {bSweep}`.
   * `phaseBands := Icc 1 24` and `outBands := range 25`. The proof of `core_of_phases` should replay
     unchanged.
   * The table of `⌈i/5⌉` in `SetupAt` is still what the machine needs, plus `⌈log₂ i⌉` to evaluate
     `γ'_λ`. Either add a `clog` table to `SetupAt` (WP-L), or let WP-J compute it in `O(log λ)`.
4. **`Cost/DownPhase.lean`.**
   * `DownRecurrence.step`: `T (ceilBeta lam + 11)`, with `two_le` becoming `16 ≤ Λ`.
   * `downStep_cost_le`: `μ = ceilBeta λ + 11`; the constant is multiplied by `2^{12}`.
   * `le_sum`, `le_linear`, `paper_form`, `total_linear`: re-proved with the shifted index.
5. **`Cost/Oracle.lean`.** `oracle_chain_cost_le` takes the hypothesis `μ ≤ ceilBeta λ + 11` and
   `γ = γ'_μ`, and gets a larger explicit constant in place of `4`.
6. **`Cost/UpPhase.lean`.** No statement changes. `lemma41_assembly` is instantiated through the bridge
   lemmas (L), (U), (O) and (C). The one required addition is a log-weighted `resetCost_le` (see §6,
   Lemma 4.1' step 2), which is needed with or without D1.
7. **`Cost/Grades.lean`, `Cost/Analytic.lean`.** Unchanged.
8. **`design-chazelle-core.md` §9.6.** Record this decision. D1 is resolved by option 2 with `c₀ = 1`;
   D2 and D3 by `FuseSpecV2` and `SweepSpecV2`; D4 by `FusionDegSpec` (still open).

## 8. Verified in Lean, open obligations, risks

### Proved (`SpecMergeV2.lean`)

* Arc combinatorics:
  * `Model.isCut_mono`
  * `Model.arcWt_mono`
  * `sideInArc_split`
  * `Model.arcWt_le_split` (`arcWt a b ≤ arcWt a g + arcWt g b + 1`)
  * `Model.arcWt_le_split_vertex` (no `+1` at a vertex key)
  * `Model.keyEdges_*`
* Fusion and glue chords:
  * `fusion_empty`
  * `capChords_subsingleton`
  * `topChords_subset_chords`
  * `glueChords_finite`
* Schedule arithmetic:
  * `ceilBeta_mono`
  * `ceilBeta_succ_le`
  * `clog_succ_le`
  * `gradeGranV2_step`
  * `gradeGranV2_mono`
  * `two_pow_ceilBeta_le_gradeGranV2`
  * `gradeGranV2_succ_le_two_mul`
  * `gradeGranV2_cap`
  * `gradeGranV2_le_real`
  * `clog_gradeGranV2_le`

### Open (precise statements in the file)

* **O1 `FusionWeightSpec`.** The main missing library lemma is a *walk embedding*. For a position of `Wᵢ`
  that is not a glue point, it gives the corresponding position of `W`: order-preserving on stretches,
  counted edges to counted edges, and preserving `SideAttach` of chords that coincide near the point.
  With it, §2.4 is `CutStructureSpec` (3) plus `arcWt_mono` and `arcWt_le_split_vertex`.
* **O2 `FusionDegSpec`.** The §4 sketch needs Lemma 2.2's arcs-in-walk-order around a region, plus the
  wall-gap argument.
* **O3 `SweepSpecV2`.** Its correctness is the paper's invariants (A) and (B) (pp. 504–507). The library
  support is `augChord_subset_or_region_left`/`_right` for (B) and `middle_piece_*`.
* **O4 `FuseSpecV2` and `MergeSpecV2`.** These are compositions of the sweep, `BuildNF` (with a
  dedup-sort), `RestoreSpec` and `GranularizeSpec`.
* **O5 (WP-M).** Down-phase junctions must satisfy `SharedGeneric`: junction vertices at `a'ᵢ`/`b'ᵢ`,
  with brute force for tiny regions. Otherwise, prove a `γ + 2` variant under "no two consecutive
  horizontal edges", as sketched in §3.4.

### Risks

* **R1.** The sweep (O3) is the hardest proof of the merging layer. Nothing in this revision makes it
  easier; it only isolates it.
* **R2.** Host curves with ties (§3.4). The exact tie cases have been analysed only by hand.
* **R3.** Top ties. With `top(C₁).y = top(C₂).y`, an `S₂` chord at exactly the top height may meet the
  slit of `C`. This is excluded for chains of `Q`, and must be checked for hosts together with finding
  F7 (`topIdx` via `Nat.find`).
* **R4.** The cap chord is at the height of `near`, a *host* vertex. For `onEdge` host points this is a
  `Q`-vertex height, as required by `HeightsIn`. WP-M must also supply the height index to the sweep.

## 9. The sweep: event interface for the RAM (WP-D, round 15)

This section fixes the interface between the mathematics of the sweep (`Chazelle/Core/Sweep*.lean`)
and its RAM (`SweepSpec`, band `bSweep`). It is written for side `i = 0`: the queries are walk
positions of the model of `C₁`, located in the regions of `S₂`. Side `i = 1` is the mirror
(`…L` theorems: swap `C₁ ↔ C₂`, `S₁ ↔ S₂`, left ↔ right stretch).

Notation:
* `M = chainModel J.whole` (walk size `n`), `M₁ = chainModel J.left`, `M₂ = chainModel J.right`.
* `F = F₂plus J S₂ = J.fusion ∅ S₂ ∪ topChords₂`.
* Offsets are taken in the walk of `M` from `g = 6 + tpos J.whole J.m₁`, the copy of the shared
  vertex `v` on the `C₂` side: `off n g x`.
* The right stretch is `(0, L)` with `L = rL1 + rL2`. The sweep walks the `C₁` part `(L, n)`.
  The left stretch starts at the offset `lOff = dOf n g gL` (`gL = 6 + tpos J.whole (J.m₁ + 2 J.m₂)`,
  `SweepMachine20`): `lOff = L` when the shared vertex `v` is not the top of `C` (`VNotTop`, then
  `L + llen = n`). When `v` is the top of `C` (then also of `C₁` and `C₂`), the box block of `C`
  (7 edges, from walk vertex `2m + 6`) lies between the stretches: after the left stretch if
  `tpos J.whole J.m₁ = 0` (`lOff = L`, `lOff + llen = n - 7`), before it if
  `tpos J.whole J.m₁ + 2 m₂ = 2m` (`lOff = L + 7`). In both cases it agrees with the box block of
  `M₁` (`box_agree`, from walk vertex `2m₁ + 6`).
* `N₁`, `N₂` are the normal forms of `S₁` (in `M₁`) and `S₂` (in `M₂`).

### 9.1 Coordinates

| Object | Where it lives | Map |
|---|---|---|
| query `q` | walk position of `M₁` | `corrL` (left `Corr`, base `6 + tpos J.whole (J.m₁ + 2 J.m₂)`, `lL1`, `lδ`, `lL2`) gives its position in `M`, hence its offset; queries in the box gap (`lδ > 0`) are **box-gap queries** (§9.5) |
| hit of a shot in `M₁` | walk position of `M₁` (shooter output) | `arrivalPos` (§9.6) normalises it, then `corrL` |
| positions of the stretch | offset `d < L` of `M` | `corrR` (right `Corr`: `dq (rL1) (rδ) d` from `6 + tpos J.right 0`) gives the position in `M₂` |
| box block of `M` (`v` the top of `C` only) | offset `2m - tpos J.whole J.m₁ + d` (`d < 7`, `off_box_pos`) | `box_agree`: position `(2m₁ + 6 + d) mod n₁` of `M₁` (hits there: `attach_box_of_arrival`, `genuine_of_attach_box`, `cut_of_genuine_box`); queries there are box-block queries, answered like box-gap queries |
| left stretch | offset `lOff + d` (`off_left_gen`; `lOff = L` unless the box block precedes it) | `corrL`; hits: `cut_of_genuine_gen`; the split vertex (`d = lL1`, case G): `attach_split_of_arrival`, `genuine_of_split` |
| output records | positions of `M` | `wholePos` (inverse of `corrL`/`corrR`/`box_agree`, index arithmetic on `tpos`); the record and `SeesInWhole`: `SweepMachine21` (`RecordData`, `seesInWhole_of_label`, `…_of_genuine`, `…_above`, `…_two_positions`, `seesInWhole_notFree`) |

### 9.2 Precomputed stops (sorted with the queries, by offset)

* **Wall pieces** (brackets, design §10.t): for every chord of `N₂` with an endpoint `b` on a box
  wall of `M₂` (the same point is a walk position of `M₁`), the piece from `b` is found by a shot
  from `b` in `M₁` at the arcs of the region of `N₁` located at `b`. The subarc is split at the
  key of `b` (E2). This gives two stops: `open` at the smaller offset and `close` at the larger;
  brackets nest (non-crossing).
* **Shared chords**: for `σ = ±1`, the first hits from `v` in `M₁` and `M₂` are computed as a query
  at `v` in each model (§9.5, `leave_cases`). If the `M₁` hit is strictly earlier, its
  arrival position is a stop of kind `shared(σ)`.
* **Start**: the first position of the `C₁` part is the offset `L` (a copy of `v`: the base of the
  left stretch, or, when the box block precedes it, the end of the tour of `C`; the two shared
  chords then end on the box walls and are brackets enclosing the regions above `v`). The
  initial label is `λ₀ =` the region of the arc of `N₂` ending at the `M₂` position
  `(6 + tpos J.right 0 + dq rL1 rδ (L-1) + 1) mod n₂` (`initial_label`, when `L` is not a cut;
  otherwise the start is processed as an event at `L`).

### 9.3 Windows and detection (gap S3)

The loop visits the arcs of `N₁` in sequence order (`seq`, cyclically from the arc containing
`v`'s key in `M₁`). The arc currently visited is the **window**; its region is `R₁`. At each window,
and after each event that changes `λ`, the RAM shoots, for each candidate origin `a`, in `M₁` at
**every** arc of `R₁` (list-min of the shooter over the arcs of the region record):

* the two endpoints of every exit chord of `λ` (chord list of the region record of `N₂`), skipping
  endpoints above `top₁`, on box walls (wall pieces are stops), on `slit₁`, and `v` itself;
* `top₂` (always, as the origin of the top chords).

Each hit `w` is normalised to its arrival position `(p, t)` (`arrivalPos`) and **accepted** by the S3
rule (`SweepDetect2`):

| Case at `(p, t)` | Test | Lemmas |
|---|---|---|
| a chord `e` of `N₁` attached at `(p, t)` runs along the arriving ray | `a ∈ e` (abscissa test) | `genuine_of_chord`, `mem_chord_of_genuine` |
| key not a cut of `S₁` (inside the window arc) | accept | `genuine_of_arc`, `firstHit_arcs_of_genuine` |
| cut, `t > 0`, no chord along the ray | impossible | `not_cut_of_edge` |
| cut, `t = 0` (then `p ≥ 1`) | `turnNext`: shot at the arcs of the region of the arc beginning at `p`; `turnPrev`: at the region of the arc ending at `p` (the window) | `genuine_of_after`, `genuine_of_before`, `vertex_cases_of_genuine` |

An accepted hit is the attachment of the fused piece from `a` (`Genuine`, `genuine_iff`). It is an
event candidate if it is before the other endpoint of its chord of `S₂` (abscissa test) and after
the current position. The next event is the minimum offset among the accepted candidates, the next
stop, and the end of the window. Correctness: `next_event_detected` (the next stretch-anchored cut
carries a chord of `Cand λ`) and `first_candidate`.

### 9.4 Events and the label (the approved loop invariant)

The state is `(o, λ, stack)`, where `o` is the offset of the last processed key.

**Invariant:** if the stack is empty, `Valid J S₂ G λ` holds for the region `G` faced just after `o`
(`valid_between` propagates it up to the next cut). If the stack is non-empty, every position up to
the next stop lies inside the outermost open bracket, and the bottom of the stack is valid just
before that bracket.

| Event at `K` | New state | Lemmas |
|---|---|---|
| fused chord `e ⊆ c ∈ S₂`, unique at `K`, leaving `K` in direction `dir` | `λ := up(c)` if `dir = -1`, else `dn(c)` (chord record of `N₂`) | `after_side`, `valid_of_vlabel` |
| tie at `K` (vertex) | the chord bounding the region after `K`, by the edge direction at `K` | `after_side_tie`, `label_faced_tie` |
| top or shared chord, other attachment in the stretch at offset `d` | `λ :=` the region faced in `M₂` at `corrR d`, on the side given by `FacedSide` (Locate in `N₂`, then the adjacent arc in `seq` if the key is a cut) | `rlabel_of_faced`, `valid_of_rlabel` |
| tie whose two chords both leave the stretch | `λ` unchanged | `valid_of_tieOut`, `shared_tie_partner` |
| `open` stop | push `λ` | `label_free_in_bracket` |
| `close` stop | pop, unless `K` also carries a stretch-anchored chord (then the rule of that chord) | `bracket_transparent`, `composite_transparent` |
| end of window | next window (no change of `λ`) | — |

### 9.5 Queries

| Query | Answer | Lemmas |
|---|---|---|
| at `v` | the shared chord in its direction (precomputed, §9.2), no shot in `M₂` | E2 rule |
| above `top₂` | `M₁` only | `whole_of_genuine_above` |
| in the box gap | both models separately | `answer_two_positions`, `leave_cases` |
| general | `M₁`: `leave_cases` (a chord end, or a shot at the region of the arc around the key, beginning at it, or ending at it); `M₂`: the label of the region of `F` the ray starts in (`λ` after or before `K` when the query sits on an event key, by `leave_cases` in `M`), or the far end of the chord of `S₂` along the ray | `answer_of_label_gen`, `whole_of_genuine`, `genuine_along_chord`, `genuine_of_chord` |

The result is `min` of the two parameters. The output record is `(h, lp, rp)` in `M`: `lp`/`rp` from
`wholePos` of the query and of the hit, `h` the height index of the query.

### 9.6 RAM primitives

All geometric tests go through `SignKernelSpec`. Each primitive is a statement with a `Meets`
contract whose postcondition is the mathematical function below. `C` is a chain given by a
descriptor, positions are `WPos` of `chainModel C`, `n = (chainModel C).W.n`.

1. `arrivalPos` (walk position `x`, direction `σ`) → `(p, h)` with `Arrival (chainModel C).W
   (pos x) σ p (param ⟨p, h⟩)` and `ProperPos`, or a flag "none" if no such position exists. On
   the tour of the chain a non-vertex point has two positions with the same height code (the two
   sides); at a vertex, test the sectors of its positions.
2. `turnNext`, `turnPrev` (vertex position `(p, 0)`, `σ`) → the signs of
   `sideCross (W.vtx (p+1) - W.vtx p) (σ, 0)` and `sideCross (σ, 0) (W.vtx (p-1) - W.vtx p)`.
3. `leftSec` (position, `σ`) → `sideLeft W p t (rayPt (pos) σ 1)` (the direction points into the left
   sector; the query precondition, and `leave_cases`).
4. `absLt` (two positions of possibly different models at one height) → `x₁ < x₂`
   (the `a ∈ e` test, the before-the-endpoint test, and ordering hits along a ray).
5. `corrL`, `corrR`, `wholePos`, `boxTwin` (a box position of `M₁` to the same point in `M₂`):
   index arithmetic on `tpos`, `topIdx`, `sideBeta`, with the `Corr` facts (`sidePt_eq`,
   `attach_iff`, `faces_iff`) as postconditions.
6. `offCmp` (two positions of `M`) → the order of their offsets from `g` (a key comparison with
   `WalkKey.keyCmp` after rotation).
7. Region and arc navigation in a normal form: the region of an arc, the previous and next arc in
   `seq`, the arcs and exit chords of a region, `up`/`dn` of a chord, `lpos`/`rpos` of a chord.

### 9.7 Plan

1. The **abstract machine** (`SweepMachine*.lean`): the state, one step lemma per row of §9.4 and
   §9.5 stated with the primitives' mathematical outputs as hypotheses, and the walk induction
   giving `SeesInWhole` for every query. Side 1 by the mirror script.
2. The **RAM primitives** (§9.6).
3. The **RAM loop** refining the machine step by step, the cost, and `SweepSpec` (with
   `ChainTopStrict ↔ TopStrict` by `Iff.rfl`).

### 9.8 The RAM loop (round 19 design, `SweepRam*.lean`)

The program `mk sh` of `SweepSpec` runs, for the side `i = rd 7` (side `1`: the same code on the
exchanged descriptors, proofs by the mirror of §9.1–9.7), four stages. Every array is fresh
(above the allocator on entry).

**Stage 0 (bases).** `junConst` (both correspondences), `n, n₁, n₂`, `lOff`, the box-agreement
flag (`v` = top of `C`), the heights of `top₁`, `top₂`, `v`.

**Stage 1 (queries).** For each query `q` (a position `x` of `M₁`): its class and its position in
`M` (`corrL⁻¹`, `box_agree`): **stretch queries** (a position of the `C₁` part of `M`, offset
`lOff + d` or `2m - τ + d`), **gap queries** (the box gap of the left correspondence and the box
block of `M₁` when `v` is not the top of `C`; answered by two positions, `boxTwin`). The stretch
queries are sorted by offset (`SortRam`, comparator `offCmp`).

**Stage 2 (stops).** The chords of `F` known without detection (`StopChord`): the shared chords
(first hits from `v` in both models, §9.2) and the wall pieces (for every chord of `N₂` with an
end `b` on a box wall: `Locate` of `b` in `N₁`, list-min shot from `b` at the arcs of its region,
split at the key of `b`), each with its two attachments in `M` (arrival positions, `wholePos`).
Sorted by the offset of their `C₁`-part attachments.

**Stage 3 (the sweep, producing the event log).** State: the window place `j` in `seq` of `N₁`
(from the arc of the start), the last event key `K₀` (a position of `M`), the **phase** at `K₀`
(`0`: every chord at `K₀` processed; `1`: at a tie vertex, the first chord in the walk's rotation
order processed), the label `λ` (a region of `N₂`), the bracket stack, the stop pointer.
One iteration:
1. window arc `w = seq[j]`, its region `R₁` and end `E` (in `M`);
2. **candidates**: for every exit chord `c` of `λ` (region record of `N₂`) and each of its ends
   `a` (`lend` with `σ = 1`, `rend` with `σ = -1`), skipping ends on the box or slit of `M₂`, above
   `top₁`, or at `v`; and `top₂` with `σ = ±1`: list-min shot from `a` at the arcs of `R₁`,
   `arrivalPos`, the S3 acceptance rule (`Accept`, M5), then the position in `M` (`corrL`, the
   split vertex `attach_split_of_arrival`, the box block `attach_box_of_arrival`), kept if it is
   after `K₀` (or at `K₀` in phase `1`, second in rotation order), not after `E`, and before the
   far end of `c` (`absCmp`); the minimum by `offCmp`;
3. the next stop; `K` = the minimum of the candidates, the stop and `E`;
4. if `K = E` without a chord: `j := j + 1`. Otherwise **process `K`**: the chords found at `K`
   (at most two; at a vertex in rotation order, `afterOK_tie`), the rule table §9.4 with phases:
   a chord `e` leaving `K` in the direction `dir` gets `λ := L(e, -dir)` (fused: `up`/`dn` of its
   chord `c` for the shot direction `σ = -dir`, `afterOK_piece`; top/shared: the region faced in
   `M₂`, `sideLabel_faced`; ties leaving the stretch: unchanged, `valid_split_tie`), stops push/pop
   (`label_free_in_bracket`, `dir_opposite`); append the log entry `(K, λ_before, λ_after)`.

The loop invariant (stack empty): `AfterOK J S₂ K₀ λ` in phase `0`, `SideLabel J S₂ e (-dir) λ`
for the processed chord `e` in phase `1`; with a nonempty stack, `K₀` inside the outermost open
bracket and the bottom of the stack valid before it. New abstract lemmas: detection in phase `1`
(the second chord of a tie is a candidate of the middle label or known), the chords at a vertex
key are the ones found (`same_parent`), window ends, termination at offset `n`.

**Stage 4 (answers).** **Log property** `LogOK`: the entries are sorted by offset, and every
non-cut position of the `C₁` part strictly between two consecutive entries faces a region whose
labels are all the `λ_after` of the first (or which is inside a bracket, no label). A single pass
over the sorted stretch queries with a pointer into the log gives each query its `λ_before`/`λ_after`;
the answer lemmas of `SweepMachine21` (`seesInWhole_of_label`, `…_of_genuine`, `…_above`,
`…_two_positions`, `seesInWhole_notFree`) with `leave_region` (after/before/along a chord) give
`SeesInWhole`. Gap queries: two positions.

**Cost.** Per iteration `O(D²)` shots (`≤ 2D` origins, `≤ D` arcs per region, the acceptance rule
at most one extra list-min shot), `O(K₁)` windows, `O(K₂)` events and stops: `κ D = O(D²)`.

### 9.9 Stage contracts (round 19, `SweepRam*.lean`, `ShotList*.lean`)

These are the interfaces between the stages of §9.8, fixed so that stages can be written
independently. Registers `sw i = 240000 + i` (band `bSweep`). Every stage keeps `sw 0 … 19`
(the inputs of `SweepSpec`) and the registers of the earlier stages it does not list as outputs,
writes only its own register range, the bands `kernelBands ∪ oracleBands` (scratch), and fresh
memory at the allocator (arrays below the allocator on entry are never changed). Every stage has
the frame `Frame (sweepBands ∪ oracleBands)`, and additionally keeps the registers named below.
All stages are written **tie-agnostic** (no use of `ChainTopStrict`/`TopStrict` in the RAM
code; positions are compared by `offCmp` and `WalkKey` keys, a tie is two chords at one key found
by two candidate shots, processed in rotation order with the phase bit of §9.8). Only the
abstract lemmas quoted in the postconditions of stages 3 and 4 carry `TopStrict`; if F2 (general
ties at the top) is adopted, only those lemmas change.

| Registers | Stage |
|---|---|
| `sw 0 … 19` | inputs (read-only) |
| `sw 20 … 99` | stage 0 (`St0`, `SweepRamStage0`) |
| `sw 100 … 199` | stage 1 |
| `sw 200 … 299` | stage 2 |
| `sw 300 … 599` | stage 3 |
| `sw 600 … 699` | stage 4 |
| `sw 1000 … 1299` | the shot wrapper block of stages 2 and 3 (`R = sw 1000`) |
| `sw 1300 … 1599` | a second wrapper block (stage 4, or nested acceptance shots) |

**The shot wrapper** (`ShotList.lean`, `ShotListMain.lean`, shared with the restoration work package, WP-E).
`shotList sh R` for a register block `R … R + 299` with `RegsOK R` (e.g. `R = sw 1000`):

* inputs: `R` model descriptor `D` (`nmem D = 0`, a chain descriptor at `D + 1`), `R+1`/`R+2`
  the base `AB` and count `K` of a list of arcs (`arcAt m AB j`, 4 words each: two `WPos`, below
  the allocator), `R+3 … R+5` the origin (`OriginIn`), `R+6` the direction code, `R+7` the weight
  bound `γ`, `R+8` the oracle context, `R+9 ≤ 3` the number of holes and `R+10 … R+15` the holes
  (pairs of walk vertices `(x, y)`, `x ≠ y`, open key intervals removed from the arcs);
* `ShotPre X Ok R`: every arc `PieceOK` with weight `≤ γ`, the origin as in `ShooterOK`, and
  `Avoid`: every point of an arc equal to the origin lies in a hole;
* `ShotPost R`: `R+20 ≤ 1`; for the set `A` with `loSet ⊆ A ⊆ hiSet` (the arcs minus the closed
  holes ⊆ `A` ⊆ the arcs): `R+20 = 1` iff the ray hits `A`, and then `R+21, R+22` is a
  `ProperPos` walk position of the first hit (edge `< M.W.n`);
* cost `shotCost (F γ) K = (K + 1) (16 F γ + 500000)`, frame `insert (bandOf R) oracleBands`;
* theorem `ShotList.shotList_meets (hsh : ShooterOK sh Bs F X Ok) …` (since amendment G9
  `ShooterOK` bounds the edge of a hit, `rd c' bShoot 11 < M.W.n`).

**Stage 0** (done, `SweepRamStage0.initS_exec`): `St0 P c₀ c H J`, cost `≤ 220`, frame
`{bSweep, bLocate}`: constants `sw 90 … 93`, side descriptors `sw 20, 21`, normal forms
`sw 23, 24`, the correspondence constants `sw 40 … 49`, walk lengths `sw 33 … 35`, model
descriptors of the query and label models `sw 30, 31` (12 fresh words).

**Stage 1 (queries)**, registers `sw 100 … 199`. Pre: `St0`, the query list `L` of `SweepSpec`.
Post: a fresh array at `sw 100` of `L.length` records of 6 words
`(j, cls, e, h, e', h')` sorted by `(cls, offset)`: `j` the index of the query in `L`, `cls = 0` a
stretch query with position `(e, h)` in `M` (the position of `corrL` / `box_agree`), `cls = 1` a
gap query with its two positions `(e, h)` in `M₁` and `(e', h')` in `M₂` (`boxTwin`). Stated as
`QueriesAt m A J L` (a `List.Perm` of the indices plus the per-record facts `corrL_pos`,
`boxTwin_pos`) and `SortedBy offCmp` on the stretch part. Cost `O((L + 1) log (L + 1))` (`SortRam`).

**Stage 2 (stops)**, registers `sw 200 … 299`. Pre: `St0`. Post: a fresh array at `sw 200` of
`S` stop records of 5 words `(kind, e, h, e', h')` sorted by the offset of `(e, h)`: `kind`
`0/1` bracket open/close, `2/3` shared chord `σ = ±1`, `4/5` top chord at `top₂` with
`σ = ±1` (F2, §9.10: kept only when its `M₁` hit, a shot at all arcs of `N₁`, is strictly before
its `M₂` hit, a wrapper shot at all arcs of `N₂` with holes at `top₂`); `(e, h)` the attachment
in the `C₁` part of `M`, `(e', h')` the other attachment (in `M`). Stated as
`StopsAt m A J N₁ N₂ Ss` with `Ss` the list of `StopChord J S₂` chords (`SweepMachine*`:
`IsStop`), complete and duplicate-free. Also outputs the **gap labels** `sw 210 = Vs`,
`sw 211 = Ve` (region indices of `N₂`, `Locate` at the first and last edge of the box block of
`M₂` in case G; both `= K₂`, "none", outside case G). Cost
`O((K₁ + K₂) · D · (F γ + D))`.

**Stage 3 (the event log)**, registers `sw 300 … 599`, wrapper block `sw 1000`. Pre: `St0`,
stage 2's `StopsAt` and gap labels `Vs = sw 210`, `Ve = sw 211`. Post: a fresh array at
`sw 300` of `E` log records of 5 words `(e, h, ph, λb, λa)` (key position in `M`, phase bit,
region indices of `N₂` before/after, the index value `K₂` meaning "no label": inside a bracket),
sorted by `(offset, ph)`, with `LogOK J S₂ Vs Ve log`. **Labels are triples** (F2, §9.10): the
recorded `λ` stands for the set `{λ, Vs, Ve}` (`Vs`, `Ve` constant per sweep), i.e. the label
facts below are the weakened ones, "every label of the region is `λ`, `Vs` or `Ve`":

* for consecutive entries `i, i+1`, every non-cut position `(p, t)` of the `C₁` part strictly
  between their offsets satisfies `NearLab3 J S₂ p t (region λa_i) Vs Ve`
  (`SweepRamLog.NearLab` with the weakened `LabOK`), or `λa_i` is "no label" and the position is
  inside a bracket (`nearLab_of_unlabelled`);
* at each entry, the regions faced just before/after the key have the label triples
  `(λb, Vs, Ve)`/`(λa, Vs, Ve)` (`beforeLab_next`, `nearLab_gap`), and the first entry is the
  start (`initial_label`).

Detection in stage 3 takes the candidate origins from the exit chords of all three regions
`λ`, `Vs`, `Ve` (at most `3D` chords, `6D` ends) and no longer shoots from `top₂` (the top chords
are stage-2 stops). Cost `O((K₁ + K₂ + 1) · D² · (F γ + D))`.

**Stage 4 (answers)**, registers `sw 600 … 699`, wrapper block `sw 1300`. Pre: `St0`, stage 1's
`QueriesAt`, stage 3's `LogOK`. Post: `sw 11` a fresh `ResultListAt` of `L.length` records with
`SeesInWhole` for every query (the postcondition of `SweepSpec`). A single merge pass of the sorted
stretch queries against the log; per query at most two wrapper shots (in `M₁` at the region of the
window arc, `leave_cases`; gap queries: one in each model) and the `M₂` answer from the label
triple: one wrapper shot at the arcs of `λ`, `Vs` and `Ve` together (list-min; the extra arcs
are harmless, §9.10 item 3; `answer_of_label_gen` with `hlab : ∀ V, RLabel G V → V = λ ∨ V = Vs ∨
V = Ve`). Pre also: stage 2's `Vs`, `Ve`. Cost `O((L + E + 1) · D · (F γ + D))`.

#### 9.9.1 The model-generic shot wrapper (`ShotListG*.lean`, WP-E)

`ShotListG.shotListG kc xc sh R` is `ShotList.shotList sh R` for **any** model with a descriptor
(chain models and the interior model of `Q`, finding E7-B). It uses the same registers, the same
`shInit`, `loadArc` and `stepArc`, the same arc and hole vocabulary (`arcAt`, `holeList`, `loSet`,
`hiSet`, `Avoid`, `PieceOK`, `levLeaves`) and the same postcondition `ShotList.ShotPost R`. There
are two differences:

* **The key comparison is a parameter.** The `offCmp` call of the cutting block (`offB`: `a < b`
  for two interior positions of one edge) becomes `kc a b d e`.
* **The abscissa comparison is a parameter.** The running minimum keeps only the hit position
  (`BestG`: `R+20` flag, `R+21`, `R+22` position; `R+24 … R+27` are no longer used). A new hit at
  `R+244`, `R+245` is compared with it by `xc` twice, in the direction `R+35` (replacing
  `absKey`/`absCmp`).

**Contracts.** They are relative to fixed `P`, `W`, `M` and a caller-chosen environment
`E : Config → Prop`.

* `Stable W R E`: `E` survives every `FrameR oracleBands (R+9 … R+299)` frame to a
  `WordsBounded` configuration. Such a frame changes only the oracle bands and the scratch of the
  block, memory at or above the allocator, and grows the allocator.
* `KCtx P W M R E c`: `E c`, `GoodEnv P`, `hostWords P.n ≤ W`, the facts on the descriptor at
  `R`, and the wrapper's constants.
  * Descriptor facts: `ModelDescAt c.nmem (c.nreg R) (Qof P) M` and `ModelDescWF`.
  * Constants: `R+30 = 0`, `R+31 = 1`, `R+34 = c.nreg R + 1`, the address of the chain
    descriptor for a chain model, as in the chain wrapper.
* `KeyG P W M R E kc Bk K`: for registers `a b d e` of the block, from any `WordsBounded` `c`
  with `KCtx`, `kc a b d e` runs in `≤ K` steps. The precondition asks, for both positions
  `(c a, c b)` and `(c d, c e)`, that it is `ProperPos`, has edge `< M.W.n` and has a positive
  height code. Afterwards `BitIs 50210 (key (a,b) < key (d,e))`, with `FrameB Bk`.
* `XG P W M R E Y xc Bx K`: the same shape. The precondition asks that both positions are
  `ProperPos` with edge `< M.W.n`, that their points have one height `y`, and that `Y y` holds.
  Afterwards `BitIs 50210 (x of (a,b) < x of (d,e))`, with `FrameB Bx`.
* `OpW Bk`, `OpW Bx`: every register written is in `oracleBands` and is not `ALLOC`. Memory is
  unchanged, since the frames are `FrameB`.

**Wrapper contract** (`ShotListGMain.shotListG_exec`).

* Hypotheses: `ShooterOK sh Bs F X Ok`, `Bs ⊆ oracleBands`, `X.CapLocal`, `RegsOK R`,
  `Stable W R E`, `KeyG … kc Bk K`, `OpW Bk`, `XG … xc Bx K`, `OpW Bx`.
* Precondition `ShotPreG X Ok R P W M E Y c`: the sweep's `ShotPre` with the chain-specific
  parts replaced.
  * `nmem D = 0` and the chain descriptor are replaced by `ModelDescAt … M` and `E c`.
  * `|y| < radius` is replaced by `Y (origin).2`.
  * The `HostRegular` and `2m+7 ≤ W` requirements are gone; they belong in `E` for a chain
    instance.
* Postcondition: `ShotPost R P c c'`, cost `shotCostG (F γ) K A = (A + 1) · 16 · (F γ + 2K + 1000)`,
  frame `Frame (insert (bandOf R) oracleBands)`.

**Instances.**

* Sweep: `kc a b d e := copies [(50200, R+34), (50201, a), …, (50205, R+30)]; offCmp`, with `E`
  the chain facts. Those facts are `ChainWF` and `ChainDescAt` at `c.nreg R + 1`, `HostRegular`
  and `2m+7 ≤ W`, all stable.
* Sweep, abscissa comparison: `xc` computes two `absKey` records into band-5 scratch and calls
  `absCmp`, with `Y y := |y| < C.radius`.
* Restoration (WP-E): `R` in band 8 (`R = 84000`), `E := TInv W c₀` (stable), and `kc = gKey`,
  `xc` dispatched on the model kind.

### 9.10 Ties at the top (F2, round 20): findings and plan

Removing `ChainTopStrict` touches the sweep in one essential place, lemma (K) (`label_right`,
`Corr.label_gen`): with a tie at the top of the label chain it is **false on side 1**, so the
label of a region must become a small set. Everything else is local.

**Where `TopStrict` enters.** `corr_right` (case G) needs `Corr.box`: a chord of `F₂⁺` at the
split vertex `u = top₂` whose other end is off the stretch. With ties, both top chords at `u`
can end at other top points of `C₂`. The other uses (`SweepChain` 883/940, `SweepLoop` 556,
`SweepTop` 276, `SweepMachine8/18/19/20`, `SweepRamTie`) are local facts about the top.

**Side 0 (labels from `S₂`, the stretch starts at vertex `0` of `C₂`).** (K) still holds. Let
`a = topIdx C₂ > 0`; vertex `a - 1` is strictly below `u` (least index). If the upper visit `L1`
of `u` is on the forward pass, the stretch positions before `L1` are indices `< a`, so they hold no
point at height `h = top₂.2`; take the top chord `e` at `u` on the side of the edge to `a - 1`,
i.e. in the sector between the slit and that edge, so that in `M₂` it is attached just before
the gap. If its far end `Y` lies on `C₂` (position `y > L1`), then in `M₂` the attachments of `e`
enclose the gap. By non-crossing (`no_cross_off`), every chord `c ∈ S₂` attached in the gap has
its other end between `L1` and `y`. So `e` separates every pair `d < L1 < d'` that such a `c`
separates. The backward case is the mirror image (the chord on the departure side, far end
before `L1`). This replaces `Corr.box` by a weaker axiom that holds with ties.

**Side 1 (labels from `S₁`, the stretch starts at `v` = the LAST vertex of `C₁`): (K) fails.**
Counterexample (heights; `C₁` indices `0 … 10`, `u = top₁` = index 2):
`(1.5,4) (1,6) u=(0,10) (-2,10) (-4,5) (-4,-2) (3,-2) (3,7) Z=(4,10) Z'=(5,10) v=(8,6)`, with `C₂`
from `v` going right and up to height 12 (so the top of `C` is on `C₂`: case G), and
`S₁ = {c}`, `c` the chord from `(6.5, 8)` on the edge `Z'v` to the right wall of the box.
* The upper visit of `u` is on the first pass (`L1 = 8`). `x` lies on the top edge `(-2,10)u`
  (offset in `(7, 8)`, before `L1`). `x''` lies on the top edge `ZZ'` (offset in `(18, 19)`,
  after `L1`, the second pass).
* In `M` both face the region above the roof. The only top chord at `u` is `[u, Z]`, with
  attachments `8` and `18`, both between them. The fusion pieces of `c` end on `C₂` or on the
  wall of `C`. The shared chords at `v` have attachments outside `(x, x'')`. So `x` and `x''`
  lie in one region of `F₁⁺`.
* In `M₁` the slit at `u` together with `c` separates them. So their labels differ.
* No choice of horizontal chords in `M` can separate `x` from `x''`, which are connected over
  `u`, so this cannot be repaired by enlarging `F₁⁺`.

**The general statement (K3)**, provable from the existing toolkit (transfer, `other_not_btw`,
non-crossing in `M₂`), for both sides: if two stretch positions face the same region of `F` and
their labels `V ≠ V'` differ, then the gap lies between them. In that case `V = Vs` (the region
of `S` faced just after `L1` in `M₂`, the first side of the slit) for the position before the
gap, and `V' = Ve` (faced just before `L1 + δ`) for the one after. Outside case G there is no
gap and (K) holds as before.

**Plan (uniform on both sides, so that the mirror stays script-generated).**
1. `Corr` without `box`. `label_gen3` gives (K3). `label_right3` instantiates it, with `Vs`,
   `Ve` from `Locate` at the two slit positions of `M₂`.
2. `Valid J S₂ G L := (∀ V, RLabel J S₂ G V → V = L ∨ V = Vs ∨ V = Ve) ∧ (unlabelled clause as
   before)`. The event lemmas (`label_of_vlabel`, `rlabel_of_faced`, `valid_*`) conclude the
   weakened form.
3. **Answers**: shoot at the arcs of `λ`, `Vs` and `Ve` (list-min). Extra arcs are harmless: the
   arcs of any region of `S₂` lie off the domain of `C₂` (`arcSet_subset_compl_dom`), so they are
   never hit before the first hit `T`, and at `T` the true hit is on the arcs of the true region.
   `answer_of_label_gen` takes `hlab : ∀ V, RLabel G V → V ∈ {lab, Vs, Ve}`.
4. **Detection**: candidates from the exit chords of `λ`, `Vs` and `Ve` (at most `3D` origins).
5. **Top chords blocked by `C₂`** (a top chord at `u` may end on `C₂`, so an `M₁` shot from
   `top₂` can report a false candidate): precompute, for `σ = ±1`, the first hits from `top₂` in
   `M₁` (at all arcs of `N₁`) and in `M₂` (at all arcs of `N₂`, holes at `u`, with the `ShotList`
   wrapper). A top chord is an event only if its `M₁` hit is strictly earlier, as for the shared
   chords (§9.2). This is stage 2, cost `O((K₁ + K₂) F γ)`.
6. The local uses: `v` at the top height of `C₂` gives `v = top₂` without `TopStrict` (`v` is
   vertex `0`). On side 1 the analogue fails (`v` is the last vertex of `C₁`), so `SweepLoop`
   556, `SweepMachine20` 78 and `SweepRamTie` need a new case (a tie at `v` on the top line of
   `C₁`) in their `L` versions. `SweepMachine20` (`v = top C` gives `top₁ = top₂ = v`) holds by
   least index on both sides. `tour_nbrs_below` becomes "the neighbour towards index `a - 1`
   is strictly below". `SweepTop`/`far_out_split`/`tie_unlabelled` gain the case "a top chord
   ends on the label chain" (it is then not an event on the swept part).

Estimate: 5–8k lines of new or changed abstract proofs on side 0, then the regenerated mirror
plus about 1k lines of hand-written side-1 cases. RAM impact: stage 2 gains the top-chord
stops, stage 3/4 take the label triple `(λ, Vs, Ve)` (`Vs`, `Ve` constant per sweep).
