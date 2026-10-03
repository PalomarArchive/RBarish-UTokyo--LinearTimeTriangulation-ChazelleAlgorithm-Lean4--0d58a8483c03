# Design of the visibility-map stage (Chazelle §§2–4) — reconstructed

This document was reconstructed after the fact from `Chazelle/Core/Spec*.lean` and the project
history; it is the design record of the core stage, kept up to date by the findings of §§9–10.
The Lean files are authoritative.  The faithfulness review of the specs (§8) is recorded in §9.

## 1. Top-level contract (`Core/SpecAssembly.lean`, proved)

```
CoreStageSpec  : ∃ s C K, ∀ P simple, ∀ W ≥ K(n+1), ∃ c' k,
                   Exec P W s initConfig c' k ∧ k ≤ C(n+1) ∧ c'.nreg ALLOC ≤ C(n+1) ∧
                   ∃ Q, ShearRel P Q ∧ Q.Simple ∧ TablesReady Q c'
FinalStageSpec : ∃ s C K, ∀ P Q simple, ShearRel P Q → ∀ W c, WordsBounded W c →
                   TablesReady Q c → c.nreg ALLOC + K(n+1) ≤ W →
                   ∃ c' k, Exec P W s c c' k ∧ k ≤ C(n+1) ∧ Q.Triangulates c'.output
ShearInvarianceSpec : a triangulation of shear ε P is a triangulation of P (and simplicity, n, … transfer)
linear_of_core : CoreStageSpec → FinalStageSpec → ShearInvarianceSpec → LinearTimeTriangulation   -- PROVED
```

The Solution will be `linear_of_core` applied to the three proofs. The program is
`compile (seq s₁ s₂) 0 ++ [halt]`.

## 2. D1 — symbolic perturbation by a shear (`Core/SpecBase.lean`)

Chazelle assumes distinct vertex heights (p. 488) and tilts internal edges symbolically (p. 519).
The project cannot assume general position, and W6 proved that without it the full map is not
conformal, so Lemma 3.3 fails. Decision: never perturb the input. All geometry of the core stage
is stated for `Q = shear ε P`, where `(x, y) ↦ (x, y + εx)` and `ε = epsOf P` is chosen by
`Classical.choose` among the good values (`GoodShear P ε`). Consequences:

* `Q` is a genuine simple polygon, so the whole Euclidean library (`Chain`, `Merge`, `Visibility`,
  `Mountain`, `Split`) applies to it unchanged.
* `Q` has pairwise distinct vertex heights (`DistinctHeights`).
* Q's height order equals P's `(y, x)`-lexicographic order (`YlexAgree`).
* Every comparison the algorithm makes is stable under decreasing ε (`StableAt`), so the machine can
  decide it exactly from P's coordinates with lexicographic sign formulas. This is WP-A. `det` is
  shear-invariant (`det_shearPt`).
* Points of `Q` that the algorithm handles are symbolic (`SymPt`): input vertices, and points of an
  input edge at a vertex height (`edgeXAt`).
* **Open:** `GoodShearExistsSpec` (good ε exist: finitely many bad values) and
  `ShearInvarianceSpec`. Both are small.

**Interaction with the final stage.** The final-stage programs read P's coordinates. Their tests
are `det` signs (shear-invariant) and ylex comparisons (P's ylex order is Q's height order), so
they compute on P exactly what they would compute on Q. Needed transfer lemmas:
* `IsMountain (subPoly Q l) ↔ IsMountain (subPoly P l)`;
* wedge tests agree;
* `Q.Triangulates T → P.Triangulates T` (this is `ShearInvarianceSpec`).

Q has distinct heights, so its vertex-chord table is empty, and `TablesReady Q` asks for the
trapezoid table plus an empty chord table.

## 3. D2 — disk models (`Model`, `chainModel`, `interiorModel` in SpecBase)

A `Model` packages three things: a domain `D` (open, connected), a closed boundary walk `W` (a
`Polygon` vertex list), and walk positions `WPos` with parameters and keys. There are two
instances:
* the chain model of `Chain/*`, using the box + slit domain and the corrected `sideWalk` of
  `Chain/Sides.lean`;
* the interior model of a simple polygon, with the domain `Q.filled \ Q.boundary`.

`ChordFamily`, `regions` (via `regionsIn` of the generic `ChordSystem`), `deg` and `IsCut` are
defined once for both models.

## 4. D3 — normal form (§2.4; `Core/SpecNF.lean`)

`NF` holds lists of four record types:
* `CRec`: chord records. Each has a height vertex `h` and the walk edges `lp`, `rp` carrying its
  endpoints, plus the regions `up` and `dn`.
* `ARec`: arc records. Each has the region it faces and two walk positions.
* `RRec`: region records. Each has its arcs, its exit chords and its weight.
* `DNode`: tree-decomposition nodes.

The arc sequence is sorted by key. Validity is `IsNF M Q N`: correspondence to Euclidean regions,
chord sides, arcs, regions, sequence. `IsCanonicalNF` adds γ-granularity, degree ≤ D and a
decomposition of depth `≤ D·⌈log₂(k+1)⌉ + 1`.

Host curves (`HostItem`, `Host`, `Host.poly`) describe the virtual polygons `R*` of the down phase:
runs of input vertices plus symbolic points.

## 5. D6 — RAM conventions (`Core/SpecRam.lean`)

* Register bands: procedure `b` uses registers `10000·b + i` (`bandReg`). Bands are 1 to 23,
  listed in `SpecKernels.lean` (`bSign` … `bCore`). Procedures are inlined by `seq`; there are no
  calls.
* `ALLOC` (register 9999) is a bump allocator for natural memory. It never exceeds C(n+1), so
  every stored natural (index, address or size) stays below the word bound.
* Output registers: `REG_TRAP`/`REG_TRAPLEN`/`REG_CHORD`/`REG_CHORDLEN` locate the output tables
  (`TrapTableAt`, `ChordTableAt`, `TablesReady`).
* Composition: `Frame bands c c' k` (only those bands and memory above the allocator change).
  `Meets s bands Pre Post` is the procedure-contract form, and `Meets.seq` composes contracts.
* Memory descriptors: `NFAt`, `NFWithin`, `HostAt`, `ChordDescAt`, `ModelDescAt`.

## 6. Work packages

Each package proves its `Spec` (a `Prop` in `Core/Spec*.lean`), and may assume the Specs of other
packages as hypotheses, so all packages can run in parallel.

| WP | Content | Spec(s) | Existing material |
|---|---|---|---|
| Shear | good shear exists; shear invariance; P↔Q transfer for the final-stage tests | `GoodShearExistsSpec`, `ShearInvarianceSpec` | a shear result from an earlier, separate attempt (proof idea only; no code reused) |
| A | sign kernels: the four exact tests on symbolic points of Q from P's coordinates | `SignKernelSpec` | `detInto`, ylex tests in `Final/RamPieceTri.lean` |
| B | geometric facts for good models | `TopIdxSpec`, `CutStructureSpec`, `ArcsPerRegionSpec`, `Lemma23Spec`, `FullDegSpec`, `BoxTransportSpec` | `Chain/{Sides,Arcs,ArcsVertex,Weight}`, `Merge/Conformal`; `FullDegSpec` uses distinct heights (Q) |
| C | normal form from a chord list (sort along the walk, parenthesis structure), double identification, tree decomposition | `BuildNFSpec`, `LocateSpec`, `DecompSpec` | none (needs a verified sort on the RAM) |
| D | fusion (Lemma 3.1) | `FuseSpec` (degree cap `4D+8`) | `Merge/{Union,Fusion,Augmented}` |
| E | restore conformality (Lemmas 2.4, 3.2–3.4) | `RestoreSpec` | `Merge/Conformal` (`lemma_3_3`, `lemma_3_4`) |
| F | granularity and merge (§3.3, Lemma 3.5) | `GranularizeSpec`, `MergeSpec` | `Merge/Granularity` (fixpoint version; single pass is wrong) |
| G | ray-shooter / arc-cutter oracles from up-phase data | `ShooterOK`, `CutterOK` (interfaces; package spec missing) | — |
| H | Lemma 3.6 per-chain structure | `OracleIface` (spec missing) | `Separator/*`, `Cost/Oracle` |
| I | clusters of a planar map stored in memory | `ClusterSpec` | `Separator/Clusters`, `exists_clusters_cube` |
| J | up phase: Lemma 4.1 and grade driver | bands `bL41`, `bUp` (spec missing) | `Cost/{Grades,UpPhase}` |
| K | brute-force maps for small grades | band `bBrute` (spec missing) | ray scan `Programs/RayScan` |
| L | setup: padding n to 2^p+1, log/power tables, core driver | bands `bSetup`, `bCore` (spec missing) | — |
| M | down phase (Lemma 4.2): transition to the interior model, down step, driver | bands `bTrans`, `bDown`, `bDownDrv` (spec missing) | `Cost/DownPhase` |
| N | output conversion to `TrapTable` / empty chord table | band `bOut` (spec missing) | `Final/Interface` |
| Final | `FinalStageSpec`: finish `Final/RamSplit` (init + composition), compute `diagList` from the tables, loop over pieces with `pieceTri_exec`, P↔Q transfer | `FinalStageSpec` | `Final/*`, `Split/*`, `Mountain/*` |

**Critical path:** (C) → (D, E, F) → (G, H, I) → (J) → (M) → (N) → assembly. The final stage and
the shear lemmas are off the critical path and nearly done.

## 7. Known pitfalls (found during the work)

* A single-pass greedy chord removal is wrong. Use the fixpoint/worklist version
  (`removable_of_removable_sdiff`).
* The fused chord count is ≤ 2(|S₁|+|S₂|)+2, not |S₁|+|S₂|+1, and fusion does not refine the
  overlay.
* Box half-chords are not covered by `fusion_mem_left`. The pairing of the two halves of a wrap
  chord is not formalized.
* At the topmost vertex of a chain there is no sector criterion for arc links.
* `omega` needs `have := Nat.two_pow_pos g` for goals with `2 ^ g`.
* Name clashes arise when two work packages define the same helper. Factor shared helpers into one module
  (as done for `Mountain/Lex.lean`).
* Replay must skip `_unsafe_rec` code-generation artefacts. `replay_nanoda.py` already does.

## 8. Review checklist for the specs (do this before implementing)

1. Does `TablesReady Q c` pin down `IsTrapTable Q T` exactly, and is the chord table empty
   because Q has distinct heights?
2. Is `GoodShear` satisfiable for every simple P (finitely many bad ε), and does `StableAt` cover
   every comparison the packages will make?
3. Does `IsNF` really determine the Euclidean submap (no vacuous clause)? Is `IsCanonicalNF`'s
   decomposition depth what Lemma 3.6 needs?
4. Are the degree caps consistent: `fuseCap D = 4D+8`, restore back to D = 4 under distinct
   heights (`FullDegSpec`)?
5. Write the missing specs for G, H, J, K, L, M, N in the same style, then check that `CoreStageSpec`
   follows from all package specs. Write that composition as a proved lemma, as was done for
   `linear_of_core`.

## 9. Spec review record

The §8 review was done in two passes. First the checklist was worked through and the missing
specs were written; then an independent reviewer who had not seen the specs being written
reviewed everything, read-only (`docs/spec-review-independent.md`). Dispositions:

### 9.1 Checklist (§8)

1. `TablesReady` pins down `IsTrapTable Q T` exactly: the records are in bijection with the
   regions. `IsVtxChordTable Q Cs` lists exactly the valid vertex-to-vertex chords, so with
   `DistinctHeights Q` it forces `Cs = []`. WP-N must prove this. **OK.**
2. `GoodShear` is satisfiable. `edgeX` is the line formula (`xAt`), so every test is the sign of a
   rational function of `ε`, which is eventually constant as `ε → 0⁺`. There are finitely many
   index triples. `StableAt` covers every test on symbolic points. Tests on walk keys must reduce
   to these (see F11). **OK, with F11 open.**
3. `IsNF` fixes `N.F` through the abstraction function, and no clause is vacuous. The empty
   submap was broken (F1) and is fixed. The depth `D⌈log₂(k+1)⌉+1` suffices for Lemma 3.6.
   **OK.**
4. Degree caps: `fuseCap D = 4D+8`, and restore returns to `D ≥ 4`. `FullDegSpec` gives `4` for
   chains of `Q` and for the interior. Host curves `R*` were not covered: `HostFullDegSpec` was
   added (R4/F13). **OK.**
5. The missing specs are in `Core/SpecPhases.lean`:
   * WP-L `SetupSpec`;
   * WP-J `UpPhaseSpec`, `Lemma41Spec`;
   * WP-M `DownPhaseSpec`;
   * WP-N `OutputSpec`;
   * WP-G `ShootCutSpec` over the grade table `gradeCtx`;
   * WP-H `OracleSpec`;
   * WP-K `BruteSpec`.

   The composition `core_of_phases : CorePhasesSpec → GoodShearExistsSpec →
   ShearInvarianceSpec → CoreStageSpec` is proved. **Done.**

The paper's merge cost (p. 518, `λ²(m/2^{βλ})2^{β²λ/3+2βλ/3}(2^{β²λ}+log m)`) is exactly
`K·f·g·(h + log m)`, with `f = λ·2^{…}` and `g = O(λ)`. So the `F·G·(H+log)` shape of
`RestoreSpec`/`MergeSpec` is faithful.

### 9.2 Independent review findings and fixes

| # | Severity | Finding | Disposition |
|---|---|---|---|
| F1 | BLOCKER | `IsArc ∅ U a a` held for every key (`sideInArc a a x ↔ x ≠ a`), so the empty submap had no NF | **Fixed**: the empty case pins `a = b = 0` (`SpecBase.lean`) |
| F2 | BLOCKER | the cutter demanded exact granularity `H γ` | **Fixed**: `∃ γ' ≤ H γ` (`CutterOK`) |
| F3/R3 | MAJOR | `NFWithin` did not bound the per-region list offsets, so it was not frame-safe | **Fixed**: `NFWithin` is now `Robust E m (NFAt · B N)` (`SpecRam.lean`) |
| F4 | MAJOR | the up phase could process no grades | **Fixed**: `n - 1 ≤ X.cap` is in the up post and the down pre |
| F5 | MAJOR | the fusion shoots from box and slit points, which are not `SymPt`s | **Fixed**: `Origin` (symbolic point or walk position) for the shooter; `QOrigin` (symbolic point or box point) for Lemma 3.6 queries |
| F6 | MAJOR | callers kept no registers across calls (bands chosen existentially or too wide) | **Fixed**: every package writes a fixed band set (`kernelBands`, `oracleBands`, `granBands`, `fuseBands`, `restoreBands`, `mergeBands`, `l41Bands`, `bruteBands`); oracles are assumed to satisfy `⊆ oracleBands`; `OracleIface.Valid` requires `bands ⊆ oracleBands ∪ {bOPrep}` |
| F7 | MAJOR | `TopIdxSpec` cannot be proved while `Chain.topIdx` uses `Classical.choose` | **Open**: change `topIdx` to `Nat.find` in `Chain/Basic.lean` (library change; needs a build) |
| F8 | MAJOR | cutter and cluster outputs could lie above the new allocator | **Fixed**: bounds `≤ c'.ALLOC` added |
| F9 | MINOR | `MergeSpec` was asymmetric in the granularities | **Fixed**: both inputs are `γᵢ ≤ γ₀` |
| F10 | MINOR | the sign kernel had a fixed 2000-step budget | **Fixed**: `∃ κ` |
| F11 | MINOR | walk-key comparisons on box/slit edges and on horizontal host edges (`param = 0`) must reduce to symbolic-point tests; no spec states this | **Open**, WP-A/C: prove a reduction lemma before the RAM code |
| F12 | MINOR | `NFAt` does not store the lengths of `seq` and `lpar` | Accepted: they are determined by validity (`SeqOK`: length = number of arcs; `IsDecomp`: `lpar` length = number of regions) |
| F13 | MINOR | the 64-item host cap and the `HostFullDegSpec` constant are asserted | Accepted: they are obligations of WP-M (host size) and WP-B (the bound); revise if the proof needs more |
| F14 | MINOR | down-phase regions touching the chain-model box are not `Host`s | **Design decision**: the down phase first moves from the top chain's chain model to the interior model of `Q` (band `bTrans`), then recurses on regions of the interior model only, so every `R*` is a `Host` |

The specs are recompiled after these fixes (§9.3). Implementation starts only after that.

### 9.3 Findings during implementation (WP-C)

| # | Finding | Disposition |
|---|---|---|
| C1 | `LocateSpec` was false for the empty submap: its only arc has keys `(0, 0)` (F1), and `sideInArc 0 0 0` is false | **Fixed**: the non-cut clause also accepts `N.F = ∅` |
| C2 | `LocateSpec` allowed queries whose parameter lies outside `[0, 1)`, so their keys fall off their walk edge and need comparisons that `StableAt` does not cover | **Fixed**: precondition `0 ≤ param < 1`; `NFKey.param_mem_Ico_iff` shows this is decidable by height tests |
| C3 | the interior-model descriptor carried no orientation, so comparing keys on one walk edge would cost `O(n)` | **Fixed**: `ModelDescAt` requires the bit `m (B+1) = 1 ↔ LeftInside Q` (WP-M computes it once) |
| C4 | `DecompSpec` was false: `NFAt` does not fix the length of `seq`, so its post over arbitrary `N` was unsatisfiable | **Fixed**: the post assumes `IsNF M (Qof P) N` |
| C5 | BuildNF and Decomp need WP-B facts that no spec stated, and their preconditions lacked `GoodModel M` | **Fixed**: `GoodModel M` added to BuildNF, Locate and Decomp; new specs `ChordSidesSpec`, `AttachFaceSpec`, `RegionTreeSpec` in `SpecFacts.lean` |

Proved in WP-C (no `sorry`; axioms propext, Classical.choice, Quot.sound):
* `SortR.sortStmt_exec` / `SortR.sort_meets`: a generic RAM merge sort, parameterised by a comparison procedure, in `(κ+30)(K(⌈log₂K⌉+1)+1)` steps;
* `SearchR.searchStmt_exec`: binary search for a partition point by binary lifting, in `(κ+37)(⌈log₂n⌉+1)` steps;
* `NFKey`: F11's reduction of walk-key comparisons to height tests (horizontal edges have constant keys; on non-horizontal edges keys order like heights in the edge direction).

F11 is **closed** by `NFKey`, apart from the key-comparison RAM procedure, which Locate still needs.

### 9.4 Findings during implementation (WP-B)

| # | Finding | Disposition |
|---|---|---|
| B1 | `CutStructureSpec` clause 3 was false at cut positions. Counterexample: the interior of the quadrilateral (0,0),(4,0),(2,4),(0,2) with one chord at height 2; a position at the attachment key lies in neither arc of the separating chord | **Fixed**: clause 3 requires both positions to be non-cut |
| B2 | `AttachFaceSpec` was false when two chords are attached at one walk position (the V-chain (-1,1),(0,0),(1,1) with both vertex chords of (0,0)) | **Fixed**: the hypothesis that no other chord of `F` is attached at that position; a general version without the touching claims is proved (`WalkAx.attach_face`) |
| B3 | `BoxTransportSpec` is false for arbitrary `Q`: a chord at a height outside the smaller box is admissible for one chain model but not the other | **Open**: marked known-false; WP-M restates it with chord heights inside both boxes if the down phase needs it (no other spec uses it) |

Proved so far by WP-B (as stated after the fixes): `ArcsPerRegionSpec`, `Lemma23Spec` (with `c D = 140(D+2)`), `ChordSidesSpec`, `RegionTreeSpec`, and the corrected `CutStructureSpec` and `AttachFaceSpec`. Open: `FullDegSpec` and `HostFullDegSpec`.

### 9.5 Findings during implementation (WP-D): the merging layer

WP-D stopped before writing code: `FuseSpec` is false as stated, and the paper's fusion relies on
something the library does not model.

| # | Severity | Finding | Status |
|---|---|---|---|
| D1 | BLOCKER | **The fusion does not preserve semigranularity.** Counterexample: `P = [(-1,2),(0,0),(1,1),(0,3)]`, junction of the two one-edge chains `a→v`, `v→b` sharing the local minimum `v = (0,0)`, `S₁ = S₂ = ∅`, `γ = 2`. `J.fusion ∅ ∅` is the two shared-vertex chords; its upper region has an arc across three counted edges (weight 3 > γ); in general `3m` against `γ = 2m`. **Cause:** the paper (p. 490 and p. 505) gives every local extremum a *null-length chord* on the inside of the turn, and the fusion keeps the null chords at the duplicated shared vertex, so the shared vertex is always a cut and "each Aᵢ belongs to ∂C₁ or ∂C₂ but not both" (p. 508). The formal chain model (`Chain/*`, `Merge/Fusion.sharedChords`) has no null chords. | **Open: design decision pending** (§9.6) |
| D2 | MAJOR | `FuseSpec`'s cost `κ(K₁+K₂+1)(F γ + ⌈log₂(m₁+m₂+1)⌉+1)` cannot pay for BuildNF's `K log K` sort (semigranularity does not bound `K` by `m`) | to fix with D1: use `⌈log₂(K₁+K₂+1)⌉` and a constant `κ D` |
| D3 | MAJOR | The fusion shoots in the whole chain's model (`FuseSpec` gives `Ok` only for the left and right models), and it needs **point location** (which region of `S₂` contains a point of `∂C₁`), which the paper gets from the sweep of pp. 503–507 (invariants A/B, cases (i)–(iii)). No spec offers it, and the sweep has no library support | to fix with D1: `Ok` for `J.whole`; a spec for the sweep |
| D4 | MAJOR | The degree cap `fuseCap D = 4D+8` is proved nowhere (`Merge/Fusion` has only the chord count, the region count, `fusion_mem_left/right`, `fusion_region_eq`) | open obligation of the revised WP-D |

### 9.6 The null-chord issue: options (decision pending)

1. **Model null chords** (faithful). Admit null-length chords (inner-companion positions of local
   extrema) as chords of the chain model: `SideAttach`, `augChords`, `ChordFamily`, the WP-B facts
   and the normal form change. Invasive: it touches the proved `Chain/*` and `Core/Facts*`.
2. **Cut at the glue points.** After the fusion, add a bounded number of *real* chords next to
   each glue point (the shared vertex and the tops of `C₁`, `C₂`) through the oracles, so the
   fused weights are at most `γ + c₀`. The additive loss accumulates only additively over the
   merge levels and grades: canonical granularity `2^⌈βλ⌉ + O(λ log λ)`. This needs a revised
   granularity schedule in `Cost/*` and the specs of phases J and M.
3. **Multiplicative weakening** (`Semigranular (c γ)` after fusion). **Rejected:** the factor
   compounds across grades (`γ_λ` would have to absorb `c^{Σ levels}`, superexponential).

WP-D was paused while option 2 (and the constant `c₀`) was checked rigorously against the
library before the specs were revised (outcome: §9.9 and `design-merge-v2.md`).

### 9.7 Findings during implementation (WP-N)

| # | Finding | Disposition |
|---|---|---|
| N1 | `IsNF` did not bound a chord record's height vertex `h`. With a vertex of height 0, a record could name an out-of-range index (the default vertex `(0,0)` has the same height), and the output conversion could not recover the vertex | **Fixed**: `IsNF` requires `(N.chord i).h < Q.n`; `ChordTriplesOK` requires `x.1 < Q.n` |

Proved: `setupSpec : SetupSpec` (WP-L, κ = 64) and `outputSpec : OutputSpec` (WP-N, κ = 700; via `outputSpecH`, whose extra hypothesis now follows from `IsNF`).

### 9.8 Findings during implementation (WP-C part 2)

Proved: `NFLoc.locate_wf : ArcCoverSpec → LocateSpecWF` (double identification in
`5440(⌈log₂ A⌉+1)` steps), built on the key-comparison procedure `keyCmp` (`WalkKey.lean`, at most one
sign-kernel height test per comparison) and the interior and chain-model direction procedures.
`LocateSpecWF` is `LocateSpec` plus the well-formedness conditions `LocWF` below.

| # | Finding | Disposition |
|---|---|---|
| C6 | `IsNF` constrains arc records only through their keys, so an arc start may be stored with a parameter outside `[0,1)` on the previous walk edge; comparing it needs ratio tests outside the sign kernel | **Pending the consolidated revision**: arc starts must be `ProperPos` (preferably an `IsNF` clause; chord endpoints already are, through `Attached` and N1) |
| C7 | `NFAt` and `ModelDescAt` do not bound handles or areas, so a handle near `W` cannot be read | **Pending**: require `NFWithin … (ALLOC)` for inputs and descriptor handle `+ 6 ≤ W` |
| C8 | host descriptors: no index from point numbers to items (lookups cost `O(|H|)`), `.pt` items may be out of range, `C.s` unbounded, `N` may exceed `W` | **Pending**: `ChainWF` (`|H| ≤ 64`, items in range, `C.s < N`, `2N ≤ W`) |
| C9 | new WP-B fact needed by Locate: every submap has an arc and every cut key starts an arc (`NFLoc.ArcCoverSpec`) | **Open** WP-B obligation (revisit if null chords are adopted) |
| C10 | BuildNF needs to know which side region of a chord is `up`: just after a chord's left endpoint the walk faces the region below, after its right endpoint the region above | **Open**: new WP-B spec to be stated in the consolidated revision |

`DecompSpec` and `BuildNFSpec` are not started. Both also need the C7/C8 conditions; BuildNF needs C10.
The consolidated spec revision will be done together with the merge-layer redesign (§9.6).

### 9.9 WP-B part 2 and the merge-layer decision

Proved: `arcCover : NFLoc.ArcCoverSpec` (C9), `upSide : UpSideSpec` (C10: just after a chord's
left endpoint the walk faces the region below, just after its right endpoint the region above),
`fullDegSpec : FullDegSpec` (both halves; the chain half through a general trapezoid theory of
a box with segment obstacles, `Facts2Trap*.lean`), and `locate : NFLoc.LocateSpecWF`
(unconditional double identification).

**Merge layer: option 2 adopted with changes** (`docs/design-merge-v2.md`, independent review
`docs/merge-v2-review-independent.md`, verdict "adopt with changes"). The fusion plus at most 5
real glue chords is `(γ+1)`-semigranular; canonical granularity `2^⌈βλ⌉ + λ(⌈log₂λ⌉+2)`. Changes
required before implementation:
* **M1**: fold C6/C7/C8/C10 into the V2 contracts (`NFWithin` inputs, `ChainWF`/`HostWF`, bounded
  handles, `ProperPos` arc starts); drop `HeightsIn` from the fusion specs.
* **M2**: down-phase junctions are placed at a Q-vertex whose two neighbours are Q-vertices (T-pieces
  extended by one edge on each side), so `SharedGeneric` holds automatically.
* Minor: `SweepSpecV2` queries point into their own side; sweep hits on `slit(C₂)` are discarded;
  degree sketch completed (2D+13 plausible); doc wording (G4), §3.2.
* Outside the proposal: the chain→interior transition can create arcs of weight up to `2γ+1`
  across the missing edge (needs a shift or extra cuts), and extraction from the chain model of `R*`
  needs a no-weight-growth proof. Both are WP-M obligations.

## 10. Consolidated revision (V2)

This revision folds the merge-layer redesign (`docs/design-merge-v2.md`, adopted in §9.9) and the
pending findings C6–C10 into the official specifications. The draft file `Core/SpecMergeV2.lean` is
deleted; its content is now in `Core/SpecMerge.lean` (merge layer) and `Core/SpecPhases.lean`
(schedule). The `V2` suffixes were dropped. The target reduction is unchanged in form:
`linear_of_corePhases : CorePhasesSpec → LinearTimeTriangulation` still compiles, with
`CorePhasesSpec` now meaning the revised phase specifications. `lake build Chazelle` is green.

### 10.1 New conventions

* **Proper positions (C6).** `ProperPos M Q n x` (parameter in `[0, 1)`, height code `≤ n`) moved
  from `WalkKey` to `SpecNF`. `IsNF` now requires both ends of every arc record to be proper
  positions: `∀ j < #arcs, ProperPos M Q Q.n (arc j).s ∧ ProperPos M Q Q.n (arc j).e`. This is a new
  last conjunct; the chord-height clause (N1) is the one before it. Arc ends are included because they
  are passed to the oracles as subarc ends.
* **Well-formed descriptors (C7, C8).** New in `SpecRam`:
  * `ChainWF P E m B`: the descriptor words `B … B+4` and the host layout are below `E`; the host has
    `≤ 64` items and is `HostWF` (runs and points in range); `C.s < C.P.n`.
  * `ModelDescWF P E m B`: `B + 6 ≤ E`, and `ChainWF` at `B + 1` for a chain model.
  * `JunctionWF` (in `SpecMerge`): `ChainWF` for all three junction descriptors.

  Every consumer takes them with `E = ALLOC`, so the descriptors survive every later frame. `HostWF`
  moved from `NFLoc` to `SpecNF`, with the new lemma `Host.pts_length_le` (a well-formed host has at
  most `|H| · n` points).
* **Word bound for host arithmetic.** `hostWords n = 128 n + 3`. Every procedure that handles
  descriptors assumes `hostWords P.n ≤ W` instead of `P.n + 3 ≤ W`. The host index arithmetic needs
  `2N ≤ W` for `N ≤ 64 n` host points. A phase gets this bound from its budget `κ (n + 1)` by taking
  `κ ≥ 128`. The sign kernel, `ClusterSpec` and the four phase specifications keep `P.n + 3 ≤ W`.
* **Readable inputs (C7).** Every normal-form input is `NFWithin … (ALLOC)` instead of `NFAt`.
  Postconditions still quantify over `NFAt`, which is the stronger form. The `Robust` lemmas moved
  from `SpecPhases` to `SpecRam`, with the new lemma `NFWithin.nfAt`.
* **Bands.** `bSweep = 24`, `sweepBands = kernelBands ∪ {bSweep}`. `fuseBands` and `mergeBands`
  include `bSweep`, so `l41Bands` does too. `phaseBands = Icc 1 24` and `outBands = range 25`.
  `core_of_phases` replays unchanged.

### 10.2 Changed definitions (old → new)

| File | Old | New |
|---|---|---|
| SpecNF | `WalkKey.ProperPos` | `ProperPos` (moved) |
| SpecNF | `IsNF` | `IsNF` + arc ends are `ProperPos` (C6) |
| SpecNF | `NFLoc.HostWF` | `HostWF` (moved); + `Host.pts_length_le` |
| SpecRam | — | `hostWords`, `ChainWF`, `ModelDescWF` (+ `mono`), `NFWithin.nfAt`; `Robust.*` moved here |
| SpecFacts | `UpSideSpec`, `Model.AboveOf/BelowOf` in `Facts2` | moved to `SpecFacts` (C10) |
| SpecFacts | `NFLoc.ArcCoverSpec` in `NFLocateMath` | moved to `SpecFacts` (C9) |
| SpecKernels | — | `bSweep = 24`, `sweepBands` |
| SpecKernels | `fuseBands = kernel ∪ {bFuse}` | `kernel ∪ {bFuse, bSweep}` |
| SpecKernels | `mergeBands = kernel ∪ {bFuse, bRestore, bGran, bMerge}` | the same `∪ {bSweep}` |
| SpecKernels | `BuildNFSpec` | pre: `hostWords`, `ModelDescWF`, chord list below `ALLOC` |
| SpecKernels | `LocateSpec` | = former `NFLoc.LocateSpecWF`: `hostWords`, `ModelDescWF`, `NFWithin` input, `ProperPos` query; arc starts proper through `IsNF` |
| SpecKernels | `DecompSpec` | pre: `hostWords`, `ModelDescWF`, `NFWithin` |
| SpecKernels | `ShooterOK`, `CutterOK` | pre: `hostWords`, `ModelDescWF`, subarc ends `ProperPos`; cutter post: pieces `ChainWF`, `NFWithin` below the new allocator |
| SpecKernels | `OracleIface.Valid` | prep: `hostWords`, `ChainWF`, `NFWithin`; query: `hostWords` |
| SpecMerge | `fuseCap D = 4D + 8` | removed (`FuseSpec` has `∃ capF`; `FusionDegSpec`) |
| SpecMerge | `FuseSpec` | former `FuseSpecV2` + M1: output `J.fusion S₁ S₂ ∪ glueChords J`, `(γ + fuseLoss)`-semigranular, `≤ 2(K₁+K₂)+7` chords, degree `capF D`, `Ok whole`, `SharedGeneric`, cost `κ D (K₁+K₂+1)(F γ + ⌈log₂(K₁+K₂+1)⌉ + 1)` |
| SpecMerge | `MergeSpec` | former `MergeSpecV2` + M1: `γ₀ + fuseLoss ≤ γ`, oracle cap `γ₀ + fuseLoss`, `SharedGeneric`, oracle costs at `γ₀ + 1` |
| SpecMerge | `RestoreSpec`, `GranularizeSpec` | M1 only (`hostWords`, `ModelDescWF`, `NFWithin`) |
| SpecMerge | — | `SweepSpec` (former `SweepSpecV2` + M1 + query direction into its own side (m2) + query list below `ALLOC`), `QueryOK`, `SeesInWhole`, `ResultListAt`, `sideChain`, `JunctionWF` |
| SpecMerge | — | `FusionWeightSpec`, `FusionDegSpec` (without `HeightsIn`, m1); `HeightsIn` deleted |
| SpecMerge | — | glue chords (`topChords`, `capChords`, `glueChords`, `SharedGeneric`, `capOrigin`, …), `fuseLoss = 1`, arc lemmas (`arcWt_mono`, `arcWt_le_split(_vertex)`, …) |
| SpecPhases | `gradeGran g = 2^⌈βg⌉` | `gradeGran g = 2^⌈βg⌉ + fuseLoss · g(⌈log₂ g⌉ + 2)` (former `gradeGranV2`) |
| SpecPhases | `topGran n = 2^⌈β topGrade n⌉` | `gradeGran (topGrade n)` |
| SpecPhases | `cutGran`, `GradeRaw`, `gradeCtx`, `ShootCutSpec`, `UpPhaseSpec`, `DownPhaseSpec` | same text, now over the revised `gradeGran`; `GradeRaw` also asks `H.length ≤ 64 ∧ HostWF` |
| SpecPhases | `Lemma41Spec`: `2 ≤ λ` | `lemma41Start = 7 ≤ λ`, `hostWords` (grades `< 7` use `BruteSpec`) |
| SpecPhases | `BruteSpec` | `hostWords` |
| SpecPhases | `phaseBands = Icc 1 23`, `outBands = range 24` | `Icc 1 24`, `range 25` |
| SpecPhases | — | schedule lemmas `gradeGran_step`, `gradeGran_mono`, `two_pow_ceilBeta_le_gradeGran`, `gradeGran_succ_le_two_mul`, `gradeGran_cap`, `gradeGran_le_real`, `clog_gradeGran_le`, `ceilBeta_mono`, `ceilBeta_succ_le`, `clog_succ_le` |
| SpecPhases | `DownPhaseSpec` docstring | + the junction placement rule M2 and the WP-M obligations m5 |
| Cost/DownPhase | `DownRecurrence`: `2 ≤ Λ`, step `T ⌈βλ⌉` | `16 ≤ Λ` (`sixteen_le`), step `T (⌈βλ⌉ + 11)` |
| Cost/DownPhase | `downStep_cost_le`: `lemma41Bound ⌈βλ⌉`, constant `2Kk` | `lemma41Bound (⌈βλ⌉ + 11)`, `14 ≤ λ`, constant `4096 Kk` |
| Cost/DownPhase | — | `ceilBeta_add_eleven_le` (`λ ≥ 14`), `ceilBeta_add_eleven_lt` (`λ ≥ 16`) |
| Cost/Oracle | `oracle_chain_cost_le`: `μ ≤ ⌈βλ⌉`, `γ = 2^⌈βμ⌉`, constant `4` | `μ ≤ ⌈βλ⌉ + 11`, any `0 ≤ γ ≤ 1201 · 2^⌈βμ⌉`, constant `11264` |
| Cost/UpPhase | — | `resetCostLog_le` (`Σ 2^(k-⌈βk⌉)(k+a) ≤ 10(λ+a)2^((1-β)λ)`), `lemma41_assembly_log` (constant `c_p + 10(1+a)c_r + 624 c_m`) |

**Proofs repaired or re-proved.**
* `locate : LocateSpec`, via `NFLoc.locate_wf : ArcCoverSpec → LocateSpec` (`NFLocateSpec.lean`). The
  new bridge lemmas are `chain_n_le` and `locChainWF_of`. `NFLoc.ChainWF` became the guarded
  `NFLoc.LocChainWF`. `LocWF` and `LocateSpecWF` are removed.
* `outputSpec`: it uses `hh.1`, because the height clause of `IsNF` is no longer its last conjunct.
  `ge_of_band` was adapted to `outBands = range 25`; its statement is unchanged.
* `DownRecurrence.le_sum`, `le_linear`, `paper_form` and `total_linear` were re-proved with the
  shifted index. `downStep_cost_le` and `oracle_chain_cost_le` were re-proved with their new
  statements.
* Everything else replays unchanged: `signKernel`, `setupSpec`, the WP-B facts (`Facts*`, `Facts2*`,
  including `upSide` and `arcCover`), sort and search, `core_of_phases`, `linear_of_phases`,
  `linear_of_corePhases`, `finalStage`, and the shear lemmas.

### 10.3 Status of the findings

| # | Status after this revision |
|---|---|
| F1–F6, F8–F10, F12 | fixed earlier (§9.2); unchanged |
| F7 | fixed earlier (`topIdx` via `Nat.find`, `TopIdx.lean`) |
| F11 | closed (`NFKey`, `WalkKey.keyCmp`) |
| F13 | accepted (host cap 64, `HostFullDegSpec`) |
| F14 | design decision kept; the transition's weight growth is WP-M obligation m5 (`DownPhaseSpec` docstring) |
| B1, B2 | fixed earlier |
| B3 | still marked known-false (`BoxTransportSpec`); no spec uses it |
| C1–C5 | fixed earlier |
| C6 | **fixed**: `ProperPos` for both ends of every arc record is an `IsNF` clause; queries and subarc ends are `ProperPos` |
| C7 | **fixed**: `NFWithin … ALLOC` inputs, `ModelDescWF`/`ChainWF`/`JunctionWF` with `E = ALLOC`, lists below `ALLOC`, cutter pieces below the new allocator |
| C8 | **fixed**: `ChainWF` (`≤ 64` items, `HostWF`, `C.s < N`), `hostWords` (for `2N ≤ W`); `GradeRaw` hosts well formed |
| C9 | proved (`arcCover`); the spec now lives in `SpecFacts` |
| C10 | proved (`upSide`); `UpSideSpec` now lives in `SpecFacts`; `BuildNFSpec`'s docstring points to it |
| N1 | fixed earlier |
| D1 | **resolved** by option 2: `glueChords`, `fuseLoss = 1`, `FusionWeightSpec`, revised schedule |
| D2 | **resolved**: `FuseSpec` cost uses `⌈log₂(K₁+K₂+1)⌉` and `κ D` |
| D3 | **resolved**: `SweepSpec` gives point location; `Ok` is assumed for the whole chain |
| D4 | stated as `FusionDegSpec` (`∃ capF`), **open** (WP-D) |
| M1 | **done** (all V2 contracts carry the C6–C8 conditions; `HeightsIn` dropped) |
| M2 | **recorded** in `DownPhaseSpec`'s docstring (junction placement rule); there is no Prop change, because the phase contract does not mention junctions. `SharedGeneric` stays a precondition of `FuseSpec`/`MergeSpec` |
| m1 | done (`HeightsIn` removed from `FusionWeightSpec`/`FusionDegSpec`) |
| m2 | done: `QueryOK` requires the direction in the left sector of the query position (`Chain.sideLeft`); the slit-hit filter and the (A)/(B) proof for subdivided arcs are recorded in `SweepSpec`'s docstring |
| m3 | recorded (the `FusionDegSpec` docstring) |
| m4 | wording issue in `design-merge-v2.md`; not load-bearing |
| m5 | recorded as WP-M obligations in `DownPhaseSpec`'s docstring |

### 10.4 Remaining open obligations of the revised specs (unchanged in kind)

* WP-B/D math: `FusionWeightSpec` (needs the walk-embedding lemma O1), `FusionDegSpec` (O2),
  `HostFullDegSpec`.
* WP-C: `BuildNFSpec`, `DecompSpec`.
* WP-D: `SweepSpec` (O3), `FuseSpec` (O4).
* WP-E: `RestoreSpec`. WP-F: `GranularizeSpec`, `MergeSpec`.
* WP-G/H/I/J/K/M: `ShootCutSpec`, `OracleSpec`, `ClusterSpec` (unchanged), `Lemma41Spec`,
  `BruteSpec`, `UpPhaseSpec`, `DownPhaseSpec`.

The Cost layer has the arithmetic for the revised schedule: `gradeGran_*` in `SpecPhases`, the
shifted `DownRecurrence`, `oracle_chain_cost_le` and `lemma41_assembly_log`. Two bridges are still
missing:
* instantiating `lemma41_assembly_log`'s merge term with the revised `F`, `G`, `H` (the constant `C₀`
  of `design-merge-v2.md` §6, step 4);
* the down-step invariant `2^⌈βμ⌉ ≤ γ'_μ + 8 ≤ 2^(⌈βμ⌉+11)`.

Both are routine arithmetic for WP-J/WP-M.

### 10.x Finding during implementation (WP-I)

| # | Finding | Disposition |
|---|---|---|
| I1 | `ClusterSpec` did not place the input map in memory: its arrays could lie at addresses no register can reach (bases at `W`), or at or above `ALLOC` where the procedure's own allocations overwrite them. Two maps agreeing on the readable cells then need different outputs | **Fixed**: the input is `Robust (ALLOC)` (`PlanarMapAt` for every memory agreeing below the allocator), as in the other revised specs |

WP-I progress (17 files, no `sorry`): BFS and component labelling on the RAM, the star map (triangulated faces) and its planarity, the separator of a star face (at most `3k` vertices in a `k`-level slab), centroid splitting into three classes, the queue potential giving `|D*| ≤ 7k²`, Euler preorder, and the lower-bound, good-face and binary-lifting climb procedures. Open: the per-segment split RAM, the driver and phases, and the bridges (BFS → spanning tree, dual BFS → cotree, the median lemma) up to `clusters : ClusterSpec`.

### 10.y Findings during implementation (WP-D sweep)

| # | Finding | Disposition |
|---|---|---|
| S1 | `SweepSpec`/`FuseSpec`/`MergeSpec` could not be implemented through `ShooterOK` for general hosts: a host edge that is not a piece of a Q-edge (e.g. a diagonal `[Q₀, Q₂]`) yields query points that are neither `SymPt`s nor walk positions of the other chain's model | **Fixed**: `JunctionWF` requires `HostRegular` (every host edge is a piece of a Q-edge or a horizontal chord edge). Obligation for WP-J/M: the hosts they build are regular (the up-phase host and the down-phase `R*` are) |
| S2 | **The paper's sweep (pp. 503–507), transcribed literally, is wrong in the box/slit model.** A chain `C₁` can cross `slit(C₂)` above `top(C₂)`, and the regions of `S₂` change across the slit with no chord crossing. Counterexample: `C₁ = (−3,−0.5)→(−3,2.1)→(4,2)→(4,−2)→(2,−3)`, `C₂ = (2,−3)→(0,0)→(−2,−2.9)`, one chord of `S₂` at height −2. The same happens along horizontal host edges | **Open, redesign in progress**: track regions of `F₂⁺ = J.fusion ∅ S₂ ∪ {vertex chords of C at top(C₂)}` in the model of `C` along the `C₁`-part of the walk; events come from exit chords of the current label and the two top chords. Open lemmas (K) label consistency, (E) events, (Q) queries |

Proved (no `sorry`): the per-query mathematics (`Sweep.firstHit_arcs`, `whole_hit_of_regions`, `local_shoot`, `hit_mem_arcSet`, the first-hit algebra `firstHitOpt_biUnion`). A query is answered exactly once its `S₂`-region is known.

### 10.z Findings during implementation (WP-H, Lemma 3.6)

| # | Finding | Disposition |
|---|---|---|
| H1 | BLOCKER: the query cost of `OracleIface.Valid` read memory one level too deep: its "γ" read `C.m` and its "m" read a host word (possibly 0), so a comb chain gives a lower-bound counterexample | **Fixed**: γ = `nmem (O+2)`, m = `nmem (nmem O + 2)` (= `C.m`) |
| H2 | the preprocessing must call `ClusterSpec`, which writes band `bCluster`, outside the allowed oracle bands | **Fixed**: `bCluster ∈ oracleBands` (merge procedures keep no state there) |

Proved (no `sorry`): query correctness for Lemma 3.6 (`OracleQ.query_firstHit`: the first hit on the arcs of D* together with the cluster of the final region is the chain's hit), the ray-path lemma through regions (`ray_path`, `CrossAdj`), box origins, and the cost arithmetic (`scan_le`). Open: the preprocessing RAM (the region graph as a planar map; its planarity is the largest gap) and the query RAM.

### 10.w Sweep, round 2

Proved (no `sorry`): lemma (K) `Sweep.label_right` (label consistency across `F₂⁺ = J.fusion ∅ S₂ ∪ topChords₂`), lemma (Q) `Sweep.query_right`, the per-query answer `Sweep.answer_of_label`, and lemma (E) for a uniquely attached chord (`Sweep.label_side`), plus brackets (`no_label_of_bracket`).
New hypothesis: `TopStrict J.right` (the top of `C₂` is its only point at that height), automatic under distinct heights; to be added to `SweepSpec` when it is revised with the RAM. `SharedGeneric` was not needed.
Open: (E) with two chords attached at one `C₂` position (collinear middle pieces), (E) for top and shared chords and the initial label, event detection in unlabelled regions (may need a pocket/Jordan argument), the mirror for `i = 1`, and the whole RAM of `SweepSpec`.

### 10.v Sweep, round 3

Proved (no `sorry`): lemma (E) in general form, including ties (`Sweep.label_side_gen`), and event detection in unlabelled regions entered through a fused chord (`Sweep.bracket`, with the chain walk `chain_gen`). The round-2 statement "all fused chords bounding an unlabelled region see the same `S₂` region" is **false** (counterexample: a vertical `C₂`, a two-edge `C₁`, the region above both top chords). This is harmless, because the chords involved are top chords, which the sweep always tests.
**Decision (wall pieces):** after a bracket made by a wall piece, the sweep does **not** propagate a label. It re-derives the label locally: shoot from the bracket end into `C₂` with the right-side oracle, then locate the hit position in `N₂`. The cost is a constant number of oracle calls per bracket, at most `K₂` brackets. No genericity hypothesis is added, since general-position assumptions are excluded.
Open: (E) for top and shared chords and the initial label, the detection theorem for labelled regions, the abstract event loop, the mirror for `i = 1`, the RAM, and `SweepSpec` (with `TopStrict` on both sides added to it).

### 10.u Sweep, round 4: wall-piece rule corrected

The §10.v rule "re-derive λ by one shot into `C₂` and a Locate" is **wrong**. The query rays are horizontal, so the shot runs along the chord itself, and "no hit ⇒ unlabelled" is false (counterexample: a wall-to-wall chord of `C₂` below `C₂`, crossed by `C₁`; the region above it is labelled, yet every shot from the crossing misses `C₂`). **Adopted instead:** at a wall-piece end, λ := the region of `S₂` on the matching side of the parent chord `c`, read from `N₂`'s up/down record, with no oracle call. The open proof target is: for a wall piece `e ⊆ c` of `F₂⁺` with both attachments on the `C₁` part, the region on side ρ of `e` has the label on side ρ of `c` (when labelled).
Spec change applied: `SweepSpec` requires `ChainTopStrict J.left ∧ ChainTopStrict J.right` (same body as `Sweep.TopStrict`).

### 10.t Sweep, round 6: wall pieces handled by a stack

The wall-piece lemma (§10.u) was neither proved nor refuted. It reduces to a Jordan-type parity argument across the hidden parts of `S₂` chords. **Decision: option (B), the stack rule.** Both `C₁`-part keys of every wall piece are precomputed stops. The brackets nest by non-crossing. Inside a bracket every region is unlabelled, so any label answers its queries, and no stretch-anchored cut can occur. The sweep pushes λ at the first key and pops it at the second (`Sweep.bracket_transparent`, proved: the regions faced just before and just after an isolated bracket coincide). At a `C₁`-vertex tie it switches through the other piece's rule (virtual label, or the top/shared rules). Open: composite transparency for two wall pieces joined at a tie, event-loop items (b) and (c), the invariant, the mirror, the RAM and `SweepSpec`. No oracle calls are needed, and no general-position hypothesis.

### 10.s Findings during implementation (WP-K, WP-E, sweep round 7)

| # | Finding | Disposition |
|---|---|---|
| K1 | `BruteSpec` was false for `γ = 1` on chains of `≥ 2` edges: at an interior top vertex the region below it always has an arc of weight `≥ 2` (counterexample: the quadrilateral (0,0),(1,1),(2,0.1),(1,−1), chain of 2 edges) | **Fixed**: precondition `m = 1 ∨ 2 ≤ γ` (grade 0 has `m = 1`; grades ≥ 1 have `γ ≥ 2`) |
| E1 | `RestoreSpec`'s cost had no `log K` term, but its output goes through `BuildNF`, which sorts | **Fixed**: added `+ ⌈log₂(K+1)⌉` to the last factor (`MergeSpec` already pays `log(m+1)`, and `K ≤ c(D)(m+1)` by Lemma 2.3); proved weaker than the original (`restoreSpecLog_of_restoreSpec`) |
| E2 | `ShooterOK` was unsatisfiable when the origin lies on the target subarc and the ray runs along it (the top box edge from the top of the slit) | **Fixed**: precondition that the origin is not on the target subarc (`arcSet` is closed, so the first hit then exists) |
| E3 | Lemma 3.2 / Lemma 2.4 (shielding: "a point of `Aᵢ` seeing `Aⱼ`" via the cutter pieces) are not in the library; the paper's "nonconsecutive arcs" rule, read in our arc counting, fails at ties (a region with 3 arcs and 6 exits) | **Not a paper error** (checked against pp. 490, 493, 511–512): the paper's double boundary gives every vertex of ∂C exactly one chord (duplicate vertices at extrema, null chords) and counts zero-length arcs, so #arcs = #exit chords there; our model has neither (same root as D1), so ties merge arcs. Restated for our model: try every ordered arc pair with at least 2 exits of R on each side (equivalent to the paper's nonconsecutive pairs) |

Proved: WP-E mathematics of Lemmas 3.3–3.4 (`Restore.restore_exists`, `exists_step`, `potential_step`), WP-K weight bounds of the full map (`Brute.fullMap_semigranular`), sweep round 7 (`Sweep.Valid`, `detect_valid`, `composite_transparent`, `transparent_closed`, `after_side_tie`).

### 10.r Sweep, round 12: RAM design gaps

No spec is false; three proof gaps remain before the sweep RAM invariant can be discharged.

| # | Gap | Plan |
|---|---|---|
| S3 | Event detection by shots: the first hit from a candidate S₂ chord endpoint on the arcs of the current S₁ region need not be an attachment (the ray may leave and re-enter the domain) | Shoot at all arcs of the window region; accept a non-cut hit iff the ray arrives from inside (sector test); at a cut key accept by the chord abscissa test or by a second shot at the next region. Soundness: `Sweep.ray_in_region_of_firstHit`; **closed in round 13** (`SweepDetect2`: `genuine_of_arc/_after/_before/_chord`, `firstHit_arcs_of_genuine`, `vertex_cases_of_genuine`) |
| S4 | Queries whose ray runs along an S₁ chord or a collinear F₂⁺ piece violate `answer_of_label`'s interior-start hypothesis | Answer from one first hit per chain; **closed in round 14** (`SweepAnswer2`: `genuine_along_chord`, `genuine_of_region`, `whole_of_genuine`, `answer_of_label_gen`) |
| S5 | When the top of C is on C₂, queries in the box block of C₁'s model are never passed by the left-stretch sweep | Answer by positions in both models; **closed in round 15** (`SweepAnswer3`: `leave_cases`, `answer_two_positions`); event interface in design-merge-v2.md §9 |

Estimated remaining size of `SweepSpec`: 20–25k lines (math 3–5k, abstract machine 3–5k, RAM primitives 3–5k, statements/`Meets` 8–12k).

### 10.q Findings during implementation (WP-E)

| # | Finding | Disposition |
|---|---|---|
| E4 | `MemCtx` has locality for `holds` but not for `cap`; the oracle interfaces require `γ ≤ X.cap` at call time, so a procedure that allocates before calling an oracle cannot re-establish it | **Fixed**: `MemCtx.CapLocal X` (SpecKernels) added as a hypothesis of `SweepSpec`, `FuseSpec`, `RestoreSpec`, `MergeSpec` (weaker specs; the consumer instantiates `gradeCtx O`, which satisfies it: `gradeCtx_capLocal`, GradeCtx.lean) |
| E5 | `CutterOK` relates a kind-1 piece to its chain `Cα` only by point-set and weight equality; the Lemma 3.2 tree search needs the walk correspondence between the piece's key interval in `M` and `Cα`'s model walk (one agreeing stretch, or two split at the top of `Cα` on the slit side) and piece ends at walk vertices | **Accepted in principle**; exact clause: `docs/design-cutter.md`, strengthens WP-G's obligation |

Proved (WP-E): the restoration driver `Restore.restoreSpecLocal_of_find : BuildNFSpec → FindSpec → RestoreSpecLocal` (RestoreDrv*.lean), the link lemma `splitsWell_of_sideExits`, round lemmas `round_classify`, `round_degLe`. Open: `Restore.FindSpec` (Lemma 3.2, chord search; estimated 15–25k lines).

**Proved packages:** WP-I `Chazelle.Core.clusters : ClusterSpec` (ClusterMeets.lean) and WP-K `Chazelle.Core.brute : BruteSpec` (BruteMain.lean), both axioms `propext`, `Classical.choice`, `Quot.sound` only; imported in `Chazelle.lean` with `GradeCtx`, `RestoreDrvMain`, `SweepAnswer3`.

### 10.p Findings during implementation (WP-J, WP-G)

| # | Finding | Disposition |
|---|---|---|
| J5 | Lemma 4.1 (and the arc cutter, and the down phase) must index grade-table entries `⌊a/2^g⌋` for arbitrary `a`; the RAM has no division or shift, so without a table this costs `Θ(log n)` per call (`n log n` total) | **Fixed**: `GradeRaw` gains a halving table `∀ x ≤ n, m (m (h+3) + x) = x / 2` (built by the up phase in `O(n)`) |
| G1 | `OkModel` lacked `HostRegular`: a diagonal host edge between two `pt` items carries walk origins that are neither symbolic nor box points, so no Lemma 3.6 query applies and the first hit on a long run costs `Ω(w)` (finding S1 again) | **Fixed**: `OkModel` requires `HostRegular (Qof P).n H` (consumers get it from `JunctionWF`) |
| G2 | For small down-phase hosts, some `ShooterOK` inputs (origins or subarc ends on or outside the box height band) have answers depending on the box radius `R`, a sum over all host vertices | **Fixed**: `Model.InnerPt`; the shooter's origin is a walk vertex or an inner point (proper, if a walk position), and non-vertex subarc ends are inner points. All consumers (sweep queries, chord ends, restore probe) satisfy it |
| J1–J4 | Short last chains (coarsen with `GranularizeSpec`), table hosts not regular (Lemma 4.1 writes its own host), merged-chain descriptors (top by one sign test, `sideBeta` copied), merge depth ≤ `⌈log₂ λ⌉+1` | No spec change |
| G3 | `OracleIface.Valid` let the Lemma 3.6 query write band `bOPrep`, outside the shooter's frame `oracleBands` | **Fixed**: `Meets O.query oracleBands` (prep keeps `O.bands ⊆ oracleBands ∪ {bOPrep}`) |
| G4 | `gradeCtx` gave "robust ∃ N" (a normal form per memory), but a kind-1 cutter piece needs one `N` robust below the allocator and a well-formed descriptor | **Fixed**: `GradeRaw O P m h A` takes the bound; entries carry `ChainWF P A m desc` and `NFWithin m nf A N`; `gradeCtx` defined directly, `GradeRaw.mono` |
| G5 | With the query frame `oracleBands` (G3), a query may clobber every register the shooter may write, so the shooter cannot keep its loop state across the `O(log γ)` queries it makes | **Fixed**: `Meets O.query (kernelBands ∪ {bOQuery})` |
| G6 | The shooter's hit output was not guaranteed to be a proper position, which the sweep's `arrivalPos` needs | **Fixed**: `ProperPos` of the hit in `ShooterOK`'s post (the WP-G shooter writes hits with code `h₀+1` or as walk vertices, normalising end-of-edge hits) |
| G7 | `ProperPos` does not bound the walk edge, so subarc ends with `edge ≥ W.n` (point `(0,0)`, key `≥ n`) were allowed | **Fixed**: `edge < M.W.n` for both subarc ends in `ShooterOK` and `CutterOK` (as in `LocateSpec`) |

### 10.o Findings during implementation (WP-F merge assembly)

| # | Finding | Disposition |
|---|---|---|
| F-G3 | `RestoreSpec`'s post did not bound the output's chord count; the full augmented map satisfies it, and the merge's granularity step then costs `Θ(m log m)`, beyond `MergeSpec`'s budget | **Fixed**: `N'.nChords ≤ cR d₀ D (K + 1)` in `RestoreSpec`'s post (the driver's rounds give `< 2^(d₀+1)(K+1)`) |
| F-G2 | Oracle cost functions `F, G, H` were arbitrary; the merge calls oracles at arguments below `γ₀ + 1` and needs `F(x) ≤ F(γ₀+1)` | **Fixed**: `Monotone F → Monotone G → Monotone H →` in `MergeSpec` (the WP-G functions are monotone) |
| F-G6 | `SweepSpec` requires `ChainTopStrict` for both chains, which `FuseSpec`/`MergeSpec` did not provide | **Fixed** by adding `ChainTopStrict J.left ∧ ChainTopStrict J.right` to both preconditions. **Risk for WP-M**: down-phase host chains can have horizontal top edges (host points `onEdge` at a vertex height); the down phase must choose junctions with strict tops or the sweep must drop `TopStrict` (to be assessed) |
| F-G1, F-G4 | `⌈log₂ γ⌉` in restore's cost (pass `min(γ₀+1, size)`), `log K` via Lemma 2.3 | Implementation only |

**F-G6 costing (sweep, round 18):** `TopStrict` is used essentially in 12 places on side 0 (label correspondences, top chords, split-vertex sectors, `v = top(C)`); weakening it to "first topmost walk vertex, possibly with a horizontal top edge" costs about 600–900 lines plus mirror regeneration. Preferred route: WP-M guarantees strict tops (e.g. a lexicographic `(y, x)` tie-break); the up phase gets it from distinct heights (`Lemma41Node.chainTopStrict_of`).

| # | Finding (WP-E/WP-G, later) | Disposition |
|---|---|---|
| E6 | `CutterOK` did not say that the pieces tile the subarc once, in order: pieces could wrap around the walk, and nothing bounded a kind-1 piece's weight by the subarc weight (needed for completeness of pruning and for the `O(log γ)` tree depth) | **Fixed**: `∀ i, i + 1 < q → sideInArc (key start_i) (key e) (key end_i)` in `CutterOK`'s post |
| G8 | With E6, a subarc on a box edge whose non-vertex end is at height `±R` cannot be tiled correctly without comparing with the box radius (as G2) | **Fixed**: `CutterOK`'s precondition requires non-vertex subarc ends to be `InnerPt` (as `ShooterOK`) |
| E7 | `RestoreSpec` was quantified over every `Ok`, forcing interior-model primitives; the consumers use `OkModel` | **Fixed**: `(∀ P M, Ok P M → OkModel P M) →` in `RestoreSpec`; `HostOk`/`OkModel` moved to SpecMerge; `MergeSpec` takes the same hypothesis (it calls restore). **Watch (WP-M):** if the transition to the interior model needs restoration there, a separate restore is needed |
| S6 | `hostWords n = 128 n + 3` was below the largest walk edge `2m + 6 ≤ 128 n + 4` of a chain model on `≤ 64 n` host points, which `SweepSpec` must write as an answer | **Fixed**: `hostWords n = 128 n + 8` (a strengthening of a hypothesis; phases take `κ ≥ 136`) |

### 10.n Down phase design (WP-M phase 1; `docs/design-downphase.md`)

| # | Finding | Disposition |
|---|---|---|
| M3 (F-G6) | `ChainTopStrict` cannot be guaranteed for down-phase merges: a region with a horizontal "ceiling" exit chord yields leaf chains whose top is a whole chord edge, and `R*` can reach its maximum at two separate places (collinear ceiling chords, augmented chord at a vertex height) | **Pending, leaning F2**: drop `ChainTopStrict` from `SweepSpec`/`FuseSpec`/`MergeSpec`, allow arbitrary ties at the top (sweep re-costing requested; estimate 1.5–3k lines) |
| M4 (E7) | The transition to the interior model needs no restoration, but every down level does (degree up to `D_H + 4` after extraction); `RestoreSpec` is superlinear at low levels and excludes the interior model | **E7-B accepted**: `FindSpec` also for the interior model (WP-E); interior shooter/cutter adapters over `ShootCutSpec` and a per-level restoration driver (WP-M); `RestoreSpec` unchanged |
| M2 | Junction placement | No spec change: short connector host chains with the empty normal form |
| M5 | Transition weight `2γ+1` | No extra cuts if each region's host chain omits an exit chord; the `DownPhaseSpec` docstring advice ("a non-horizontal missing edge") is to be reversed |
| — | `HostFullDegSpec` | True as stated (`D ≈ 130`); proof by generalising `Facts2Trap*` (WP-B, 2–4k lines) |
| — | `DownPhaseSpec` | True and implementable as stated; post matches `OutputSpec`'s pre |

New WP-M obligations without a spec (all believed true): linear NF build over sorted events (L1), box transport for granular NFs of the same vertex sequence (B3′), simplicity of region host polygons (H1), extraction/transition topology (X), removal of augmented chords at the base (A1). WP-M total estimated at 25–40k lines.
| J6 | `OracleIface.Valid`'s prep post did not bound the handle `o` of the oracle triple by the new allocator, so the triple could lie in free memory and the up phase could not build a robust `GradeRaw` | **Fixed**: `rd c' bOPrep 3 + 3 ≤ c'.nreg ALLOC` in the prep post |
| G9 | `ShooterOK`'s hit did not bound the hit edge by `M.W.n`, which the shot wrapper (`ShotList`) needs to compute keys | **Fixed**: `rd c' bShoot 11 < M.W.n` in the hit case |
| M3 (F-G6) | **Decided F2**: `ChainTopStrict` removed from `SweepSpec`, `FuseSpec`, `MergeSpec`; the sweep handles arbitrary ties at the top (abstract layer ~2.5–4k lines, RAM stages written tie-agnostic). Reason: the down phase cannot guarantee strict tops (ceiling chords, see 10.n) | Applied |
| G10 | `OkModel` asks for some regular host of the model, but the host stored in the descriptor (the one the shooter reads) may be a non-regular host with the same points; a walk origin on such an edge has no symbolic name findable in `F(γ)` steps | **Fixed**: `ShooterOK`'s pre requires the descriptor's host to be `HostRegular` when the descriptor is a chain descriptor (consumers get it from `JunctionWF`) |
| G11 | After G10, `RestoreSpec` gave no host regularity for its own descriptor (only `Ok ⊆ OkModel`, which names some regular host), so restoration could not issue shots | **Fixed**: `RestoreSpec`'s pre requires the descriptor's host to be `HostRegular` for chain descriptors (as G10); the merge supplies it from `JunctionWF` |
| G12 | `CutterOK` fixed only the keys of piece ends; a kind-0/kind-0 boundary could be an improper position with no counterpart in the interior walk, so the interior cutter adapter (E7-B) could not translate it | **Fixed**: every piece end is a `ProperPos` with `edge < M.W.n` (the WP-G cutter's `PcOK` already provides it) |
| F-D1 | `Restore.FindSpec` required `Bs, Bc ⊆ oracleBands`; the interior adapters keep state in band `bUp` | **Fixed in WP-E's own contract**: `FindSpec` accepts `insert bUp oracleBands` (RestoreSpec unchanged) |
| F-D3 | `DownPhaseSpec` docstring advice on m5 was reversed (a non-horizontal missing edge) | **Fixed**: docstring updated (chord gap) |
| F-D7 | Host items have only increasing runs, so for a clockwise `Q` region hosts can only be written in reverse interior-walk order (region on side B), where the extraction theorems (X1–X4) do not apply | **Decided (b)**: mirror symmetry `x ↦ −x` (proof-level model isomorphism, 3–6k lines, no spec change); clockwise extraction derived from the counterclockwise one |
