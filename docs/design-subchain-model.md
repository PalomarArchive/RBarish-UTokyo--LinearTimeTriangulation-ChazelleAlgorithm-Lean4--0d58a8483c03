# Design: the subchain visibility model (Chazelle §2), milestone M1.1

Status: milestone M1.1 delivered.  Files: `Chazelle/Chain/{Basic,Chord,Separation,Submap,
DualTree,Restrict}.lean` (3 647 lines, zero `sorry`, axioms `propext`/`Classical.choice`/
`Quot.sound` only).  Build: `lake build Chazelle.Chain.Basic Chazelle.Chain.Chord
Chazelle.Chain.Separation Chazelle.Chain.Submap Chazelle.Chain.DualTree Chazelle.Chain.Restrict`.
The "Formal status" section at the end is authoritative for what is proved.

Paper references use the lemma map convention: journal page / PDF page.

## 0. Summary of the decision

* **Model: (B‑slit) — a bounding box with a vertical slit.**  Fix
  `R := coordBound P + 1` and the open square `box R = {|x| < R ∧ |y| < R}` (which contains
  the chain `C`).  Let `top` be a topmost vertex of `C` and `slit := segment top (top.1, R)`
  (vertical, from `top` up to the top side of the box).  The *domain* is

  ```
  dom C := box R \ (C.set ∪ slit)       -- open, bounded, connected (proved), simply connected
  ```

  Chords are maximal horizontal open segments in `dom C` issued from chain vertices; every chord
  is a bounded closed segment whose two endpoints lie in `(dom C)ᶜ = C.set ∪ slit ∪ (box R)ᶜ`
  — in fact on `C.set` (*finite chord*) or on the box perimeter (*box chord*); the slit is never
  hit.  Regions of a submap `S` are the connected components of `dom C \ ⋃ S`, exactly as in the
  interior theory (`Chazelle.Visibility.regionsOf`).

* **Why the slit.**  The paper works on the sphere so that `S² \ C` is a *disk* and every chord
  separates.  In the plane (model A) and in a plain box (model B), `ℝ² \ C` and `box \ C` are
  *annuli*: a single chord that goes to infinity / to the box does **not** separate
  (example: `C` = one edge, one box chord: the complement is still connected by going around the
  other side).  So Lemma 2.1 would be false for a lone box chord, the region count would be
  `|S| + 1 − [S has a box chord]`, and the dual graph would be unicyclic instead of a tree.  The
  slit turns the annulus into a disk while being **invisible to the visibility map**: every
  chain point has height `≤ top.2`, the only slit point at that height is `top ∈ C`, so no
  horizontal chord at height `≤ top.2` can cross the slit.  With the slit, *every* chord of every
  submap separates, `#regions = |S| + 1`, and the dual graph is a tree (the parenthesis argument
  of Lemma 2.2 applies unchanged to the disk `dom C`).

* **Relation to the sphere.**  A wrap‑around chord of the paper (`r → +∞ ≡ −∞ → l`) is
  represented by *two* box chords, the right piece `[r, (R, y)]` and the left piece
  `[(−R, y), l]` (each present iff its chain endpoint is a vertex with a free direction —
  see §2).  The sphere's "band" region between two consecutive wrap chords is represented by two
  box regions (left and right of the chain), and the sphere's north cap by two regions (left and
  right of the slit).  Each such box region is bounded by ≤ 2 chords plus one *box arc* (a piece
  of the perimeter) and possibly slit arcs.  This is the intended design: the
  box's four sides play the role of the point at infinity, and merging/fusion must treat box‑hits
  like Chazelle's wrap‑around.  Nothing needed by the algorithm is lost: ray‑shooting reports
  "escaped to the box" instead of "wrapped", and the two pieces of a wrap chord are glued
  combinatorially along the perimeter (they are the same height; the perimeter order of box
  chord endpoints is the order of the paper's canonical enumeration through infinity).

* **No plane model reproduces the sphere's region count.**  This is intrinsic, not a defect of
  the box: on the sphere the strip `{0 < y < 1}` minus a crossing arc is one region, in the plane
  it is two.  (Example: `C` = the segment from `(0,0)` to `(1,1)`: sphere: 3 regions =
  `|V(C)| + 1` with `|V(C)| = 2` full‑line wrap chords; any plane model: the band splits.)  We
  therefore accept a model whose combinatorics is the sphere's after cutting along the "meridian
  at infinity" (the box perimeter) and the slit, and document the correspondence.

* **Generalisation of the interior theory.**  `Visibility/Submap.lean` and `DualTree.lean`
  use only: the domain is open and connected, chords are horizontal closed segments with
  endpoints off the domain and open part inside it, finitely many, and *each chord closes to a
  polygonal walk whose boundary lies in `domᶜ ∪ chord` across which `parity` flips*
  (`exists_walk_parity_flip`).  Everything else (half‑disks, exact splitting, counting, the dual
  tree) is generic.  `Chain/Submap.lean` and `Chain/DualTree.lean` **are** that generic version
  (`ChordSystem D F`, `freeIn`, `regionsIn`, `dualTreeIn`), obtained by mechanical replacement;
  the interior theory becomes the instance `D = P.filled \ P.boundary`, `F = chords P`
  (see §6 for the exact list of lemmas that would become special cases).

## 1. The chain (`Chazelle/Chain/Basic.lean`)

```
structure Chain where
  P : Polygon; s : ℕ; m : ℕ; one_le : 1 ≤ m; add_one_le : m + 1 ≤ P.n
```

The chain has edges `edgeIdx k = (s + k) % n` for `k < m`, vertices `vertex k = P.vtx (edgeIdx k)`
for `k ≤ m`, point set `set`, missing edge `missingIdx = edgeIdx m` (never a chain edge:
`edgeIdx_ne_missingIdx`).  Simplicity is inherited: every statement takes `hP : C.P.Simple`.

Main facts (all proved, see the formal status section for exact statements):
`set_subset_boundary`, `isClosed_set`, `isOpen_compl`, `compl_connected`, `compl_unbounded`,
`set_bounded`, `box_sdiff_set_connected`, `dom_connected`, `isOpen_dom`, `dom_nonempty`,
`dom_bounded`, `mem_slit_iff`, `snd_le_top_of_mem_set`.

Proof of `compl_connected`: `C.setᶜ ⊇ Int ∪ Ext ∪ {q}` where `q` is the midpoint of the missing
edge (off `C` by simplicity), `Int = P.filled \ P.boundary` and `Ext = P.filledᶜ` are connected
(`filled_sdiff_boundary_connected`, `filled_compl_connected`) and `q` is in the closure of both
(`boundary_subset_closure_interior`, `boundary_subset_closure_compl`); so `Int ∪ {q} ∪ Ext ∪ {q}`
is connected (`IsPreconnected.subset_closure`, `IsPreconnected.union`), and `C.setᶜ` lies between
this set and its closure (every point of `P.boundary` is a limit of interior points).

Proof of `dom_connected`: first `box R \ C.set` is connected — the coordinate‑wise clamp
`clampPt r'` (with `coordBound P < r' < R`) is a continuous map sending the connected set
`C.setᶜ` into `box R \ C.set` and fixing any two given points of the latter
(`isPreconnected_of_forall_pair`).  Then a separation `u, v` of `dom` is refuted: the five convex
corridors (left, bottom, right, upper‑left of the slit, upper‑right of the slit) lie in `dom`,
consecutive ones meet, so they are all in `u` (say); then `u ∪ upper` and `v` would separate
`box R \ C.set` (points of the open slit are limits of the upper‑left corridor).

## 2. Chords and the double boundary (`Chazelle/Chain/Chord.lean`)

### 2.1 Euclidean chords

For a chain vertex index `k ≤ m` and a direction `σ ∈ {1, −1}`:

* `DirFree C k σ := ∀ᶠ t in 𝓝[>] 0, rayPt (vertex k) σ t ∈ dom C` — the points just beyond
  the vertex are in the domain.  The complementary case is `DirChain C k σ` (the initial stretch
  lies on a horizontal chain edge).  Trichotomy becomes a dichotomy (`dirFree_or_dirChain`):
  there is no "exterior" case since the domain is the whole complement.
* `hitParam C v σ := sInf {t | 0 < t ∧ rayPt v σ t ∈ (dom C)ᶜ}`.  The set is nonempty because
  the ray leaves the box (at `t = R − σ·v.1`), so — unlike the interior theory — no
  boundedness/parity argument is needed for existence; `hit_of_initial`'s proof pattern gives:
  `0 < chordParam`, `chordEnd ∈ (dom C)ᶜ`, and the open chord `⊆ dom C`.
* `chordEnd_cases`: the far endpoint is on `C.set` (**finite chord**) or on the box perimeter
  `{|x| = R ∨ |y| = R}` (**box chord**); it is never on the open slit.
* `chordSet C k σ = segment (vertex k) (chordEnd C k σ)`; `IsHChordIn (dom C) y a b`
  (endpoints ∉ dom, open part ⊆ dom); `hchordIn_inter`: two chords are equal or meet only in
  common endpoints (the proof of `hchord_inter` unchanged, with `D` for the interior);
  `chords C`, `chords_finite`, `chords_ncard_le : (chords C).ncard ≤ 2 (m + 1)`.

### 2.2 Wrap‑around

A wrap‑around chord of the paper at height `y` is the pair (right box chord at `y`, left box
chord at `y`).  We do **not** introduce a `Chord` inductive with a `wrap` constructor as a set:
the two pieces are separate Euclidean chords (each separates on its own, cf. §3).  For the
*combinatorial* layer (§2.3) a chord record carries a kind tag:

```
inductive ChordKind | finite | boxRight | boxLeft | boxTop | boxBottom
```

(`boxTop`/`boxBottom` can only occur for a chord at height `±R`, i.e. never for a vertex chord,
so vertex chords are `finite | boxRight | boxLeft`; the general tags are kept for augmented
chords ending on the perimeter.)  The "full line" case of the paper (a vertex whose both rays
escape, e.g. the topmost vertex) is the pair of its left and right box chords.

### 2.3 The double boundary ∂C, combinatorially

As planned, a *side of an edge* is `(edge index k < m, side bit b : Bool)` with
`b = true` meaning the left side when walking from `vertex k` to `vertex (k+1)`.  A *chord
endpoint on ∂C* is `(k, b, y)` with `y` between the heights of the endpoints of edge `k`; its
Euclidean meaning is the unique point of edge `k` at height `y` (for a non‑horizontal edge;
`Visibility.edgeX`‑style formula `xAt`) — for a horizontal edge the endpoint is a vertex and
`y` is the edge's height, and the point is determined by the vertex index instead, so we use

```
structure BEndpoint where   -- a point of the double boundary
  edge : ℕ            -- k < m, edge of the chain
  side : Bool
  y    : ℝ
  atVertex : Option Bool   -- none: interior point of the edge at height y; some false / some true:
                           -- the start / end vertex of the edge (needed for horizontal edges and
                           -- for null chords at local extrema)
```

The clockwise walk around ∂C (paper Fig. 2.2/2.3, "as one would speak of the left and right
sides of a snake") is the cyclic sequence: right sides of edges `0, 1, …, m−1` (in that order,
each traversed from `vertex k` to `vertex (k+1)`), the endpoint `vertex m` (the "turn"), then
left sides of edges `m−1, …, 0` (each traversed backwards), then the endpoint `vertex 0`.  A
position on ∂C is thus linearly ordered by `(side, k, position along the edge)` once we cut the
cycle at the companion pair of `vertex 0`; this order is what "canonical enumeration" and
"double identification" (paper §2.4) sort by, and it is computable from `(k, b, y)` with one
comparison of `y` against the edge's orientation.

Companions and duplicates (paper p. 490): a vertex `k` (`0 < k < m`) has the two companion
copies `(k−1, b, ·)`/`(k, b, ·)` on each side — in this representation the *same* vertex point
is addressed as the end of edge `k−1` or the start of edge `k` on the same side, and as such
"belongs" to two consecutive arcs; a local extremum receives its null chord as the pair of the
two addresses on the inside of the turn, and a chain endpoint (`k = 0` or `k = m`) has its two
companions `(0, true, ·)` and `(0, false, ·)` (resp. for edge `m−1`) which are adjacent in the
cyclic order.  This is the combinatorial reading of Fig. 2.2 and needs no geometry.

Euclidean meaning of a *side*: the points `offset (vertex k) (vertex (k+1)) t (σ δ)` for small
`δ > 0` (`Jordan.offset`, `edge_side_component`): the left side for `σ = 1`, the right side for
`σ = −1`.  A chord `c` with endpoint `q` on edge `k` "arrives on side `b`" iff the open chord
near `q` lies on that side: for a horizontal chord arriving from the right at an interior point
of a non‑horizontal edge this is decided by the sign of `det (vertex k) (vertex (k+1)) (q + (1,0))`,
a constant‑time orientation test (the paper's "local orientation of the hit", p. 506/514).

### 2.4 Arc structure of a region

A region `U` of a submap `S` (a component of `dom C \ ⋃S`) has a boundary walk which is an
alternating cyclic sequence of *chords of `S`* and *arcs*, where an arc is one of
* a **chain arc**: a maximal piece of one side of ∂C between two chord endpoints, given by its
  first and last `BEndpoint` (both on the same side; the piece may pass through several
  vertices, i.e. several edges — this is the paper's arc‑structure `(e₁, e_t, side flag)` pointing
  into the input table, p. 497);
* a **box arc**: a piece of the perimeter between two box‑chord endpoints (or the slit top),
  given by its two endpoints in the perimeter's cyclic order;
* a **slit arc**: one side of the slit (occurs only in the two regions adjacent to the slit).

Because every chord separates and the dual graph is a tree, a region's walk is a *single* cycle
(no holes), and the paper's Lemma 2.2 holds: reading the walk counter‑clockwise (w.r.t. the
region), the chain arcs are traversed clockwise along ∂C and occur in clockwise ∂C‑order.

Normal form (§2.4 of the paper) in this model — memory layout sketch (all arrays indexed by
small naturals, real coordinates only in the `y` fields):

```
ChordRec   : kind : ChordKind; y : ℝ; endA endB : BEndpoint ⊕ BoxPoint;
             arcs : up to 4 arc indices (≤ 2 per endpoint); treeEdge : ℕ
ArcRec     : first last : BEndpoint (chain arc) | box/slit tags; region : ℕ; nonnull : Bool
ArcSeqTable: arcs sorted by the ∂C cyclic order (two linear runs: right sides then left sides)
TreeNode   : region id; adjacency list of ChordRec indices; weight : ℕ
Decomp     : binary tree over chords (centroid decomposition), for conformal submaps
```

Double identification of a point `q` of edge `k` = binary search in the arc‑sequence table
first on `(side, k)` then on `y`.

## 3. Lemma 2.1 in this model (`Chazelle/Chain/Separation.lean`)

**Statement (Euclidean form, exactly as `Visibility.chord_separates`).**  For `S ⊆ chords C`,
`c ∈ S`, and `z ∈ c ∩ dom C`:
```
∃ ε₀ > 0, ∀ ε, 0 < ε → ε < ε₀ →
  (z.1, z.2 + ε) ∈ freeOf C S ∧ (z.1, z.2 − ε) ∈ freeOf C S ∧
  connectedComponentIn (freeOf C S) (z.1, z.2 + ε) ≠ connectedComponentIn (freeOf C S) (z.1, z.2 − ε)
```
where `freeOf C S = dom C \ ⋃₀ S`.

**Proof (uniform for finite and box chords).**  Every point `q ∈ (dom C)ᶜ` has an *anchor
path*: a vertex list inside `(dom C)ᶜ` from `q` to the slit top `(top.1, R)`:
* `q` on chain edge `k`: `q → vertex (k+1) → … → top` (or backwards) then `→ (top.1, R)`;
* `q` on a side of the box: `q → (q.1, R) → (top.1, R)` if `|q.1| = R`, else
  `q → (R, q.2) → (R, R) → (top.1, R)`;
* `q` on the slit: `q → (top.1, R)`.
The closed walk for the chord `c = [a, b]` is `b, anchor(b)…, (top.1,R), …anchor(a) reversed, a`
followed by the closing edge `a → b = c`.  Its boundary lies in `(dom C)ᶜ ∪ c`, the chord is its
only non‑obstacle edge, and `Jordan.parity_flip` (valid for *any* vertex list) gives the parity
flip across `c` at `z`.  Constancy of `parity Γ` on components of `freeOf C S` (which avoid
`Γ.boundary`) finishes exactly as in `Visibility.chord_separates`.  This is the model‑(B)
argument of the plan: box sides close the walk instead of the point at infinity.

Corollary ("regions are closed under visibility", paper p. 502): no chord of `chords C` joins the
two pieces of ∂C cut by `c` — because a chord joining them would have to cross `c`, which two
horizontal segments cannot do (`hchordIn_inter`).

Consequences proved (generic, `Chain/Submap.lean`, `Chain/DualTree.lean`): exact splitting
`regionsOf_insert`, the count `ncard_regionsOf : (C.regionsOf S).ncard = S.ncard + 1`, and the
tree part of Lemma 2.2, `dual_isTree : (C.dualTree S).IsTree` with `S.ncard` edges.

## 4. Reading off the interior map of a closed polygon (Phase 5 interface)

Puncture `P` at edge `e₀`: `C := ⟨P, (e₀ + 1) % n, n − 1, _, _⟩` (all edges but `e₀`;
`missingIdx C = e₀`).  Let
```
interiorChords P C := { chordSet C k σ | k ≤ n − 1, σ = ±1, DirInterior P (edgeIdx C k) σ }
```
(the chain chords issued in the *locally interior* directions of `P`, `Visibility.DirInterior`).

**Restriction lemma — PROVED** (`Chazelle/Chain/Restrict.lean`, with
`C = puncture P hn e₀`, `hn : 3 ≤ P.n`):
```
theorem freeRegion_eq (hP : P.Simple) (he : e₀ < P.n) :
    Visibility.freeRegion P =
      (puncture P hn e₀).freeOf (interiorChords P hn e₀) ∩ (P.filled \ P.boundary)

theorem regions_eq (hP : P.Simple) (he : e₀ < P.n) :
    Visibility.regions P =
      {U | ∃ z ∈ (puncture P hn e₀).freeOf (interiorChords P hn e₀) ∩ (P.filled \ P.boundary),
        U = connectedComponentIn
          ((puncture P hn e₀).freeOf (interiorChords P hn e₀) ∩ (P.filled \ P.boundary)) z}
```
together with the chord‑level facts `dirFree_of_dirInterior`, `chordParam_le`,
`chordSet_subset_chain` and `chainChord_inter_interior :
C.chordSet k σ ∩ (P.filled \ P.boundary) = Visibility.openChordSet P (C.edgeIdx k) σ`.
Proof (as formalised): for `DirInterior P i σ` the `P`‑chord and the `C`‑chord from `P.vtx i` start with
the same interior stretch; the `C`‑hit parameter is `≥` the `P`‑hit parameter (`C.set ⊆
P.boundary`); if they differ, the `P`‑hit is a relative‑interior point of the non‑horizontal edge
`e₀` (a hit at a vertex of `e₀` is a hit of `C`; a horizontal `e₀` is met first at a vertex), the
ray crosses `e₀` transversally, and beyond it the ray is exterior until the `C`‑hit
(`parity_flip` on `P`).  Hence `chordSet P i σ = chordSet C k σ ∩ P.filled` and
`chordSet C k σ ∩ (P.filled \ P.boundary) = openChordSet P i σ`.  Chain chords in non‑interior
directions are not in `interiorChords`, so they do not cut the interior.  Set‑theoretically
the interior regions are then the components of the intersection.  Algorithmically: keep the
chords of `V(C)` whose direction at their vertex is interior for `P` (a `det` test at the
vertex, cf. `Jordan.vertex_sector`), truncate each at its intersection with `e₀` (one segment
test), and the trapezoids of the interior map are the regions of the truncated family — each is
a `Visibility.IsTrap` trapezoid by `Trapezoid.lean`.  Note the interior map is *coarser* than
`V(C) ∩ int P`: a `C`‑chord issued in an exterior direction may pass through `e₀` into `int P`;
such chords are exactly "the chords that `e₀` would have blocked" and are discarded, not added.

## 5. Open obligations (Lemmas 2.1–2.4) — Lean‑style statements

Proved: Lemma 2.1 (`chord_separates`), exact splitting and `|S| + 1` regions, the tree part of
Lemma 2.2 (`dual_isTree`), the restriction lemma of §4.  Remaining:

* **Lemma 2.1, combinatorial corollary.**  For `c ∈ chords C` with endpoints `a, b ∈ C.set`
  (or on the box), and the two pieces `∂C₁, ∂C₂` of the double boundary walk cut at `a, b`:
  no chord of `chords C` has one endpoint in `∂C₁` and the other in `∂C₂`.  Lean shape:
  `∀ d ∈ chords C, d ≠ c → (d ∩ ∂C₁‑points).Nonempty → (d ∩ ∂C₂‑points).Nonempty → False`,
  where the pieces are defined through the `BEndpoint` order of §2.3.  (Euclidean core proved
  as `chord_separates` + `hchordIn_inter`; the combinatorial layer is not yet written.)
* **Lemma 2.2, orientation part.**  The tree part is `dual_isTree`.  The *orientation*
  statement (arcs of a region occur in clockwise ∂C‑order) needs the combinatorial walk of
  §2.4: `∀ U ∈ regionsOf C S, the list of chain arcs of U, read counter‑clockwise around U, is a
  cyclically increasing sequence in the ∂C order`.  Also not ported: the contraction half of
  `Visibility/DualTree.lean` (`SameRegion`, `sameRegion_iff_reflTransGen`,
  `subset_iff_reflTransGen`, lines 389–683), which is generic and can be ported by the same
  mechanical replacement (`regionsOf P` → `regionsIn D`, `Touches P` → `TouchesIn D`,
  `hP` → `hF hD hne`).
* **Lemma 2.3.**  `∀ γ, S conformal γ‑granular submap of V(C) → (regionsOf C S).ncard ≤ K₁ * (m / γ + 1) ∧ ∀ U ∈ regionsOf C S, #edges of U ≤ K₂ * γ` with explicit constants
  `K₁, K₂` (the paper hides them); requires the weight/granularity definitions on the
  normal‑form data of §2.4.
* **Lemma 2.4** (shielding) — a purely planar‑topology lemma about a disk with a diametral chord;
  in this model the disk is `dom C` cut along the double boundary; statement to be fixed together
  with Phase 3 (Lemma 3.2), where it is used.
* **Restriction lemma, data‑structure level** (Phase 5): the set‑level statement is proved; the
  algorithmic reading (which chain chords to keep, where to truncate) is described in §4 and
  must be connected to the normal‑form data of §2.4 once that exists.
* **Refactoring** (decided): replace `Visibility/Submap.lean` and the first part of
  `Visibility/DualTree.lean` by instances of `Chain/Submap.lean`/`Chain/DualTree.lean`.

## 6. Reuse of existing theorems, and what would become special cases

Reused as is (imported, not duplicated):

* `Jordan/Parity.lean`: `parity`, `parity_flip` (for *any* vertex list — the key tool),
  `parity_eq_of_isPreconnected`, `parity_eq_false_iff`, `crossInd_of_not_crosses`,
  `not_crosses_of_below`, `coordBound`, `abs_le_coordBound_of_mem_boundary`.
* `Jordan/Jordan.lean`: `filled_sdiff_boundary_connected`, `filled_compl_connected`,
  `boundary_subset_closure_interior`, `boundary_subset_closure_compl`, `mem_filled_iff`,
  `convex_fst_lt/gt`, `convex_snd_lt/gt`; `Jordan/Filled.lean`: `filled_subset_square`,
  `boundary_subset_filled`; `Jordan/Local.lean`: `simple_openEdge_not_mem_other`,
  `simple_edge_inter`, `prevIdx*`, `edge_prevIdx`; `Jordan/SegmentFacts.lean`:
  `isClosed_edge`, `mem_segment_of_vertical`, `fst_eq_of_mem_segment_vertical`.
* `Visibility/Ray.lean`: `rayPt`, `continuous_rayPt`, `transpose*`, `mem_transpose_boundary_iff`,
  `parityH`, `mem_filled_iff_parityH`.  `Visibility/Chord.lean`: `hseg`,
  `segment_horizontal_eq_hseg`, `rayPt_mem_segment`, `rayPt_not_mem_segment`,
  `eventually_not_mem_boundary`, `DirInterior`, `chord_spec`, `chordSet_eq_image`,
  `chordSet_eq_openChordSet_union`, `isHChord_chord`.
* `Existence/*`: `mod_add_one_mod`, `exists_rot_index`, `edge_subset_boundary`,
  `vtx_mem_boundary`.  `Geometry/*`: segments, `lerp`, `isBoundedSet_of_subset`.

Duplicated with a domain parameter (a later refactoring may unify them; each interior lemma is the instance
`D := P.filled \ P.boundary`, `F := chords P`, `hF := ⟨isOpen_filled_sdiff_boundary hP,
chords_finite P, (from chords_spec), (from exists_walk_parity_flip)⟩`,
`hD := filled_sdiff_boundary_connected hP`, `hne := filled_sdiff_boundary_nonempty hP`):

| interior (`Chazelle.Visibility`) | generic (`Chazelle.Chain`) |
|---|---|
| `IsHChord P y a b`, `hchord_inter` | `IsHChordIn D y a b`, `hchordIn_inter` |
| `hit_of_initial`, `hitParam_eq_of_first` | `Chain.hit_of_initial`, `Chain.hitParam_eq_of_first` (hit set = complement of the domain; existence from the box instead of from boundedness of `filled`) |
| `freeOf P S`, `regionsOf P S` and the 12 elementary region lemmas | `freeIn D S`, `regionsIn D S`, same names with `In` |
| `chords_snd_eq`, `chords_inter_subset_boundary`, `chord_sdiff_subset_freeOf`, `chord_sdiff_nonempty_isPreconnected` | `ChordSystem.snd_eq`, `.inter_subset_compl`, `.chord_inter_subset_freeIn`, `.chord_inter_nonempty_isPreconnected` |
| `chord_separates` | `ChordSystem.chord_separates_in` (the walk is a field of `ChordSystem`) |
| `halfDisk*` (7 lemmas) | identical statements, moved |
| `halfDisk_subset_freeOf_insert`, `subset_regionsOf_of_inter`, `exists_ball_chord`, `halfDisk_all`, `exists_halfDisk_subset`, `regionsOf_insert`, `ncard_regionsOf_insert`, `regionsOf_finite_ncard`, `ncard_regionsOf`, `regionsOf_finite` | `ChordSystem.*` with `regionsIn` (parametrised by the abscissa of `hseg` instead of the ray parameter) |
| `Touches`, `touches_*`, `DualAdj`, `dualGraph`, `dualTree`, `dualGraph_reachable*`, `dualTree_connected`, `edgeOf`, `edge_eq_edgeOf`, `dualGraph_edgeSet_subset`, `dualGraph_card_edgeSet_le`, `dualTree_card_edgeSet_le`, `dual_isTree`, `dualTree_card_edgeSet`, `dualTree_isAcyclic` | `TouchesIn`, `ChordSystem.touches_*`, `DualAdjIn`, `dualGraphIn`, `dualTreeIn`, `ChordSystem.dual*`, `edgeOfIn` |

Not duplicated: the vertex‑level chord existence (`Visibility.chord_spec` uses `DirInterior`
and the boundedness of `filled`; the chain version uses `DirFree` and the box) and the
trapezoid theory (`Trapezoid.lean`), which is specific to the interior map.

## 7. Formal status

All statements below are proved in `Chazelle/Chain/*.lean`, with no `sorry`; `#print axioms`
of the main results gives `[propext, Classical.choice, Quot.sound]`.  `C : Chain`,
`hP : C.P.Simple`, `k ≤ C.m`, `σ = 1 ∨ σ = -1`.

### `Chazelle/Chain/Basic.lean` (namespace `Chazelle.Chain`)

* `structure Chain := (P : Polygon) (s m : ℕ) (one_le : 1 ≤ m) (add_one_le : m + 1 ≤ P.n)`
* `edgeIdx k = (s + k) % P.n`, `vertex k = P.vtx (edgeIdx k)`, `chainEdge k = P.edge (edgeIdx k)`,
  `set = {p | ∃ k < m, p ∈ chainEdge k}`, `vertices`, `missingIdx = edgeIdx m`.
* `set_subset_boundary : C.set ⊆ C.P.boundary`; `isClosed_set`; `isOpen_compl : IsOpen C.setᶜ`;
  `set_bounded : IsBoundedSet C.set`; `compl_unbounded : ¬ IsBoundedSet C.setᶜ`;
  `vertex_mem_set (hk : k ≤ C.m) : C.vertex k ∈ C.set`; `edgeIdx_ne_missingIdx (hk : k < C.m)`;
  `missing_open_not_mem_set`.
* **`compl_connected (hP) : IsPreconnected C.setᶜ`**.
* `topIdx`, `top` (a topmost vertex), `snd_le_top_of_mem_set : p ∈ C.set → p.2 ≤ C.top.2`.
* `box r = {p | |p.1| < r ∧ |p.2| < r}` (open, convex, bounded); `radius = coordBound P + 1`;
  `set_subset_box`; `slitTop = (top.1, radius)`, `slit = segment top slitTop`,
  `mem_slit_iff : p ∈ C.slit ↔ p.1 = C.top.1 ∧ C.top.2 ≤ p.2 ∧ p.2 ≤ C.radius`;
  `obstacle = set ∪ slit`; `dom = box radius \ obstacle`.
* `isOpen_dom`, `isClosed_dom_compl`, `dom_bounded`, `dom_nonempty`,
  `mem_dom_iff : p ∈ C.dom ↔ p ∈ box C.radius ∧ p ∉ C.set ∧ p ∉ C.slit`.
* **`box_sdiff_set_connected (hP) (hr : coordBound C.P < r) : IsPreconnected (box r \ C.set)`**.
* **`dom_connected (hP) : IsPreconnected C.dom`**.

### `Chazelle/Chain/Chord.lean`

* `DirFree k σ := ∀ᶠ t in 𝓝[>] 0, rayPt (vertex k) σ t ∈ dom`;
  `DirChain k σ := ∀ᶠ t in 𝓝[>] 0, rayPt (vertex k) σ t ∈ set`.
* **`dirFree_or_dirChain (hP) (hk) (hσ) : C.DirFree k σ ∨ C.DirChain k σ`**;
  `dirFree_not_dirChain`.
* `hitSet v σ = {t | 0 < t ∧ rayPt v σ t ∈ domᶜ}`, `hitParam v σ = sInf (hitSet v σ)`;
  `hitSet_nonempty (hv : v ∈ box C.radius) (hσ)`;
  **`hit_of_initial (hv) (hσ) (ht₀ : 0 < t₀) (hint : ∀ t, 0 < t → t < t₀ → rayPt v σ t ∈ dom) :
  t₀ ≤ hitParam ∧ rayPt v σ hitParam ∈ domᶜ ∧ ∀ t, 0 < t → t < hitParam → rayPt v σ t ∈ dom`**;
  `hitParam_eq_of_first`.
* `chordParam k σ = hitParam (vertex k) σ`, `chordEnd`, `chordSet = segment (vertex k) chordEnd`,
  `openChordSet`.
* **`chord_spec (hk) (hσ) (h : DirFree k σ) : 0 < chordParam ∧ chordEnd ∈ domᶜ ∧
  ∀ t, 0 < t → t < chordParam → rayPt (vertex k) σ t ∈ dom`**.
* **`chordEnd_cases (hk) (hσ) (h) : chordEnd k σ ∈ C.set ∨ (chordEnd k σ).1 = σ * C.radius`**
  (finite chord / box chord; never the open slit).
* `chordSet_eq_image`, `chordSet_eq_openChordSet_union`, `mem_chordSet_cases`,
  `chordSet_inter_dom : chordSet k σ ∩ dom = openChordSet k σ`, `isPreconnected_openChordSet`,
  `openChordSet_nonempty`, `chordEnd_ne_vertex`, `chordParam_eq_of_first`.
* `structure IsHChordIn (D) (y a b) : lt : a < b, left_not : (a,y) ∉ D, right_not : (b,y) ∉ D,
  open_mem : ∀ x, a < x → x < b → (x,y) ∈ D`;
  **`hchordIn_inter`**: two horizontal chords of `D` are equal or meet only in common endpoints;
  `isHChordIn_chord`, `chordSet_eq_hseg`.
* **`chordSet_inter`**: two vertex chords are equal as sets or every common point is an endpoint of
  both.
* `chords = {S | ∃ k σ, k ≤ m ∧ (σ = 1 ∨ σ = -1) ∧ DirFree k σ ∧ S = chordSet k σ}`;
  `chords_finite`; **`chords_ncard_le : C.chords.ncard ≤ 2 * (C.m + 1)`**; `chords_spec`,
  `chords_isClosed`, `chords_snd_eq`, `chords_inter_subset_dom_compl`,
  `chord_inter_dom_nonempty_isPreconnected`.

### `Chazelle/Chain/Separation.lean`

* `funPoly W N` (polygon with vertices `W 0 … W (N-1)`), `GoodPath f L` (all segments
  `f i f (i+1)`, `i < L`, in `domᶜ`), `revPath`, `concatPath`, `goodPath_reverse`,
  `goodPath_concat`.
* `Anchorable q := q ∈ set ∨ q ∈ slit ∨ |q.1| = radius ∨ |q.2| = radius`;
  **`exists_anchor (hq : Anchorable q) : ∃ f L, f 0 = q ∧ f L = slitTop ∧ GoodPath f L`**
  (`chainAnchor` for chain points: `q, vertex j, …, vertex 0, vertex 1, …, top, slitTop`).
* `walkPoly a path M`, `walkPoly_edge_zero`, `walkPoly_edge_subset`, `walkPoly_boundary_subset`.
* **`exists_walk_parity_flip (ha : Anchorable a) (hb : Anchorable b) (hab : a.1 ≠ b.1)
  (hz : z ∈ segment a b) (hzd : z ∈ dom) : ∃ Γ : Polygon, Γ.boundary ⊆ domᶜ ∪ segment a b ∧
  ∃ ε₀ > 0, ∀ ε, 0 < ε → ε < ε₀ → (z.1, z.2+ε) ∉ Γ.boundary ∧ (z.1, z.2-ε) ∉ Γ.boundary ∧
  parity Γ (z.1, z.2+ε) ≠ parity Γ (z.1, z.2-ε)`**; `exists_walk_parity_flip_chord` for
  `chordSet k σ`.
* `freeOf S = dom \ ⋃₀ S`, `regionsOf S` (components); `isOpen_freeOf`, `freeOf_insert`,
  `regionsOf_empty (hP) : C.regionsOf ∅ = {C.dom}`.
* **Lemma 2.1: `chord_separates (hS : S ⊆ C.chords) (hc : c ∈ S) (hz : z ∈ c) (hzd : z ∈ C.dom) :
  ∃ ε₀ > 0, ∀ ε, 0 < ε → ε < ε₀ → (z.1, z.2+ε) ∈ C.freeOf S ∧ (z.1, z.2-ε) ∈ C.freeOf S ∧
  connectedComponentIn (C.freeOf S) (z.1, z.2+ε) ≠ connectedComponentIn (C.freeOf S) (z.1, z.2-ε)`**.

### `Chazelle/Chain/Submap.lean` (generic)

* `structure ChordSystem (D : Set Point) (F : Set (Set Point)) : Prop` with fields
  `isOpen : IsOpen D`, `finite : F.Finite`,
  `hchord : ∀ c ∈ F, ∃ y a b, IsHChordIn D y a b ∧ c = hseg y a b`,
  `walk : ∀ c ∈ F, ∀ z ∈ c, z ∈ D → ∃ Γ, Γ.boundary ⊆ Dᶜ ∪ c ∧ (parity flip at z)`.
* `freeIn D S = D \ ⋃₀ S`, `regionsIn D S`; elementary region lemmas; `regionsIn_empty (hD)
  (hne) : regionsIn D ∅ = {D}`.
* `ChordSystem.chord_separates_in` (Lemma 2.1, generic); half‑disk lemmas;
  **`ChordSystem.regionsIn_insert (hS : S ⊆ F) (hc : c ∈ F) (hcS : c ∉ S) : ∃ R ∈ regionsIn D S,
  c ∩ D ⊆ R ∧ ∃ R₁ R₂, R₁ ≠ R₂ ∧ R₁ ∪ R₂ = R \ c ∧ R₁ ∈ regionsIn D (insert c S) ∧
  R₂ ∈ regionsIn D (insert c S) ∧ regionsIn D (insert c S) = (regionsIn D S \ {R}) ∪ {R₁, R₂}`**;
  **`ChordSystem.ncard_regionsIn (hD : IsPreconnected D) (hne : D.Nonempty) (hS : S ⊆ F) :
  (regionsIn D S).ncard = S.ncard + 1`**; `regionsIn_finite`.
* Chain instance: **`chordSystem : ChordSystem C.dom C.chords`**;
  `regionsOf_insert`, **`ncard_regionsOf (hP) (hS : S ⊆ C.chords) : (C.regionsOf S).ncard =
  S.ncard + 1`**, `regionsOf_finite`, `regionsOf_chords_ncard_le : (C.regionsOf C.chords).ncard ≤
  2 * (C.m + 1) + 1`.

### `Chazelle/Chain/DualTree.lean` (generic)

* `TouchesIn D c U := ∃ z ∈ c ∩ D, z ∈ closure U`; `DualAdjIn`, `dualGraphIn D S`,
  `dualTreeIn D S := (dualGraphIn D S).induce (regionsIn D S)`, `edgeOfIn`.
* **`ChordSystem.touches_iff (hS) (hc : c ∈ S) : ∃ R₁ R₂, R₁ ≠ R₂ ∧ ∀ W ∈ regionsIn D S,
  TouchesIn D c W ↔ W = R₁ ∨ W = R₂`**; `ChordSystem.dualGraph_reachable`,
  `ChordSystem.dualTree_connected`;
  **`ChordSystem.dual_isTree (hD) (hne) (hS : S ⊆ F) : (dualTreeIn D S).IsTree`**;
  `ChordSystem.dualTree_card_edgeSet : Nat.card (dualTreeIn D S).edgeSet = S.ncard`;
  `ChordSystem.dualTree_isAcyclic`.
* Chain instance: `C.dualGraph S`, `C.dualTree S`,
  **`dual_isTree (hP) (hS : S ⊆ C.chords) : (C.dualTree S).IsTree`** (Lemma 2.2, tree part),
  `dualTree_card_edgeSet`, `touches_iff`.

### `Chazelle/Chain/Restrict.lean` (Phase 5 interface)

* `puncture P hn e₀ : Chain := ⟨P, (e₀+1) % n, n − 1, _, _⟩`; `puncture_missingIdx (he : e₀ < n) :
  (puncture P hn e₀).missingIdx = e₀`; `puncture_exists_index`, `puncture_exists_edge`,
  `mem_set_or_mem_edge`.
* `interior_subset_dom (hP) : P.filled \ P.boundary ⊆ (puncture P hn e₀).dom`.
* `dirFree_of_dirInterior (hP) (h : DirInterior P (C.edgeIdx k) σ) : C.DirFree k σ`.
* `chordParam_le (hP) (hk) (hσ) (h) : Visibility.chordParam P (C.edgeIdx k) σ ≤ C.chordParam k σ`;
  `chordSet_subset_chain : Visibility.chordSet P (C.edgeIdx k) σ ⊆ C.chordSet k σ`.
* `horizontal_flip (hP) (hj) (hz : z ∈ P.edge j) (hne : (P.vtx j).2 ≠ (P.vtx ((j+1)%n)).2) (hzu)
  (hzv) (hother) : ∃ ε₀ > 0, ∀ ε ∈ (0, ε₀), (z.1+ε, z.2) ∉ P.boundary ∧ (z.1-ε, z.2) ∉ P.boundary ∧
  ((z.1+ε, z.2) ∈ P.filled ↔ (z.1-ε, z.2) ∉ P.filled)` (from `parity_flip` on `transpose P`).
* `chordEnd_open_missing`: if the interior chord ends strictly before the chain chord, its far
  end is a relative‑interior point of `e₀`, on no other edge, and `e₀` is not horizontal.
* **`exterior_after_hit (hP) (he) (hk) (hσ) (h) (ht1 : Visibility.chordParam P (C.edgeIdx k) σ < t)
  (ht2 : t < C.chordParam k σ) : rayPt (C.vertex k) σ t ∉ P.filled`**.
* **`chainChord_inter_interior (hP) (he) (hk) (hσ) (h) : C.chordSet k σ ∩ (P.filled \ P.boundary)
  = Visibility.openChordSet P (C.edgeIdx k) σ`**.
* `interiorChords P hn e₀ = {c | ∃ k σ, k ≤ C.m ∧ (σ = ±1) ∧ DirInterior P (C.edgeIdx k) σ ∧
  c = C.chordSet k σ}`, `interiorChords_subset_chords`.
* **`freeRegion_eq (hP) (he : e₀ < P.n) : Visibility.freeRegion P =
  (puncture P hn e₀).freeOf (interiorChords P hn e₀) ∩ (P.filled \ P.boundary)`**;
  **`regions_eq`**: `Visibility.regions P` is the set of connected components of that
  intersection.
