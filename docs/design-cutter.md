# Finding E5: the walk correspondence of a kind-1 cutter piece (proposed clause for `CutterOK`)

Author: WP-E. Status: proposal for finding E5 (`design-chazelle-core.md` §10.q); the Lean specs
(`CutterOK` in `Chazelle/Core/SpecKernels.lean`) are the reference for the adopted form.

## Why it is needed

The Lemma 3.2 search descends the tree decomposition of the canonical normal form `N` of a
kind-1 piece `Cα`. At a node chord `k` of `N`, the two children are the leaves below and above
`k`. By `UpSideSpec`, these are the regions faced by the walk positions of `chainModel Cα` in the
cyclic key intervals `(lpos k, rpos k)` and `(rpos k, lpos k)`.

The pruning uses a chord `aa'` of the *host* model `M`, shot from an endpoint `a` of `k`. It
removes the candidates on one side of `aa'` — a key interval of `M`'s walk inside the piece. To
turn "prune this key interval of `M`" into "descend into this child", the search must know, for
each walk position of `M` inside the piece:

* the walk position of `chainModel Cα` with the same point and the same left sector;
* that this correspondence preserves the cyclic order.

The current clause (`arcSet = Cα.set`, `arcWt = Cα.m`) only equates point sets and counts. It
does not give orientation, side, or order.

## The clause

A new definition, placed in `Chazelle/Core/SpecKernels.lean` just before `CutterOK`. It uses
`Chazelle.Core.WalkEmbed.Agree` from `Chazelle/Core/WalkEmbed.lean`, so `SpecKernels` must
import `WalkEmbed`. Alternatively, move the three-line `Agree` definition to `SpecKernels` and
leave its lemmas in `WalkEmbed`.

```lean
/-- **The walk of a kind-1 piece** (finding E5).  The piece of the walk of `M` from the walk
vertex `s` to the walk vertex `e` traverses the chain `Cα` on one side, as consecutive walk
edges.  It agrees with the walk of `chainModel Cα` either along one stretch, or along two
stretches that meet at the top of `Cα` where the walk of `chainModel Cα` leaves up the slit
(walk vertex `2 m + 6`) and comes back down (walk vertex `6`). -/
def PieceWalk (M : Model) (Cα : Chain) (s e : WPos) : Prop :=
  s.hgt = 0 ∧ e.hgt = 0 ∧ s.edge < M.W.n ∧ e.edge = (s.edge + Cα.m) % M.W.n ∧
    ∃ g' : ℕ, g' < (chainModel Cα).W.n ∧
      (WalkEmbed.Agree M.W (chainModel Cα).W s.edge g' Cα.m ∨
        ∃ L₁, 0 < L₁ ∧ L₁ < Cα.m ∧ g' + L₁ = 2 * Cα.m + 6 ∧
          WalkEmbed.Agree M.W (chainModel Cα).W s.edge g' L₁ ∧
          WalkEmbed.Agree M.W (chainModel Cα).W ((s.edge + L₁) % M.W.n) 6 (Cα.m - L₁))
```

In `CutterOK`, the kind-1 conjunct

```lean
      (∀ i, i < q → pc i 4 = 1 → ChainWF P (c'.nreg ALLOC) c'.nmem (pc i 5) ∧
        ∃ Hs Cα N, ChainDescAt c'.nmem (pc i 5) (Qof P) Hs Cα ∧
        ... ∧
        M.arcWt (key (pc i 0) (pc i 1)) (key (pc i 2) (pc i 3)) = Cα.m))
```

gains one more conjunct, after the `arcWt` equality:

```lean
        ∧ PieceWalk M Cα ⟨pc i 0, pc i 1⟩ ⟨pc i 2, pc i 3⟩
```

## What the search uses

* **Piece ends are walk vertices** (`hgt = 0`). They are tested directly as candidates, together
  with the walk vertices of kind-0 pieces and, in the two-stretch case, the top of `Cα`.
* **Consecutive edges**, `e = s + m (mod n)`. The piece is the key interval `[s, s + m]` of `M`.
  Offsets `d ∈ [0, m]` address both walks.
* **`Agree`**. By `Agree.sidePt_eq`, `sideLeft_eq`, `sideAttach_iff` and `faces_iff`, positions at
  the same offset have the same point, the same left sector (except at the first vertex of a
  stretch) and the same faced sets. So:
  * a chord endpoint of `N` at offset `d` is an attachment in `M` at the corresponding position;
  * the child intervals of a node chord become offset intervals of the piece.
* **Two stretches**. When the piece passes the top of `Cα` on the slit side, the walk of
  `chainModel Cα` goes up the slit and around the box between the two halves. A node chord that
  ends on the box can separate the halves without separating anything in `M`. The search then
  runs on each stretch separately (two descents, cost doubled). Within one stretch, the child
  intervals and the key intervals of `M` align.

Nothing more is needed. In particular:

* the relation between the heights of the two models is implied by the equal points;
* the stretches do not wrap through the box: box points are not chain points, and `Agree` would
  fail there.

## Why WP-G can guarantee it

The arc-cutter of p. 501 (ii), built on p. 517 from the up-phase data (`gradeCtx`), returns as
kind-1 pieces maximal runs of the arc that lie inside a grade chain `C_{λ,j}` — a chain of
consecutive input vertices `v_a … v_b` whose canonical submap is stored in the context.

1. An arc of the host model `M` is a key interval of `M`'s walk. On the chain part it traverses
   input edges on one side: in the chain model of a chain of `Q` (up phase), the double boundary
   traverses the edges of the chain; in the interior model of `Q`, the walk is `∂Q`. A run of the
   arc covering the point set of `C_{λ,j}` with exactly `m` counted edges (the existing
   `arcSet`/`arcWt` clauses) visits `v_a, …, v_b` or `v_b, …, v_a` as consecutive walk vertices.
   The run starts and ends at walk vertices, because pieces are vertex-to-vertex; the cutter
   picks the vertex positions.
2. The walk of `chainModel C_{λ,j}` (`sideWalk`: box, slit down to the top, the tour of the double
   boundary from the top, slit up) traverses each chain edge once in each direction. Along the
   tour, two edges traversed in the same direction are consecutive, except where the tour:
   * turns around at the two chain ends — impossible inside a one-sided run, since the endpoints
     `v_a`, `v_b` are the run's ends;
   * crosses the top on the slit side — the tour ends at the top (vertex `2m + 6`) and restarts
     there (vertex `6`).

   So the run agrees, vertex by vertex, with one stretch of the tour, or with two stretches split
   at the top (`L₁` = offset of the top in the run). `g'` is the tour position of the directed
   first edge of the run; it is computed from the chain descriptor (`sideS`, `tpos` of
   `Chazelle.Core.WalkEmbedChain` give exactly this arithmetic).
3. Down phase (host curves `R*`). The same holds when the host walk traverses the input edges of
   `C_{λ,j}` without subdividing them. If `R*` subdivides an edge of `Q` at a symbolic point, the
   run's walk edges are not the chain's edges and `arcWt ≠ m`. The existing clauses already force
   the cutter to end pieces at such points (as kind-0 pieces), so `PieceWalk` adds no new
   obligation there. WP-G/WP-M should confirm this when they build the down-phase cutter.
