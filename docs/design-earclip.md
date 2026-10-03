# Design: the polynomial-time ear-clipping triangulator (Stage 4)

Shared contract between the abstract algorithm (`Chazelle/EarClip/Abstract.lean`) and the RAM
implementation (`Chazelle/EarClip/Ram*.lean`).  Both sides must follow it exactly.

## The remaining polygon

The algorithm maintains the *remaining polygon* as a cyclic list of original vertex indices.

* Abstractly: a list `l : List ℕ` of distinct indices `< P.n`, in boundary order, of length `m ≥ 3`.
  The remaining polygon is `subPoly P l := Polygon.mk (l.map P.vtx)`.  Its vertex `j` is `P.vtx (l[j])`,
  its `n` is `l.length`.  Initially `l = List.range P.n`.
* On the RAM: a successor table in natural memory, `nmem x = next x` for every index `x` currently
  in the polygon (`next` follows the cyclic order of `l`), a start index `i` in a natural register
  (some index currently in the polygon), and the count `m` in a natural register.
  Initially `nmem x = (x + 1) % n` for `x < n` (set by one linear pass), `i = 0`, `m = n`.
  Removing vertex `j = next i` sets `nmem i := nmem j` and `m := m - 1`.
  The abstract list corresponding to the RAM state is `[i, next i, next (next i), …]` (length `m`),
  i.e. the list is always read starting from the register `i`.

All natural values stored are indices `< n` or counts `≤ n`; the word bound `n + 1` suffices (`K = 1`).

## The ear test at the corner `(i, j, k)` with `j = next i`, `k = next j`

With `a = P.vtx i`, `v = P.vtx j`, `b = P.vtx k` and the remaining polygon `Q = subPoly P l` (which
is simple, `Q.n = m ≥ 4`), the corner is an ear of `Q` exactly when (`Chazelle.Ears.isEar_iff`):

1. `D := det a v b ≠ 0`;
2. no *other* remaining vertex `P.vtx x` (`x ∈ l`, `x ∉ {i, j, k}`) lies in the closed triangle
   `convexHull ℝ {a, v, b}`.  Arithmetic test (`Chazelle.Geometry.mem_triangle_iff_bary`): `p` is in
   the closed triangle iff `D * det p v b ≥ 0 ∧ D * det a p b ≥ 0 ∧ D * det a v p ≥ 0`
   (each barycentric coordinate is `det(...)/D`; multiply through by `D²>0`, i.e. test the sign of
   `D * det(...)`);
3. the midpoint `c = lerp a b (1/2)` has odd crossing parity with respect to `Q`
   (`Chazelle.Jordan.parity Q c = true`), where the crossing bit of an edge `u → w` at `c` is
   `Chazelle.Jordan.crosses c u w`, i.e. (division-free)
   `(u.1 ≤ c.1 ∧ c.1 < w.1 ∧ (c.2 - u.2) * (w.1 - u.1) < (w.2 - u.2) * (c.1 - u.1)) ∨
    (w.1 ≤ c.1 ∧ c.1 < u.1 ∧ (c.2 - w.2) * (u.1 - w.1) < (u.2 - w.2) * (c.1 - w.1))`.
   The parity loop runs over all `m` edges `(x, next x)` of the remaining polygon.

The midpoint needs the real constant `1/2 = 1 / 2` (compute once by `constR 1; constR 2; divR`).

## The main loop

```
build successor table; i := 0; m := n
while 3 < m:
  j := next i; k := next j
  if earTest(i, j, k):
    emit (i, j, k); next i := k; m := m - 1        -- i stays
  else:
    i := j                                          -- rotate
emit (i, next i, next (next i))                      -- the last triangle
```

Termination measure: `m * (n + 1) + (number of rotations until the next ear)`; a bound that is
easy to state: every full circuit of `m` rotations finds an ear (`Chazelle.Ears.exists_ear`), so the
loop runs at most `n * (n + 1)` iterations, each costing `O(n)` steps; total `O(n³)`.  State the exact
constant you obtain.

## The abstract algorithm

`earClipStep (P) (l : List ℕ) : Option (Polygon.Triangle × List ℕ)` finds the first position `p` in
`l` (scanning from the head, i.e. from the register `i`) whose corner is an ear (by the arithmetic
test applied to `subPoly P l`), returns the triangle `(l[p-1], l[p], l[p+1])` (cyclically) and the new
list with `l[p]` removed, rotated to start at `l[p-1]` (so that the RAM state and the list agree).
`earClip (P) : List Polygon.Triangle` iterates while the length is `> 3` and finally emits the last
triangle.  Correctness: `P.Simple → WeakTriangulates P (earClip P)`, via
`Chazelle.Ears.weakTriangulates_clip` (ear clipping preserves weak triangulations of the remaining
polygon) and `Chazelle.Existence.triangulates_rotate`/`relabel` for the index bookkeeping, using the
invariant "the remaining polygon is simple and its indices are distinct original indices".
