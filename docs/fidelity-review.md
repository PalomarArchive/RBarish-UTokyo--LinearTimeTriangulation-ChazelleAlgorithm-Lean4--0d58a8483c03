# Fidelity review of `Challenge.lean`

Reviewer: independent (did not write the specification); read-only review.
Object reviewed: `Challenge.lean` as frozen after this review (line numbers below refer to the version reviewed; the definitions are byte-identical to `Chazelle/Spec.lean` lines 53–289, checked with `diff`).
Reference: Theorem 4.3 of Chazelle, *Triangulating a Simple Polygon in Linear Time*, DCG 6 (1991) (journal p. 521 / PDF p. 37, confirmed against the page image), in its triangulation conclusion and read for an exact real RAM; plus the model/degeneracy remarks on PDF pp. 1–6 and the lemma map `docs/paper-lemma-map.md` §§1–2.

## Verdict

**ACCEPT WITH ADVISORY CHANGES.**

No BLOCKING issue was found. The formal statement `Chazelle.LinearTimeTriangulation` (lines 256–260) says exactly what the triangulation conclusion of Theorem 4.3 says for an exact real RAM, with the program and the constants chosen before the polygon, the standard (un-weakened) notion of simple polygon with every degeneracy admitted, the standard notion of a conforming triangulation on the input vertices, and an exact real RAM whose natural words are bounded at every visited configuration and whose every instruction (input reads and the final `halt` included) is charged. Relative to the paper's Theorem 4.3 the Challenge is deliberately stronger (all degeneracies, bounded words, a fixed and rather spartan instruction set) and narrower only in the announced sense that it asks for the triangulation and not for the visibility map. The advisory items are documentation and one dangling file reference.

Sanity checks compiled against `Chazelle.Spec` during the review (scratch file since deleted): `Simple → 3 ≤ n`; `det a b c ≠ 0 → a ≠ b ∧ a ≠ c ∧ b ≠ c`; `validTriangle t → t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2` (no `Simple` needed); for `p ∈ P.boundary`, `IsBoundedSet (connectedComponentIn P.boundaryᶜ p)` (the component is `∅`); the instance `TopologicalSpace Point` is `instTopologicalSpaceProd` by `rfl`; `RunsWithin [Instr.halt] P 0 1 []` holds for every `P` (so `RunsWithin` is satisfiable); `Challenge.lean` compiles with only the expected `sorry` warning.

## Checklist

### 1. `Polygon.Simple` (lines 67–73) is the standard notion

Definition: `3 ≤ n` ∧ (vertices with indices `< n` are pairwise distinct) ∧ (for `i ≠ j`, both `< n`, `edge i ∩ edge j = commonEndpoints i j`), where `commonEndpoints i j` (lines 63–65) is the set of points that are an endpoint of edge `i` and an endpoint of edge `j`, and `edge i` (line 58) is the closed segment from `vtx i` to `vtx ((i+1) % n)`.

* **Distinctness** (line 72): yes, for all in-range indices. Together with line 73 this makes the closed polygonal curve `v₀ v₁ … vₙ₋₁ v₀` injective, i.e. a polygonal Jordan curve.
* **Adjacent edges** `i, i+1 (mod n)`: `commonEndpoints` is `{v_{i+1}}` (the other candidate coincidences `v_i = v_{i+1}`, `v_i = v_{i+2}`, … are ruled out by distinctness when `n ≥ 3`). So adjacent edges must meet in exactly their shared vertex. This **allows** collinear consecutive vertices (`v_{i+1}` strictly between `v_i` and `v_{i+2}`: the two segments meet only at `v_{i+1}`) and **excludes** overlapping collinear edges (a "spike", `v_{i+2}` on the open segment `v_i v_{i+1}`, gives an intersection that is a whole segment).
* **Non-adjacent edges** (`n ≥ 4`): `commonEndpoints` is empty (by distinctness), so the edges must be disjoint. This excludes proper crossings and also **self-touching**: a vertex `v_k` in the relative interior of a non-incident edge `i` lies in `edge i ∩ edge k` but not in `commonEndpoints i k`, because `v_k ≠ v_i, v_{i+1}` by distinctness. Endpoint-to-interior touching between *adjacent* edges is the spike case above, also excluded.
* **`n ≥ 3`** (line 71): yes. For `n = 3` all three pairs of edges are adjacent, and a collinear triple is excluded (e.g. `v₁` between `v₀, v₂` makes `edge 0 ⊂ edge 2`, so `edge 0 ∩ edge 2 = edge 0 ≠ {v₀}`), so `Simple` triangles are exactly nondegenerate triangles.
* **No general position**: nothing about `y`-coordinates, horizontal edges, or collinearity of non-consecutive vertices is assumed. Horizontal edges, equal heights, several vertices on one line are all admitted as long as the curve is injective. So the paper's distinct-heights assumption is not carried over: the statement is not weakened by any general-position hypothesis.
* **Note on "vertices"**: `n` counts list entries, so a 180° vertex is a vertex; the triangulation must then have `n − 2` triangles and (see §3) must use it. This is the intended reading and matches the paper's "without adding any new vertices" (p. 485).
* **Satisfiable**: the unit square `[(0,0),(1,0),(1,1),(0,1)]` satisfies all three conjuncts (opposite sides disjoint, adjacent sides meet at the corner). Not proved in Lean here (it needs segment-intersection arithmetic) but checked by hand; `n = 4` was checked by `decide`.
* Nothing depends on `(i+1) % 0`, since `n ≥ 3`.

Conclusion: `Simple` is exactly the standard notion of a simple polygon given by its vertex list, with collinear consecutive vertices allowed, and it is not weakened in any way I could find.

### 2. `Polygon.filled` (lines 75–78)

`filled = boundary ∪ {p | IsBoundedSet (connectedComponentIn boundaryᶜ p)}`.

* **Topology**: `Point` is `abbrev ℝ × ℝ` (line 27); instance resolution yields `instTopologicalSpaceProd` (checked by `rfl`), i.e. the ordinary product topology on the plane; `connectedComponentIn` and `interior` are Mathlib's.
* **`connectedComponentIn F x = ∅` for `x ∉ F`**: for a boundary point the component is `∅`, which is bounded, so such a point is in the second set anyway. The explicit `boundary ∪` is therefore redundant but harmless; it makes the intent clearer to a reader who does not know that Mathlib convention. No problem.
* For `p ∉ boundary` the second set says: the connected component of `p` in the open set `boundaryᶜ` is bounded. For a Jordan curve this is exactly "p is in the interior region", so `filled` is the closed region bounded by the polygon (boundary plus bounded complementary components). The definition does not presuppose the Jordan curve theorem, which is appropriate for a statement file.
* **`IsBoundedSet`** (lines 38–40): "contained in some square `|x|,|y| ≤ R`" is equivalent to metric boundedness in the plane. Correct.

### 3. `Polygon.Triangulates` (lines 94–103)

* **Count** (line 99): `T.length + 2 = n`, i.e. exactly `n − 2` triangles. Correct and, combined with conformity (below), it forces every one of the `n` vertices to be used (for a conforming triangulation of a simply connected region with all its vertices on the outer boundary the number of triangles is `B − 2`, `B` the number of vertices of the complex; `n − 2` triangles thus means `B = n`).
* **Validity** (lines 89–92, 98): indices `< n` and `det ≠ 0`. `det ≠ 0` implies the three points are pairwise distinct (checked in Lean) and hence, unconditionally, the three indices are pairwise distinct (checked in Lean; equal indices give equal points). So a triangle with a repeated index cannot slip through, and out-of-range indices (which `vtx` would send to the origin) are blocked before `vtx`'s default matters.
* **On the input vertices**: triangle corners are `vtx` of in-range indices. Correct.
* **Cover** (line 100): union of the closed triangles `= filled`. Correct.
* **Disjoint interiors** (line 101): `List.Pairwise` over the list gives the condition for every pair of positions `i < j`; the relation is symmetric so orientation is irrelevant. A **repeated triangle** (same triple or a permutation of it) gives the same `triSet`, whose interior is nonempty by nondegeneracy, so it violates this conjunct. Nothing degenerate slips through.
* **Conforming** (lines 102–103): `triSet s ∩ triSet t = convexHull ℝ (triVertices s ∩ triVertices t)`. `triVertices` are vertex *points* (line 84); under `Simple` points and in-range indices are in bijection, so "common vertices" by points is the right notion and it avoids having to identify `(i,j,k)` with its permutations. If no vertex is shared the hull is `∅` and the triangles are disjoint; one shared vertex: they meet in that point only; two: in the full common edge. Together with `det ≠ 0` this also rules out a vertex of one triangle lying in the relative interior of an edge of another (it would be in the intersection but not in the hull of common vertices unless the whole edge is common, in which case `s` would have three collinear vertices). So the list is a genuine simplicial triangulation of the region. This is exactly the conforming triangulation that Theorem 4.3 asks for.
* **Satisfiability**: for a nondegenerate triangle, `T = [(0,1,2)]`, `filled` is the closed triangle (`= triSet`), pairwise conditions are vacuous; for the unit square, the two triangles `(0,1,2),(0,2,3)` meet in the diagonal `convexHull{v₀,v₂}`. In general every simple polygon in this sense (collinear vertices included) admits a triangulation with `n − 2` triangles using all vertices (the classical diagonal/ear argument goes through with 180° vertices; a 180° vertex always has a diagonal for `n ≥ 4`). So `Triangulates` is satisfiable for every `Simple` polygon and the target is not vacuously false.

### 4. The machine (lines 107–250)

* **Instruction set** (lines 119–165): `halt`; naturals: `inputSize`, `constN`, `copyN`, `addN`, `subN` (truncated), `loadN`, `storeN`; reals: `constR` (integer literal), `copyR`, `addR`, `subR`, `mulR`, `divR` (faults on zero divisor, line 217), `loadR`, `storeR`; input: `readX`, `readY` (one coordinate of one vertex, index from a natural register); control: `jump`, `brLtN`, `brLtR`; output: `emit`. There is **no floor, no rounding, no ℝ→ℕ or ℕ→ℝ conversion, no hashing, no natural multiplication, no geometric or oracle primitive**. Equality tests are derivable from two `<` branches. This is an exact real RAM in the usual sense; it is if anything more restrictive than a textbook real RAM (no `ℕ × ℕ`, no `ℕ → ℝ`), which makes the Challenge *stronger*, not weaker — see §7.
* **Charging** (lines 246–250): `RunsWithin` asserts `k` non-`halt` instructions were executed and the configuration after them is at `halt`, and charges `k + 1 ≤ steps`. So every executed instruction, including every `readX`/`readY`/`inputSize`, and the final `halt` cost one step. Correct.
* **Faults** (lines 198–203, 216–218): pc out of range and division by zero give `none`; `run` (lines 230–232) propagates `none`; `RunsWithin` requires `run k = some c`, so a faulting run cannot satisfy the target. Correct. Falling off the end of the program is a fault, not a halt (`AtHalt`, line 235, requires an actual `halt`).
* **Word bound** (lines 237–239, 249): `WordsBounded W c` bounds every natural register and every natural memory cell (all addresses, quantified `∀`), and it is required at `run i initConfig` for **every** `i ≤ k` — initial, intermediate and final configurations. The program counter is bounded by the program length anyway, and the output list holds natural-register values so it is bounded too. Since memory addresses come from natural registers, a run can touch at most `W + 1` natural and `W + 1` real cells: `O(n)` words of `O(log n)` bits plus `O(n)` reals, the standard real-RAM accounting. Nothing lets a program hide unbounded information in naturals.
* **Real registers unbounded**: as intended for an exact real RAM, where only the natural words (counters and addresses) need a bound. A program can of course keep exact integers in reals and do arithmetic on them, but it cannot turn them back into naturals or addresses, so this gives no extra addressing power.
* **Input convention**: `inputSize` gives `n` (one charged instruction); `readX r a`/`readY r a` give one coordinate of vertex `nreg a`. Out-of-range indices return the origin via `vtx` (line 55). This cannot be exploited: a program already knows `n` and can already make the constant `0`; reading index `≥ n` reveals nothing. Deterministic and explicit.
* **Output convention**: `emit` appends `(nreg a, nreg b, nreg c)`; the final `output` must equal `out`, which must satisfy `Triangulates`. Explicit.
* **Initial configuration** (lines 185–189): pc `0`, everything `0`, empty output. Correct.
* **Jump targets** are literals (`jump l`, `brLtN … l`, `brLtR … l`); an out-of-range target faults on the next step. No computed jumps, so no self-modification or address tricks.
* **Determinism**: `step` is a function `Config → Option Config`, `run` iterates it; the run on a given `(prog, P)` is unique. The `noncomputable` marker only reflects real-number decidability and does not affect meaning.
* **Program fixed before the input**: `Program := List Instr` (line 168) is a finite object with no dependence on `P`; register names are literals, so a fixed program uses finitely many registers.

I could not find any way for a program to "cheat".

### 5. Quantifier order and bounds (lines 256–260)

`∃ prog C K, 0 < C ∧ 0 < K ∧ ∀ P, P.Simple → ∃ out, RunsWithin prog P (K*(n+1)) (C*(n+1)) out ∧ P.Triangulates out`. Program and both constants are chosen before the polygon; the word bound is `K·(n+1)` and the step bound `C·(n+1)`, the linear bounds of Theorem 4.3. Because the machine is deterministic, "∃ out" is the unique output of the unique run, so the formal statement says "the run … halts and outputs a triangulation", as the theorem docstring phrases it. `C, K : ℕ` with `0 <` matches "constants `C, K > 0`" of the theorem docstring (real constants are not needed).

### 6. Vacuity / triviality

* `Simple` is satisfiable (square; every nondegenerate triangle).
* `filled` is neither always empty nor everything: boundary points are in it, points of the unbounded component are not.
* `Triangulates` is satisfiable for the triangle (`n = 3`: one triangle, `filled` = closed triangle) and the square (two triangles sharing a diagonal), and for every simple polygon (§3).
* `RunsWithin` is satisfiable (the halt-only program, checked in Lean), and the initial configuration satisfies `WordsBounded` for every `W`.
* The statement is not trivially true: it requires exhibiting a concrete program and proving a uniform linear bound over all simple polygons, including all degenerate ones.
* The statement is not trivially false: no hidden contradictory conjunct was found; in particular the word bound `K(n+1)` accommodates `n` itself and all indices, and the halt is charged consistently.

### 7. Fidelity to Theorem 4.3

Theorem 4.3 (PDF p. 37): "It is possible to compute the visibility map of a simple polygonal curve, and, hence, a triangulation of a simple polygon, in linear time." The Challenge states the second, triangulation, conclusion for a closed simple polygon.

Faithful: the conclusion "a triangulation of a simple polygon in linear time" is rendered as a fixed program that, on every simple polygon, halts within `C(n+1)` steps with a genuine triangulation (the paper's own gloss, p. 485: "subdivide it into triangles without adding any new vertices"). The machine is the implicit model of the paper — exact comparisons and rational operations on coordinates, unit cost, index arithmetic on naturals, table lookup — made explicit (lemma map §1.1).

Ways the Challenge is **stronger** than the paper's claim (all deliberate and appropriate):
1. **Degeneracies.** The paper assumes no two distinct vertices share a `y`-coordinate (PDF p. 4) and discharges this by a one-sentence appeal to symbolic perturbation ([10], [31]); horizontal input edges are thereby excluded, and internally created horizontal edges are "tilted symbolically" with no rule given (lemma map §1.2). The Challenge admits equal heights, horizontal edges, collinear vertices and every other degeneracy consistent with simplicity, and demands a genuine (unperturbed) triangulation of the actual polygon.
2. **Word bound.** The paper never discusses word size; the Challenge bounds every natural register and memory cell by `K(n+1)` at every visited configuration.
3. **Instruction set.** The Challenge's machine has no natural multiplication or division, no ℕ→ℝ conversion and no floor; the paper's index arithmetic (padding to `2^p + 1`, grades, `2^{⌈βλ⌉}`, `μ^{2/3}` thresholds, the Lipton–Tarjan separator) must be simulated with addition, subtraction, comparison and precomputed tables, which is possible in linear time but is an extra burden on the prover.
4. **Closed polygon handled directly.** The paper treats non-closed curves and says a closed polygon is handled by "puncturing a little hole" with no details (PDF p. 13); the Challenge asks for the triangulation of the closed polygon outright.
5. **Explicit output.** The paper's triangulation is "easily derived" from the visibility map by citation to [6], [11]; the Challenge requires the triangles themselves, with count, coverage, disjointness and conformity all checked.

Ways the Challenge is **weaker/narrower** than the paper's claim:
1. It does not ask for the visibility map (the first half of Theorem 4.3), nor for the visibility map of a non-closed polygonal curve. This is announced in the file header ("the triangulation conclusion of Theorem 4.3") and in the theorem docstring, and is exactly the triangulation conclusion of Theorem 4.3. I find no other respect in which it is weaker.

### 8. Readability / auditability

Every definition has a docstring giving its ordinary meaning; the module docstring for the machine (lines 107–117) states the design constraints (exact arithmetic, division fault, no floor/rounding/hashing/geometric primitive). Minor points:

* The machine docstring does not say that there is no natural multiplication/division and no ℕ↔ℝ conversion. A reader comparing with a textbook real RAM might think this an oversight rather than a choice, or might wonder whether it silently weakens the claim (it does not; it strengthens it).
* `readX`/`readY` docstrings do not repeat that an out-of-range index yields the origin (it is documented at `vtx`, line 54, but the machine reader will look at line 154).
* `filled`'s docstring does not mention that the `boundary ∪` is redundant given Mathlib's `connectedComponentIn` convention; a reader checking the definition against Mathlib may briefly wonder whether boundary points are double-counted or whether the second set is ill-defined for them.
* `Triangulates`'s docstring does not say that the count `n − 2` together with conformity forces all `n` vertices (including 180° vertices) to be used. A reader could otherwise worry that a flat vertex may be skipped.
* `Chazelle/Spec.lean` line 12 refers to `scripts/check-challenge-sync.py`, which does not exist (`scripts/` contains only `gen_challenge.py`). This is in the Spec header, not copied into the Challenge, but it is a dangling reference in the trusted-file documentation.
* The theorem docstring (lines 264–267) agrees in substance with the triangulation conclusion of Theorem 4.3 for an exact real RAM.

### 9. Recommended changes

No BLOCKING items.

ADVISORY (clarity only; none changes the meaning of any definition):

**A1** (machine module docstring, lines 113–116). Replace

> `Real arithmetic is exact; division by zero is a fault that aborts the run.  There is no floor, no rounding, no hashing, and no geometric primitive: the only access to the input is reading one coordinate of one vertex.`

with

> `Real arithmetic is exact; division by zero is a fault that aborts the run.  There is no floor, no rounding, no conversion between naturals and reals, no hashing, no natural multiplication or division, and no geometric primitive: naturals support only constants, copy, addition, truncated subtraction, load/store and comparison, and the only access to the input is reading its size or one coordinate of one vertex.  (This is a deliberately minimal exact real RAM; it only makes the target harder.)`

**A2** (`readX`/`readY` docstrings, lines 154 and 156). Replace

> `` `rreg r := x`-coordinate of input vertex number `nreg a`. ``

with

> `` `rreg r := x`-coordinate of input vertex number `nreg a` (the origin if `nreg a ≥ n`, see `Polygon.vtx`). ``

and likewise for `y`.

**A3** (`filled` docstring, lines 75–76). Replace

> `The closed filled region: the boundary together with every point whose connected component in the complement of the boundary is bounded.`

with

> `The closed filled region: the boundary together with every point whose connected component in the complement of the boundary is bounded.  (For a point of the boundary Mathlib's `connectedComponentIn` is `∅`, which is bounded, so the explicit union with the boundary is redundant but harmless.)`

**A4** (`Triangulates` docstring, lines 94–96). Replace

> `` `T` triangulates `P`: exactly `n − 2` valid triangles on the vertices of `P` that cover exactly the filled region, have pairwise disjoint interiors, and are conforming (any two meet exactly in the convex hull of their common vertices). ``

with

> `` `T` triangulates `P`: exactly `n − 2` valid triangles on the vertices of `P` that cover exactly the filled region, have pairwise disjoint interiors, and are conforming (any two meet exactly in the convex hull of their common vertices).  The count together with conformity forces every one of the `n` vertices, including any vertex with a straight angle, to be a corner of some triangle. ``

**A5** (`Chazelle/Spec.lean`, line 12, outside the Challenge). Replace `` (the copy is checked by `scripts/check-challenge-sync.py`) `` with `` (the copy is produced by `scripts/gen_challenge.py`) `` or add the missing script.

**A6** (optional, `Simple` docstring, lines 67–69). Add one sentence: `` In particular a vertex may lie on the segment joining its neighbours (collinear consecutive vertices are allowed), but no vertex may lie on a non-incident edge and no two edges may overlap. ``

Applying A1–A4 requires editing `Chazelle/Spec.lean` and regenerating `Challenge.lean`; none of them alters any `def`.

---

## Disposition

Verdict accepted.  Advisory changes A1–A6 were applied word for word to the
docstrings in `Chazelle/Spec.lean`; `Challenge.lean` was regenerated by
`scripts/gen_challenge.py`; no `def`, `structure`, `inductive` or theorem
statement changed.  The build succeeded.  **The Challenge is now frozen.**

Frozen text: `Challenge.lean`, 283 lines, SHA-256
`312b58554e7377d81fb6a4c4e1d2d3613bdb9cb06f408f47b0c96f79e1a029e9`.
Any later change to `Chazelle/Spec.lean` or `Challenge.lean` must be recorded
here and restarts the review.

## Change record

Comments only: the module docstring of `Chazelle/Spec.lean` (single authoritative source; the
generator is not trusted for which theorem is proved; input/output contract summary) and the
module docstring of `Challenge.lean` (written by `scripts/gen_challenge.py`; plus a first-line
`-- GENERATED` comment).  The text from `@[expose] public section` to the end of each file is
byte-identical to the frozen version, so no definition, docstring of a definition, or statement
changed; `Checks/SpecIdentity.lean` confirms equal constants and docstrings, and `lake
comparator` re-judges the Solution.  New `Challenge.lean`: 296 lines, SHA-256
`56ff25fcbaabf0bd6787aaa83bcd1c0c1c2005984f3025d5628e404614b162bd`.

A later edit removed an internal cross-reference label from one sentence of the module docstring
of `Chazelle/Spec.lean` (comments only, before `@[expose] public section`).  The generated
`Challenge.lean` does not copy that docstring and is unchanged (SHA-256 as above); the new
`Chazelle/Spec.lean` has SHA-256
`93a01f0f71b4d411cf0de02ee68dc909cb98615342992cf6e7d91da6fc2e4795`.
