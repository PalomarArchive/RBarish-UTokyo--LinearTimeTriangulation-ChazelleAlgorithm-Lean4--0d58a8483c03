# Input/output contract of the target

This note states in words what `Chazelle.LinearTimeTriangulation` (`Chazelle/Spec.lean`, copied
into `Challenge.lean`) requires.  It explains the formal definitions; it adds nothing to them.
Where a sentence is a consequence rather than a definition, the proved theorem is named (the
companion validation theorems are listed in `acceptance-manifest.md` §§4–5).

Related notes: `unit-cost-convention.md` (what one step is, input/initialisation/output
costs), `resource-interpretation.md` (what the bound on natural words means),
`rational-interpreter.md` (the exact-rational interpreter), `trust-statement.md` (what is
trusted and what is checked).

## 1. The statement

```
LinearTimeTriangulation :=
  ∃ (prog : Program) (C K : ℕ), 0 < C ∧ 0 < K ∧
    ∀ P : Polygon, P.Simple →
      ∃ out : List Polygon.Triangle,
        RunsWithin prog P (K * (P.n + 1)) (C * (P.n + 1)) out ∧ P.Triangulates out
```

## 2. Input

1. **One boundary-ordered vertex list.**  The input is `P : Polygon`, i.e. `P.vertices :
   List (ℝ × ℝ)`, listing `v₀, …, vₙ₋₁` in the order in which the boundary visits them.  Edge `i`
   is the closed segment from `vᵢ` to `v_{(i+1) mod n}` (`Polygon.edge`); the boundary is the
   union of the `n` edges (`Polygon.boundary`).
2. **The first vertex is not repeated at the end.**  The closing edge `vₙ₋₁ → v₀` is implicit.
   A list that repeats `v₀` at the end has two equal vertices and is therefore not `Simple`
   (`Simple` requires pairwise distinct vertices), so nothing is promised for it.
3. **Either orientation.**  `Simple`, `filled` and `Triangulates` contain no orientation
   condition; counter-clockwise and clockwise lists are both accepted.  Reversing the list
   preserves `Simple` and transports triangulations (`simple_reversePoly_iff`,
   `triangulates_reversePoly`); the program must
   handle both orientations (the proof covers both: the clockwise case of the down phase is the
   mirror construction F-D7).
4. **Exact real coordinates.**  Coordinates are arbitrary real numbers, not floats or
   rationals; the machine reads them exactly (`readX`, `readY`) and computes on them with exact
   field operations.  Nothing is assumed about them beyond simplicity: equal `x`- or
   `y`-coordinates, horizontal and vertical edges, and consecutive collinear vertices are all
   allowed (there is **no general-position hypothesis**).
5. **Straight-angle vertices count and must be retained.**  A vertex lying on the segment
   joining its two neighbours is a vertex like any other: it counts towards `n = P.n`, the
   step bound `C·(n+1)` and the word bound `K·(n+1)` are in terms of this `n`, and the output
   must use it as a corner of some triangle.  The latter follows from `Triangulates` (exactly
   `n − 2` triangles, conformity) and is exported as a theorem: `Triangulates` is equivalent to
   `Triangulates` plus "every index `< n` occurs in an output triangle"
   (`triangulates_iff_triangulatesAll`).
6. **Smallest inputs.**  `Simple` requires `n ≥ 3`; a triangle (`n = 3`) must be answered with one
   triangle.  For every `n ≥ 3` there are simple polygons with `n` vertices, with rational
   coordinates (`exists_simple_polygon`, with the explicit family `parabolaPoly`).
7. **Nonsimple inputs: unspecified.**  The statement quantifies only over `P` with `P.Simple`.
   On any other list the program may do anything (fault, loop, emit garbage).  `P.Simple` is a
   promise about the input, not information available to the machine: the machine's only access
   to `P` is `inputSize` (the number `n`) and `readX`/`readY` (one coordinate of one vertex).

## 3. Output

1. **Output format.**  The output is the list of triangles emitted by `emit a b c`, in emission
   order: each is a triple of natural numbers `(a, b, c)` read as *indices* into the input list.
   The output of a run is exactly the `output` field of the final configuration (the
   configuration at the `halt`).  Corner order within a triple and the order of the triples are
   immaterial (`Triangulates` is invariant under both permutations: `triangulates_perm_iff`,
   `triangulates_triPerm_iff`).
2. **What a correct output is** (`Polygon.Triangulates`):
   * every triple has indices `< n` and non-collinear corners (`validTriangle`; so the three
     indices are distinct and the triangle is nondegenerate);
   * there are exactly `n − 2` triples;
   * the union of the closed triangles is exactly the filled region `P.filled` (boundary plus
     the bounded complementary component; for a simple polygon this is the closed region the
     boundary encloses: `filled'_eq_filled`, `simple_components`, `simple_frontier_filled`);
   * the interiors are pairwise disjoint;
   * conformity: any two triangles meet exactly in the convex hull of their common corners.

   Consequences proved as companion theorems: every input vertex is used (`usesAllVertices_of_triangulates`), every
   boundary edge is a side of exactly one triangle, every other side of exactly two, exactly
   `n − 3` diagonals, the dual graph is a tree (`count_cycleEdge`,
   `card_interiorSides`, `dualGraph_isTree`).
3. **No extra output.**  Everything emitted counts; there is no separate "answer" register.

## 4. Running time, space and uniformity

1. **Steps.**  `RunsWithin prog P W S out`: from `initConfig` the program executes `k`
   instructions without a fault, then sits at a `halt`, and `k + 1 ≤ S`; the `+ 1` charges the
   `halt`.  Each instruction costs one unit, including every `readX`/`readY`, every `emit` and
   every jump (`unit-cost-convention.md`).  `S = C·(n+1)`: worst-case linear time,
   deterministic (the machine is deterministic; there are no random or nondeterministic
   instructions).
2. **Natural words.**  At every configuration of the run, initial and final included, every
   natural register and natural memory cell is `≤ W = K·(n+1)`.  This is kept at full strength;
   its consequences (logarithmic-size words, linearly many accessible cells, finitely many
   registers) are in `resource-interpretation.md`.  Real cells are not bounded (exact real RAM;
   no claim about bit complexity of reals).
3. **Uniformity.**  The quantifier order `∃ prog C K, … ∀ P, …` makes the program and both
   constants independent of `P`, of its coordinates and of `n`.  The initial memory is fixed by
   the specification (`initConfig`: all registers and cells `0`, empty output), so there is no
   auxiliary advice: the program can learn about the input only through `inputSize`, `readX`
   and `readY`.  The only constants available to a program are the literals in its
   instructions: natural literals (`constN`) and *integer* real literals (`constR r z`,
   `z : ℤ`).  There is no floor, rounding, real↔natural conversion, hashing, natural
   multiplication/division or geometric primitive.

## 5. Which algorithms are accepted

**The formal target accepts any fixed program meeting the specification.**  It is the
triangulation conclusion of Chazelle's Theorem 4.3 as a statement about *some* deterministic
linear-time real-RAM program; an alternative deterministic linear-time triangulation algorithm,
if one were proved correct and linear on this machine, would also prove it.  The statement does
not, and cannot reasonably, say "this program is Chazelle's algorithm".

That the submitted program follows Chazelle's algorithm is a documented, inspectable claim
outside the compared statement.  It is not the paper's algorithm verbatim; the departures are
listed in `refinement-design.md` §7, the largest being that the down phase recurses only for
`n ≥ 2^30 + 2`.  The running-time bound is proved for this program and does not transfer to the
algorithm as the paper describes it.  The evidence:

* the named program and constants with the specification theorem about them
  (`Chazelle.Hardening.Program.chazelleProgram`, `chazelleC`, `chazelleK`,
  `chazelleProgram_correct`, safety `chazelleProgram_safe`) — the existential theorem
  is a corollary (`linear_time_triangulation_named`); the structured listing is
  `program-listing.txt`;
* the program is built (`Chazelle.Core.linear_of_core`) as
  `compile (seq s₁ s₂) 0 ++ [halt]` from the structured programs of the two stages — the
  visibility-map stage (`CoreStageSpec`: setup, up phase, down phase, output; Chazelle §§2–4)
  and the final stage (`FinalStageSpec`: visibility map → triangulation, Chazelle p. 521 with
  [6], [11]) — by the cost-exact compiler `Chazelle.Machine.Stmt.compile`
  (`Chazelle.Machine.runsWithin_of_exec`); refinement and cost accounting:
  `structured-refinement.md`, `time-accounting.md`, `degeneracies.md`;
* the map from the paper's constructions and lemmas to the formal declarations:
  `docs/paper-lemma-map.md` §7.

Known, disclosed deviations from the paper's presentation (none affects the statement): the
symbolic shear instead of the general-position assumption (D1), glue chords and the revised
granularity schedule, the sweep redesign for the box/slit chain model (S2), the three-label sweep
for ties at the top (F2), the mirror construction for clockwise input (F-D7); see
`docs/design-chazelle-core.md` §10 and `docs/fidelity-review.md`.
