# Independent review: merge-layer revision 2 (`docs/design-merge-v2.md`, `Core/SpecMergeV2.lean`)

Reviewer: independent, read-only. Build: `lake build Chazelle.Core.SpecMergeV2` succeeds (2470 jobs;
only unused-variable lint warnings); the file has no `sorry`/`axiom`.

## Verdict: **ADOPT WITH CHANGES**

The central mathematical claim (fusion + ≤ 5 glue chords is (γ+1)-semigranular under
`SharedGeneric`) survived every counterexample attempt, and the schedule/cost arithmetic is right.
The changes needed are to the RAM contracts (fold in the pending C6–C8/C10 fixes, which this
revision was supposed to consolidate) and to the down-phase discharge of `SharedGeneric` (O5), whose
argument in §3.4 is wrong. The fix for O5 is simple (see M2).

---

## Findings

### M1 (MAJOR): The V2 RAM contracts omit the pending C6/C7/C8/C10 fixes, and `FuseSpecV2` is unprovable without C8

* `SweepSpecV2`, `FuseSpecV2` and `MergeSpecV2` still take their inputs with `NFAt` instead of
  `NFWithin … ALLOC` (C7).
* The query list (`ChordListAt … (rd 8) L`) and the junction descriptors have unbounded handles (C7).
* `JunctionAt` has no `ChainWF`/`HostWF` (C8).
* The arc-start `ProperPos` fix (C6) and the up/down side spec (C10) are absent.

§9.8 of the core design says that the consolidated revision would be done together with this
redesign. It has not been done.

**Concrete falsity.** The post of `FuseSpecV2` asserts `IsNF` and `(γ+1)`-semigranularity of
`fusion ∪ glueChords`. The cap chord lies at the height of `capNear`, which is a host point.

* The host could contain an item `.pt (.onEdge e h)` with `h ≥ Q.n`. Such a host is allowed, since
  `JunctionAt` has no range check.
* Then that height is `(Q.vtx h).2 = 0`. This need not be a vertex height, so no NF record (`h < Q.n`,
  N1) can represent the chord, and the post fails while the pre holds.
* `FusionWeightSpec` takes `HeightsIn Q J.whole` as a hypothesis, and that is also not derivable from
  the pre of `FuseSpecV2`.

The old `FuseSpec` had the same hole via the shared chords, so this is not new, but V2 should close
it.

**Fix.**
* Add `ChainWF` (C8), or at least `HostWF (Qof P).n H`, to `JunctionAt`.
* Use `NFWithin` for all NF inputs, and bound the query-list and descriptor handles by `ALLOC`.
* Drop `HeightsIn` from `FusionWeightSpec`/`FusionDegSpec`. Neither argument uses it (see m1).

### M2 (MAJOR): The discharge of O5 / §3.4 is wrong, but an easy fix exists

The doc proposes junctions at `a'ᵢ`, `b'ᵢ` and argues that "a tie at `a'ᵢ` needs the chord `aᵢbᵢ` at
the height of the arc-neighbour of `a'ᵢ`, which makes `R` a one-arc triangle". Two problems:

* **(a) The tie does not force a one-arc triangle.** Take the arc `u → a'₁ → a₁` with `a'₁` below,
  and an augmented chord `a₁b₁` at height `u.y` that is not incident on `u`.
  * A "poker" (a long zig-zag piece of ∂Q) enters the triangle `u a'₁ a₁` from above.
  * `b₁` lies on the poker, and the second chord `[b₂, u]` is `u`'s vertex chord.
  * Then `R` has two arcs: `u a'₁ a₁` and the poker arc, which has up to γ edges.
  * `R` is not tiny, and the junction at `a'₁` has `u.y = w.y`, so `SharedGeneric` fails.
* **(b) The paper's degenerate choice fails too.** When `a₁` is itself a vertex (the typical case:
  vertex chords), the paper's convention is `a'₁ = a₁`. The junction neighbour `b₁` is then at the
  same height, so `SharedGeneric` fails again.

**Fix (cheap and makes O5 automatic).**
* Put every down-phase junction at a Q-vertex `x` whose two neighbours are also Q-vertices. With
  distinct heights of Q, `SharedGeneric` is then automatic. In practice, extend each T-piece by one
  full edge on each side (`a''a'ab b'b''`).
* Fold any run of β-vertices too short to contain such an `x` into the adjacent T-piece. A region has
  ≤ 5 arcs and ≤ 4 chords, so the pieces stay O(1) and can be computed directly (brute force).
* Record this as an explicit clause of `DownPhaseSpec`/WP-M, not as a risk. The "γ+2 under no two
  consecutive horizontal edges" fallback is then unnecessary.

### m1 (MINOR): `HeightsIn` is an unused hypothesis in `FusionWeightSpec` and `FusionDegSpec`

Neither the weight argument nor the degree argument uses it. Heights matter only for NF
representability, which is a `FuseSpecV2` matter (M1). Removing it strengthens both specs.

### m2 (MINOR): `SweepSpecV2` leaves the query direction unconstrained

`QueryOK` does not require `dirOf q.2.2` to point into the left sector of the walk position. Take a
position on the interior of an edge with the direction pointing to the other side of the chain:
* the `C_i`-local shooting must use the *companion* walk edge;
* the S₁ region there differs.

This is implementable by canonicalising the query, but it is an unnecessary burden, and the paper's
invariants (A)/(B) are stated for the natural direction only. Either add "the direction lies in the
position's left sector" to `QueryOK`, or state the canonicalisation in O3.

Also for O3:
* **Filter spurious hits.** Hits in the `C₂` model on `slit(C₂)`, for query heights above `top(C₂)`,
  must be discarded.
* **Redo the (A)/(B) proof.** It is written for query points that are exit-chord endpoints. With
  arbitrary extra queries (tops, `capOrigin`), it must be redone with subdivided arcs. This looks
  routine, and the cost term `L` covers it.

### m3 (MINOR): The degree sketch (§4, step 2) omits one case

"(α) or (β)" does not cover shared, top or cap chords that have both endpoints on one side.

These chords do not break "one Sᵢ region per run":
* horizontal chords of `S'` and of `S₁` are either equal or disjoint;
* a non-`S₁` chord whose endpoints are on side 1 has its open part inside a single `S₁` region;
* so the arcs on both of its ends face that region.

With this added, the sketch gives `2D + 13` as claimed. `FusionDegSpec` (existential `capF`) is
plausible, and nothing prevents `RestoreSpec` from returning to degree `D`:
* the glue chords are admissible and have vertex heights, so `FullDegLe D` covers
  `Full ∪ fusion ∪ glue`;
* restoration only adds chords.

### m4 (MINOR): Loose wording and an informal lower-bound claim in the doc

* **§2.1 (G4)** says that chain endpoints "are not glue points". This is false when an endpoint is
  `top(Cᵢ) ≠ top(C)`: in `Wᵢ` that endpoint is split around the box. The case is correctly covered
  by (G2)/(G3) and `topIdxs`; only the wording is wrong.
* **§3.2 ("c₀ ≥ 1 unavoidable")** is not demonstrated.
  * In the D1 example the arc `(6.5, 8)` has weight `2 = γ`, so the example proves nothing.
  * The "coil" scaling ignores other admissible cuts inside the near-side arc: inner-side vertex
    chords of near-arm vertices, and shots from the far arm at heights in `(v.y, near.y)`.
  * The claim is not load-bearing. Soften it to "we do not attempt c₀ = 0".

### m5 (NOTE, outside this proposal but it affects the claimed invariant): WP-M transition and extraction

The down-phase invariant at `λ = p` is said to follow "by (L) and (U)". This ignores the transition
from the top chain's chain model to the interior model (F14):
* an interior-model arc through the chain's missing edge joins two chain-model arcs;
* its weight can be up to `2γ + 1`.

This is a one-time constant (use `+12`, or cut at `v₀`/`v_M`), but it must be accounted for.

Similarly, in the down step, the chain model of `R*` misses a whole *edge* (the paper misses a
vertex). Chords at the height of that edge can pass through the gap, and their removal on
extraction could merge arcs. WP-M should choose the missing edge so that this cannot happen, for
example a non-horizontal Q-edge, and prove that extraction does not increase weights.

---

## Checked OK

1. **The D1 counterexample and its repair**, recomputed against `sideWalk`: 11 walk vertices, keys,
   sectors, cuts at 1.5/3.5/9, the weight-3 arc; cap chord `[(-0.5,1),(1,1)]` attached at 6.5 and 8.
   All correct.
2. **FusionWeightSpec (γ+1)** holds under `SharedGeneric` in every case I tried:
   * monotone versus extremum shared vertex;
   * `v = top(C)` (box at the outer copy, both halves cut by the shared chords);
   * tops of `Cᵢ` that are chain endpoints, or equal to `v`;
   * `S₁ = S₂ = ∅`;
   * chords ending on the box walls when the box moves to the other side (the wall endpoints stay
     cuts, because the fusion shoots from both ends);
   * a "poker" intruding into the cap triangle. Only the attachment at `capOrigin` is used, so this
     does not matter.

   Supporting points:
   * **The fusion never extends chords.** `end_mem_fusion` gives `d ⊆ c`, so the concern "chords of
     S₁ ending on C₁'s box that the fusion extends" does not arise.
   * **The cap chord always exists and is admissible.** `capOrigin` is an interior point of a
     non-horizontal edge, `near.x ≠ p.x` by simplicity, the height is `< top(C)`, and
     `shoot_mem_augChords` applies.
   * **Top chords exist even with ties and horizontal host edges.** With `topIdx = Nat.find` (F7), the
     least-index top has a strictly lower predecessor, or is index 0. So the horizontal direction away
     from its successor is free and lies in the slit-copy sector.
   * **R3 is benign.** Fused chords simply stop at `top(C)` / the slit foot.
3. **SharedGeneric** is automatic for chains of Q: `u`, `v`, `w` are distinct vertices by
   `m₁ + m₂ + 1 ≤ n`, and Q has distinct heights. For the down phase, see M2.
4. **Schedule lemmas** state what the doc claims: (R) `gradeGranV2_step`, (M), (L), (U) (1201), (O)
   (`+11`), and (C) (`γ'_λ + 1 ≤ 2^{λ-1}`, λ ≥ 7). All are proved and compile.
5. **Lemma 4.1 accounting.**
   * `j ≤ 2λ` pieces, reset to `γ'_{λ-1}` (legal by (M)), then `⌈log₂ j⌉ ≤ 1 + ⌈log₂ λ⌉` merge levels
     at +1 each. This is exactly (R), and the final target `γ'_λ` is admissible.
   * The oracle caps `γ₀ + 1 ≤ γ'_λ ≤ 2^{λ-1}` hold by (C).
   * `H`, `F` and `G` change by constant factors via (O) and (U).
6. **Down phase.**
   * ≤ 5 arcs + ≤ 4 chords per region (ArcsPerRegionSpec) gives ≤ 9 pieces, hence `k₀ = 8` merges.
   * `1201·2^x + 8 ≤ 2^{x+11}`.
   * The shifted index satisfies `⌈λ/5⌉ + 11 < λ` iff λ ≥ 15.
   * `DownRecurrence.le_sum` and `paper_form` use only `index ≤ λ − 1` and `index ≥ 1`.
   * `downStep_cost_le` needs `μ ≤ λ` (true for λ ≥ 14) and picks up a factor `2^{11·74/75}`.

   So the claim "constant factors only" is correct.
7. **The earlier defects are not reintroduced.**
   * F1/C1 (vacuity): the fused map is never empty, because the shared chords always exist.
   * C2: `QueryOK` requires the parameter to be in `[0,1)`.
   * F6: `bSweep = 24`; the band sets are extended consistently; `phaseBands`/`outBands` must grow as
     §7 says.
   * F8: outputs lie in `[ALLOC, ALLOC']`.
   * F9: the inputs are symmetric.
   * F5: queries are walk positions.
8. **SweepSpecV2 is sufficient for the fusion.** The fusion needs, for every Sᵢ endpoint, v-copy, top
   and `capOrigin` query, only the `C`-freeness flag and the attached record of `shoot C z σ`. With
   BuildNF and a dedup-sort, that yields `fusion ∪ glue` exactly. Only the `left` and `right` oracles
   are needed. The cost `(K₁+K₂+L+1)(F γ + log)` matches Lemma 3.1 plus the sort.

## Option 1 versus option 2 (opinion)

Option 2 is the better choice, and the proposal does not overstate option 1's cost.

* **Option 1 changes the chord system itself.** Null chords `{v}` do not separate the domain, so the
  proved `ChordSystem` facts break: `#regions = |F| + 1`, the dual tree, and `regionsIn`. Regions and
  arcs would need a walk-combinatorial redefinition, which ripples into the proved WP-B facts, the
  normal form and Locate (WP-C).
* **Option 1 also needs the walk embedding.** Its fusion weight proof needs the same walk-embedding
  lemma (O1) that option 2 needs. So option 1 saves no proof work there.
* **Option 2's extra cost is small:** ≤ 5 extra query points, the arithmetic already proved, and
  constant shifts in `Cost/*`.
* **Option 2's only real new obligation is `SharedGeneric` in the down phase.** It becomes trivial
  with the junction choice in M2.
