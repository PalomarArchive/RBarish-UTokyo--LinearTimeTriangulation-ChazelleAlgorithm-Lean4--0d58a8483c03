# Independent faithfulness review of `Chazelle/Core/Spec*.lean`

Reviewer: independent (did not write the specs). Read-only review; no build run.
Scope: SpecBase, SpecNF, SpecRam, SpecKernels, SpecFacts, SpecMerge, SpecAssembly, SpecPhases,
against Chazelle 1991 (paper.txt), Spec.lean (trusted), and the library they reference.

## Summary verdict

**Not ready for implementation.** The top-level plumbing is sound: `linear_of_core`,
`core_of_phases`, `Meets.seq`, `Robust.frame`, `ShearInvarianceSpec`, `GoodShearExistsSpec` and
`FinalStageSpec` are true or correctly proved. The phase-level cost shapes match the paper's §4
arithmetic. But:

* One definitional bug makes the normal form of the **empty submap impossible** (`IsArc`, F = ∅).
  That falsifies `ArcsPerRegionSpec`, `GranularizeSpec`, `MergeSpec` and `BruteSpec`, and it
  makes `GradeRaw` unsatisfiable for many `n` (for example n = 4).
* The arc-cutter interface demands **exact** granularity `H γ` for every piece, while the paper
  says "at most". That makes `ShootCutSpec` unimplementable from the grade table.
* Several composability gaps remain:
  * the `NFWithin` vs `Robust` mismatch;
  * the up phase is not forced to process all grades;
  * the fusion shoots from box and slit points, which the shooter cannot take as origins;
  * the band/frame discipline gives callers no register preservation across oracle calls;
  * `TopIdxSpec` cannot be proved against the current `Chain.topIdx`.

## Findings

### F1 — BLOCKER — The empty submap has no valid normal form (`IsArc`, F = ∅)
*Location:* `SpecBase.lean:308-312` (`IsArc`: `(F = ∅ ∧ a = b)`), `SpecNF.lean:192-200`
(`ArcsOK`, third clause).
*Problem:* `sideInArc a a x ↔ x ≠ a` (`Chain/Sides.lean:1009`). So for F = ∅, `IsArc ∅ U a a`
holds for **every** `a ∈ [0, W.n)`: the cut conditions are vacuous, and the walk faces the single
region at every non-vertex key. `ArcsOK` has two relevant clauses:
* clause 3 requires an arc record with start key `a` for every such `a`;
* clause 2 forbids two records of one region with the same start key.

Together they require uncountably many records, so `IsNF M Q N` is false whenever `N` has no
chords, for both good models.

*Consequences (concrete):*
* `ArcsPerRegionSpec` (`SpecFacts.lean:65-68`) is **false**: with F = ∅ the arc set is infinite,
  so `.Finite` fails.
* The empty submap is the **only** γ-granular submap when `2m ≤ γ`, where `2m` is the number of
  counted edges:
  * the weight of the single region is `arcWt a a = 2m`;
  * any nonempty tree has a leaf, and contracting it gives weight `≤ 2m ≤ γ`, which violates
    `ContractionCond`.
* It follows that these specs are false:
  * `GranularizeSpec` (`SpecMerge.lean:101-112`). Counterexample: a chain model of a 2-edge
    chain, any valid 1-chord NF, and `γ = 4`.
  * `MergeSpec` (`SpecMerge.lean:119-140`), whenever the target `rd 6 ≥ 2(m₁+m₂)`. The Pre is
    satisfiable with naive oracles and trivial `X`.
  * `BruteSpec` (`SpecPhases.lean:354-361`), whenever `rd 2 ≥ 2·rd 1`.
* `GradeRaw` (`SpecPhases.lean:264-275`) cannot hold with `Λ ≥ 2` when some short last chain has
  `2·gradeLen ≤ gradeGran g`. Example: n = 4 gives a grade-1 last chain of 1 edge with
  `gradeGran 1 = 2`. So `gradeCtx O` is unusable exactly where the up phase needs it.
* Lemma 4.1's regranularization of small pieces (p. 517, "reset the granularity of each Sᵢ to γ")
  produces empty submaps, and these cannot be represented.

*Fix:* in the F = ∅ case fix the key, for example `F = ∅ ∧ a = 0 ∧ b = 0`, or define the
empty-map arc separately. Re-check `ArcsPerRegionSpec` (deg 0 gives 1 arc) and
`IsDecomp`/`decDepth` for K = 0.

### F2 — BLOCKER (for WP-G) — Cutter pieces must have *exact* granularity `H γ`
*Location:* `SpecKernels.lean:274-278` (`IsCanonicalNF … (H (rd c bCut 9)) 4`) and
`SpecPhases.lean:319-324` (`ShootCutSpec`, `H = cutGran`).
*Problem:*
* The pieces available from `gradeCtx` are grade chains of various grades `g ≤ ⌈log₂ γ⌉`. Each
  has granularity `gradeGran g = 2^⌈g/5⌉`.
* Granularity is not monotone, because condition (ii) is a lower bound. A `gradeGran g`-granular
  NF is therefore not a `cutGran γ`-granular one unless the two exponents coincide.
* That happens only for grades in one block of five. The two ends of a subarc need pieces of
  every small grade. Replacing those by single-edge (kind-0) pieces needs about `2^{5⌊L/5⌋}` of
  them (with `L = ⌈log₂ γ⌉`), far more than `G γ = κ(L+1)`.
* Recomputing an NF at the right granularity costs Ω(chords of the piece), which is also far
  more than `G γ`.

So `ShootCutSpec` is false for large γ. The paper (p. 517) says the pieces have "granularity
**at most** 2^⌈β⌈βλ⌉⌉", and Lemma 3.2 only needs that bound (leaf scan `O(h)`, depth `O(log γ)`).
*Fix:* in `CutterOK`, require `∃ γ' ≤ H γ, IsCanonicalNF (chainModel Cα) Q N γ' 4`, and ideally
store γ' in the piece record.

### F3 — MAJOR — `NFWithin` does not protect the region list area; kernel posts cannot feed `Robust` phase specs
*Location:* `SpecRam.lean:181-188`. The per-region offsets `m (m(B+5)+5r+1)` and `…+3` are not
bounded, so list entries at `m(B+7)+offset+t` may lie at or above `E`.
*Problem:*
* SpecPhases admits the gap ("review finding R3") and switches the phase specs to `Robust`.
* The kernel specs still export only `NFWithin`: `BuildNFSpec :149`, `DecompSpec :185`,
  `FuseSpec :60`, `RestoreSpec :89`, `GranularizeSpec :108`, `MergeSpec :136`.
* `Lemma41Spec`, `UpPhaseSpec` and `DownPhaseSpec` require `Robust (ALLOC) m (NFAt · h N)`,
  which cannot be derived from `NFWithin`. The composition WP-F → WP-J/M therefore has a gap.

*Fix:* add `∀ r < nRegions, off_arcs r + |arcs r| ≤ Σ ∧ off_chords r + |chords r| ≤ Σ` to
`NFWithin`, or state every kernel post as `Robust (c'.ALLOC) c'.nmem (NFAt · h N)`.

### F4 — MAJOR — The up phase is not required to process all grades; the down phase gets no usable oracle cap
*Location:*
* `SpecPhases.lean:152-155`: `UpPhaseSpec` post is only `X.holds …`.
* `:264-265`: `GradeRaw` only has `m h ≤ topGrade + 1`.
* `:280-281`: `cap = 2^(m h - 1)`.

*Problem:*
* `UpPhaseSpec (gradeCtx O)` is satisfied with `Λ = m h = 0`, which gives cap `2^(0-1) = 1` by
  Nat truncation. The docstring's "with all grades processed" is not enforced.
* `DownPhaseSpec X` therefore gets no guarantee that merges or oracles are callable. `MergeSpec`
  needs `γ₂ ≤ cap`. WP-M would have to recompute the up phase itself, which defeats the package
  split.
* Degenerate X in general is harmless for soundness (`core_of_phases` only needs some X), but
  here it breaks the intended modular proof.

*Fix:* in `UpPhaseSpec`/`DownPhaseSpec`, require `topGran P.n ≤ X.cap …` (or `2^p ≤ cap`), or
make `GradeRaw` demand `m h = topGrade P.n + 1`.

### F5 — MAJOR — The fusion needs rays from box and slit points; the shooter only accepts `SymPt` origins
*Location:*
* `Merge/Fusion.lean:152-155`: `J.fusion` shoots from `lend c`/`rend c` of **every** chord of
  S₁ ∪ S₂.
* `SpecKernels.lean:239,240-247`: `ShooterOK` origin `p : SymPt`.
* `SpecKernels.lean:319-326`: `OracleIface` query origin `SymPt`.

*Problem:* chords of chain models end on the box side `(±R, y_h)` or on the slit
`(x_top, y_h)`. Neither is a `SymPt`: `onEdge` needs an edge of Q, and the slit x belongs to a
different vertex than the height. `FuseSpec` must produce exactly `J.fusion …` (`:62-63`), which
includes `shoot J.whole (rend c) (-1)` from a box point (the last crossing of C₂). No available
oracle can compute this.
*Fix:* generalize the query origin to (height vertex, x-source ∈ {SymPt x, vertex x, +∞, −∞})
and extend `SignKernelSpec` accordingly. Alternatively, redefine fusion via shots from the vertex
end only and prove the equality.

### F6 — MAJOR — Band/frame discipline gives callers no preservation across calls
*Location:*
* `SpecPhases.lean:72` (`phaseBands = Icc 1 23`).
* `ShootCutSpec :321-324`, `Lemma41Spec :337`, `BruteSpec :355`: frames = `phaseBands`.
* `FuseSpec` `SpecMerge.lean:44-46`, `RestoreSpec :75-78`, `MergeSpec :120-123`: `∃ mk … ∀ sh Bs`,
  frame `Bf ∪ Bs`, with `Bs` chosen after `mk`.

*Problem:*
* After an inlined oracle or Lemma-4.1 call, the `Frame` guarantees nothing about any caller
  register in bands 1–23. This includes `bCore`, `bUp`, `bFuse` and the caller's handles.
* Callers with frame `phaseBands` may not use band 0 either. So `UpPhaseSpec`'s `KeepsCore {0}`,
  the fuse loop state, and similar state cannot be maintained using the specs alone.
* The specs are not literally false: `mk sh` can inspect the syntax of `sh`, use registers `sh`
  never mentions, and restore them. But that requires a syntactic frame lemma for `Exec` and
  defeats the modular band design (design doc §5).

*Fix:*
* Give oracles small band sets (`{bShoot, bOQuery, bSign}`, `{bCut}`).
* Add `Disjoint Bs Bf` hypotheses.
* Give `Lemma41Spec`/`BruteSpec` band sets that exclude `bUp`, `bCore`, `bDown*`.

### F7 — MAJOR — `TopIdxSpec` cannot be proved as stated; `BoxTransportSpec` and `ChainDescAt` depend on it
*Location:* `SpecFacts.lean:42-44`; `Chain/Basic.lean:242` (`topIdx := Classical.choose …`);
`SpecRam.lean:206` (the descriptor must store `C.topIdx`); `SpecFacts.lean:83-87`.
*Problem:*
* Nothing is known about which topmost index `Classical.choose` picks, so "`topIdx` is least"
  cannot be proved. A program cannot compute `C.topIdx` when the top height is attained twice,
  which happens for down-phase hosts R* with horizontal chord edges.
* `BoxTransportSpec` compares chains in different hosts. When there are ties, the two
  `Classical.choose`s may differ, which moves the box/slit insertion in `sideWalk` and changes
  walk-edge numbering. The spec is then unprovable.
* Ties do not arise for chains of Q (distinct heights), so the up phase is unaffected.

*Fix:* change `Chain.topIdx` to `Nat.find` (least index), as the docstring intends, and
re-check the chain library. Until then, mark TopIdxSpec as a pending library change rather than
a proof obligation.

### F8 — MAJOR — Fresh outputs of `CutterOK` and `ClusterSpec` need not lie below the new allocator
*Location:* `SpecKernels.lean:269` (only `c.ALLOC ≤ L`); `:362-363` (only `c.ALLOC ≤ rd' 4/5`).
*Problem:*
* The piece list `[L, L+1+7q)` and the cluster arrays may lie at or above `c'.ALLOC`. The next
  allocation (for example a shooter call inside Restore while it iterates over the pieces) may
  overwrite them.
* The caller cannot move `ALLOC` past them, because its own frame bounds the `ALLOC` growth by
  its step count and `L` is unbounded.
* The kind-1 piece handles `pc i 5`, `pc i 6` are also not required to be robust.

*Fix:* add `L + 1 + 7q ≤ c'.ALLOC` (resp. array ends `≤ c'.ALLOC`), and state the piece data as
`Robust (c'.ALLOC)`.

### F9 — MINOR — `MergeSpec` is asymmetric
*Location:* `SpecMerge.lean:130-132`: left `∃ γ₁ ≤ γ₂`, right exactly `γ₂`.
*Problem:* Lemma 3.5 is symmetric ("wlog"). In Lemma 4.1 and on R* the accumulated left part has
the larger granularity, so the right piece must first be regranularized up. That works through
`GranularizeSpec` (once F1 is fixed), at extra cost.
*Fix:* allow either side to carry the smaller granularity.

### F10 — MINOR — `SignKernelSpec` uses a fixed 2000-step budget
*Location:* `SpecKernels.lean:122`.
*Problem:* a limit-sign `det` of three `onEdge` points needs a degree-≤4 polynomial in ε after
clearing denominators, plus the denominator signs and index arithmetic for `(e+1) mod n`. It is
probably under 2000 steps, but there is no margin analysis.
*Fix:* `∃ κ`.

### F11 — MINOR — `StableAt` covers `SymPt` triples only
*Location:* `SpecBase.lean:144-147`.
*Problem:*
* Comparisons of walk keys (`Model.key`) on box and slit edges involve the non-`SymPt` points
  `(±R, ±R)` and `slitTop`, with `R = coordBound(C.P) + 1` depending on ε.
* On horizontal host edges, `param` is junk 0 for every height code.
* These are all reducible to `SymPt` y/x tests (R dominates every coordinate), but no spec says
  so. WP-A/WP-C must supply this reduction.

This is sound, but the reduction should be stated as a lemma obligation.

### F12 — MINOR — `NFAt` does not determine `N`
*Location:* `SpecRam.lean:154-177`.
*Problem:* `seq.length` and `lpar.length` are not stored, so posts of the form
`∀ N, NFAt … N → …` also range over truncated "junk" `N`. This is harmless today, because
consumers derive the lengths from `SeqOK`/`IsDecomp`. However, `DecompSpec`'s `N'.seq = N.seq`
(`SpecKernels.lean:186`) is then about arbitrary prefixes.
*Fix:* store the lengths in the header.

### F13 — MINOR — `HostOk` (≤ 64 items) and `HostFullDegSpec` are unverified constants
*Location:* `SpecPhases.lean:293, 304-306`.
*Problem:* a region of degree ≤ 4 has ≤ 5 arcs. Each arc may wrap past `v_{n-1}→v_0` or double
back (2–3 runs), and each chord contributes 2 points. 64 looks sufficient, but it is asserted
without derivation. The degree bound for hosts with equal heights is plausible, since at most
(#items + 1) points share a height.

### F14 — MINOR — Down-phase R* in the chain model
Regions of a *chain-model* submap that touch the box cannot be described as a `Host`, because
the box corners are not `SymPt`s. This is fine only if the down phase transitions to
`interiorModel Q` **before** the refinement recursion, as `DownPhaseSpec`'s output suggests. The
design doc should say this explicitly, because paper Lemma 4.2 is stated for chains.

## Items checked and found OK

* **`ShearInvarianceSpec`** (`SpecBase:193-195`) is true for every ε and P. The shear is a linear
  homeomorphism with det 1, so it preserves segments, boundary, bounded components, convex hulls,
  interiors and `det`.
* **`GoodShearExistsSpec`** is true:
  * every `SignFacts` component is the sign or zero-ness of a rational function of ε. This
    includes `onEdge` points on edges that are horizontal in P (denominator `ε(x_w−x_u)`).
  * horizontal edges of Q, and equal heights of distinct vertices, each occur for at most one ε.
    Distinct vertices differ in x or y.
  * `YlexAgree` holds for small ε.

  So all ε below the finitely many critical values are good. `StableAt` then gives the eventual
  sign, which is what the WP-A kernels compute.
* **`linear_of_core`, `core_of_phases`, `Meets.seq`, `Frame.trans/mono`, `Robust.*`** are sound.
  The CoreStage → Target composition is correct: output ⊆ triangulation of `Q` →
  `ShearInvarianceSpec` → triangulation of `P`, and the word constant accounts for `ALLOC ≤ C(n+1)`.
* **`FinalStageSpec`** is plausible and true in principle. The trap table is purely
  combinatorial. The final-stage tests are `det` signs (shear invariant) and `(y,x)`-lex vertex
  comparisons, which agree for P and Q by `YlexAgree`. It is quantified over every ε ≥ 0 with
  `YlexAgree`, which covers ε = 0.
* **`TablesReady`** pins `IsTrapTable Q T` exactly. The chord table of Q is necessarily empty
  (distinct heights), and the spec does not force a nonempty one.
* **Word bounds.** `Meets` requires `ALLOC + cost ≤ W`, so procedures storing values `O(cost)`
  (for example the 2^i table in setup, with κ ≥ 4) stay within W.
* **Grade arithmetic** is correct, including n = 3 (p = 1, top chain m = 2 with `topGran = 2 < 4`):
  * `topGrade = clog₂(n−1)`;
  * `gradeCount = (n−2)/2^g + 1 = ⌈(n−1)/2^g⌉`;
  * `gradeLen ≥ 1` for valid i;
  * grade p has one chain = the top chain.
* **Cost shapes:**
  * The Lemma 3.5 merge cost `(K₁+K₂+1)·F·G·(H+log m)` with F = κ(⌈log γ⌉+1)⌈(hγ²)^{1/3}⌉,
    G = κ(⌈log γ⌉+1), H = 2^⌈β⌈log γ⌉⌉, at γ = 2^⌈βλ⌉, gives per level λ²·2^{λ(1−1/5+1/75+2/15+1/25)}
    = λ²·2^{74λ/75}. With log λ levels this is `lemma41Nat` (matches p. 517 and
    `Cost.lemma41_exponent`).
  * The Lemma 3.6 query bound γ^{1/3}(m+1)^{2/3} and prep bound K log m match p. 516.
  * Up and down exponents −1/75 and −1/375 match `Cost/UpPhase`.
* **`decDepth D K = D·⌈log₂(K+1)⌉+1`** is a valid centroid-edge depth bound for degree ≤ D (each
  side ≤ (1−1/D)K).
* **`GranularizeSpec` semantics** (ignoring F1) are right. Worklist contraction at a node of
  degree < 3 keeps `DegLe D` (d + 2 − 2 ≤ D) and semigranularity, matching the corrected §3.3.
* **`FuseSpec` semantics** (ignoring F5) are right. Fusion cuts ⊇ old cuts, so arcs are subarcs
  and semigranularity is preserved.
* **`RestoreSpec`** (F ⊆ F', DegLe D, semigranular) matches Lemmas 3.2–3.4.
* **`sideBeta` at `topIdx ∈ {0, m}`** uses Nat junk (`vertex (0-1)`), but `sideS` is then
  independent of β, so this is harmless.
* **`IsDecomp`**, **`ChordSidesOK`**, **`RegionsOK`**, **`SeqOK`** look faithful to p. 498.
  IsHChordIn excludes zero-length chords, which is consistent.
* **`LocateSpec`** handles out-of-edge ("garbage") keys: a cyclic-wrap arc always exists.
* **Vacuity of `CorePhasesSpec`'s `∃ X`**:
  * `X.holds = False` makes `UpPhaseSpec` unsatisfiable;
  * `X.holds = True` makes `DownPhaseSpec` as hard as the whole problem.

  So no degenerate X trivializes the composition. The problem is only modularity (F4).
