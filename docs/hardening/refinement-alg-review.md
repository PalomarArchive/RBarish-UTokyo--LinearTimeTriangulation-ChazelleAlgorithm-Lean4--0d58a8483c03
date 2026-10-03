# Review of the abstract model `Alg`

Files read: `Alg/MergeEv.lean`, `Alg/Merge.lean`, `Alg/L41.lean`, `Alg/Up.lean`,
`Alg/DownPiece.lean`, `Alg/DownRegion.lean`, `Alg/Down.lean`, `Alg/Run.lean` (all under
`Chazelle/Refinement/`); against the paper (§§3–4) as summarized in `docs/paper-lemma-map.md`
and the deviation table of `docs/hardening/refinement-design.md` §7.

Question asked for each definition: is it faithful; is it vacuous or trivially satisfiable (an
existential any algorithm meets, a free parameter that should be pinned); is the schedule pinned
by `n` and the algorithm's own choices; do results flow.

Severity: **H** (the refinement claim is weaker than advertised), **M** (a gap a reviewer will
ask about; fixable), **L** (presentation / minor).

## Status of the findings

* R1: disclosed (design §1, §7, theorem docstring); not changed.
* R2: **done**: `Alg.Enforced` asks `Alg.Contracts (chainModel J.whole) γ T S'`.
* R3: **done**: `Alg.LevelRestored` asks that every chord of `S' \ S` lies in a region of `S` of
  degree `> 4` (`Alg/Down.lean`).
* R4: **done**: `Alg.HostFor` has the left-out-edge clause; `regHost_gap` (`DownHostGap.lean`).
* R5: **done**: `ChainCanonical` is set-level.
* R6, R7, R9: documented, no change.
* R8: **done**: `Alg.PieceRun` (leaf) asks `Contracts (chainModel C') γ₀ (boxT C C' S₀) Sp` (with `GranMR`, `famOf_dropWalls_eq_boxT`).

## Summary

| # | sev | where | finding | proposal |
|---|---|---|---|---|
| R1 | H | `Run.Valid` with `n₀ = 2^30+2` | for every polygon with `n < 2^30 + 2` (every realistic input) the down phase has **no levels and no merges** (`Levels.stop`): the refinement says nothing about the down phase's merges below that size | state it prominently (theorem docstring, design §1, §7); this is a property of the named program, not of `Alg` |
| R2 | H/M | `Alg.MergeStep` (`Restored`, `Enforced`) | the result `S'` is tied to the inputs only through `S' ⊆ T ⊇ fuse J S₁ S₂` with `T` *any* conformal `(γ₀+1)`-semigranular refinement of the fusion; `T \ F` is unconstrained and `S'` may drop every chord of `F`; so the output need not depend on `S₁, S₂` beyond the existence of such a `T` | pin the two steps as in §3.2–§3.3: (a) **restoration is local**: every chord of `T \ F` lies in (the closure of) a region of `F` of degree `> D` (the program's restoration only splits overfull regions); (b) **enforcement only contracts**: `S' ⊆ T` and every chord of `T \ S'` is an edge of the tree of `T` at a node of degree `< 3` (or: `T \ S'` is removed by the worklist contraction, `GranularizeSpec`'s worklist) — whichever the existing proofs (`MergePostR`, `RestoreSpec`, `GranularizeSpec`) can deliver |
| R3 | M | `Alg.LevelRestored` (down phase, tail of a level) | same pattern: `S'` is any interior chord family `⊇ S ∪ ⋃ kept` of degree `≤ 4`, `2^(⌈βμ⌉+12)`-semigranular; an algorithm adding many more chords (e.g. jumping towards the full map) satisfies it, and the next level's regions are those of `S'` | add locality: every chord of `S' \ (S ∪ ⋃ kept)` lies in a region of `S ∪ ⋃ kept` with more than `4` exit chords (true of the restoration rounds: a round only splits regions with `> 4` exit chords, and splitting never raises another region's degree); needs a strengthened `RoundsSpec` post (`DrvD.round_*`), i.e. work in ref-down2's `DownTail` |
| R4 | M | `Alg.HostFor` | the rotation of `R*` (which edge of the host polygon is left out of the chain `C_R`) is free; the paper removes a vertex, the program leaves out a **chord** edge (the exit chord of maximal height, `exit_chordGap`) | add: the last host edge (from the last point to the first) lies on a chord of `S` (`⊆ ⋃₀ S`); optionally that it is the highest exit chord |
| R5 | M | `Alg.ChainCanonical` (Up, brute-force leaves of Down) | defined through a normal form (`∃ C N, IsCanonicalNF … ∧ N.F = S`), which includes the NF-level decomposition `IsDecomp`; not a set-level notion (rule 1) | use `Alg.Canonical (chainModel C) Q S γ D` with `C = ⟨Q, s, m⟩` (implied by `IsCanonicalNF` via `isCanonicalNF_canonical`) |
| R6 | L | `Alg.UpStep`, grades `< 7` and short last chains | "any γ'-canonical submap" (base data) — faithful to "naively"; but the brute-force result is free, as in the paper | none (document as base data) |
| R7 | L | `Alg.LevelRun` | the region order is existential (any enumeration without repetition) | documented in §7; acceptable |
| R8 | L | `Alg.PieceRun` (leaf) | the piece submap is any `γ₀`-canonical (cap 4) subfamily of the box transport of the leaf's source; same "enforcement = any canonical subfamily" pattern as R2(b) | if R2(b) is adopted, use the same predicate here (`granS` is `GranularizeSpec`) |
| R9 | L | `Alg.Run` | the run has no output; the triangulation is the program's | fine (the theorem states `P.Triangulates`); the down phase's output `Full` is in `DownPhaseSpecH` |

## Details

### R1 (threshold)
`chzDown = downS transS chzLevel chzBase (2^30 + 2)`: the level loop runs only when
`2^30 + 2 ≤ n` (`guardS`).  `Alg.DownRun … (2^30+2)` therefore reduces to `Levels.stop` for every
`n < 2^30 + 2`, with no merge.  The paper's down phase (Lemma 4.2) recurses for every `n`.  The
model is faithful to the program; but the refinement theorem's down-phase content is void for all
inputs of fewer than ~10⁹ vertices.  Lowering `n₀` would require re-proving the oracle capacity
bounds (`LvCostSpec` (a)); not proposed, only to be disclosed.

### R2 (merge)
`MergeStep Q J S₁ S₂ γ₀ γ D S' := MergeIn … ∧ ∃ T, Restored Q J (fuse J S₁ S₂) T (γ₀+1) D ∧
Enforced Q J T S' γ D`.  `Restored` asks `F ⊆ T`, `T` a chord family, `DegLe T D`,
`Semigranular T (γ₀+1)`; `Enforced` asks `S' ⊆ T`, `Canonical S' γ D`.  Nothing prevents `T` from
containing many chords unrelated to `F`, nor `S'` from consisting only of those.  Concretely, any
algorithm that outputs some `γ`-canonical submap `S'` of `V(C₁ ∪ C₂)` for which some conformal
semigranular `T ⊇ F ∪ S'` exists satisfies `MergeStep`, whatever `S₁, S₂` are (as long as
`MergeIn` holds).  This is exactly the paper's *statement* of Lemma 3.5, but the refinement is
meant to say more: that the result is computed *from* the inputs by fusion, local restoration and
contraction.  Proposed strengthening in the table (`MergeR` exposes `T`).


### R3 (level tail)
`LevelRestored Q μ (S ∪ ⋃ kept) S'` has the same shape (a superset with degree and weight bounds).
The program's rounds add, per round, at most one chord in each region with more than 4 exit
chords (FindOK), and `round_degLe` / `round_classify` know which regions are split.  Proposal:
`∀ c ∈ S' \ F₀, ∃ R ∈ regions F₀, 4 < degree R ∧ c ⊆ closure R` with `F₀ = S ∪ ⋃ kept`.

### R4 (rotation of `R*`)
`HostFor` pins the polygon of the host (interior `R`, boundary on `∂Q ∪ ⋃ S`, all vertices of
`hostPoly`), not where the chain starts.  The pieces (`hostPieces`) and so the merge schedule
depend on the rotation.  `regHost` starts after the end of the region's first arc in the NF order
and closes along an exit chord; proving "the left-out edge lies on a chord of `S`" from
`HostR1Spec`'s ingredients (`walkItems`, `partner`) is a small math lemma (the last item pair is
`P e_last` → `P (partner …)`, the two ends of an exit chord).

### Checked and fine
* L41: cover, leaves (table entries `T g (x/2^g)`), pairing, carries, targets, cap 4: pinned by
  `λ, a, L`, the table and earlier results; `Tree` requires `Step` for every event.
* Up: grade by grade, chain by chain, three cases pinned by `g` and `gradeLen`; table flows into
  L41 leaves and into the down phase (`T (topGrade n) 0`).
* Down: levels pinned by `n`, `n₀`; transition `Trans.pieces Q S_top`; pieces pinned by the host;
  junctions `⟨H.poly Q, 0, pos, len⟩`, bounds `γ₀ + i → γ₀ + i + 1`, cap `130`, piece target
  `γ₀ = 3·2^(⌈βμ⌉+10)`; accumulated results flow; region submaps flow into extraction and the next
  level; `DownRun.forall_step`: every event satisfies `Step`.
* `Run.Valid`: the down run starts from the up run's table and top submap.
