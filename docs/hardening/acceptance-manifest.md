# Acceptance manifest

What is accepted, by which checks, and how to reproduce them.  Every theorem listed under
"required" is checked by `Validation.lean` against an expected type written by the organizer
(exact `Expr` equality, declaring module, axiom allowlist); `scripts/validate.sh` runs every
check and writes a dated record to `docs/verification/validation/` (newest: `LATEST.md`).
Status markers: **checked** = in `Validation.lean` and passing.

## 1. Authoritative target

| item | value |
|---|---|
| specification (authoritative) | `Chazelle/Spec.lean` (imports only Mathlib) |
| Challenge (Palomar display copy, generated) | `Challenge.lean`, SHA-256 `56ff25fcbaabf0bd6787aaa83bcd1c0c1c2005984f3025d5628e404614b162bd`; its declarations are unchanged since the freeze after the fidelity review (`docs/fidelity-review.md`, then `312b5855…`): only the module docstring was rewritten (§12) |
| target proposition | `Chazelle.LinearTimeTriangulation` |
| compared theorem | `Chazelle.linear_time_triangulation : Chazelle.LinearTimeTriangulation` (`comparator.json`) |
| proof | `Chazelle.Core.linearTimeTriangulation` (`Chazelle/Core/MainTheorem.lean`), re-exported by `Solution.lean` |
| Spec ≡ Challenge | `lake comparator` (ConstantInfo equality of the statement closure) and `Checks/SpecIdentity.lean` (207 constants, docstrings, closure of 8861 constants): **checked** |
| statement closure | `#require_spec_closure Chazelle.linear_time_triangulation`: all 65 `Chazelle.*` constants come from `Chazelle.Spec`: **checked** |
| input/output contract | `docs/hardening/contract.md` |
| which algorithms are accepted | any program meeting the specification; Chazelle-specific evidence: §2, §6 and `docs/paper-lemma-map.md` §7 |

## 2. Named program and constants

Namespace `Chazelle.Hardening.Program`.  All items **checked** in `Validation.lean`.

| item | declaration |
|---|---|
| the program (closed, computable `def`) | `chazelleProgram : Program` (`…Program.Defs`), the **read-guarded** compilation `chazelleProgram_eq : chazelleProgram = (guard chazelleT chazelleStmt).compile 0 ++ [Instr.halt]` with `chazelleT = 2^40`; computable `chazelleStmt`, `guard`, `Machine.Stmt.compile` |
| its size | `chazelleProgram_length : chazelleProgram.length = 5379788170` (`…Program.Length`; unguarded variant `chazelleProgramUnguarded_length = 4161197326`) |
| explicit constants | `chazelleC`, `chazelleK : ℕ` (computable `def`s, closed expressions over named stage costs, `docs/hardening/time-accounting.md`); `chazelleC_pos`, `chazelleK_pos` |
| specification for these objects | `chazelleProgram_correct : 0 < chazelleC ∧ 0 < chazelleK ∧ ∀ P, P.Simple → ∃ out, RunsWithin chazelleProgram P (chazelleK * (P.n + 1)) (chazelleC * (P.n + 1)) out ∧ P.Triangulates out` (`…Program.Correct`) |
| existential theorem as corollary | `linear_time_triangulation_named : LinearTimeTriangulation`; also re-derived in `Validation.lean` as `⟨chazelleProgram, chazelleC, chazelleK, chazelleProgram_correct⟩` |
| unguarded variant | `chazelleProgramUnguarded_correct` (same statement with `chazelleCUnguarded`) — in the library, not required |
| certified size of the constants | `chazelleC_log_bounds : 2^(2^31 + 617673) ≤ chazelleC ∧ chazelleC < 2^(2^31 + 617675)`, `chazelleK_log_bounds : 2^(2^31 + 617672) ≤ chazelleK ∧ chazelleK < 2^(2^31 + 617674)`, and the coarser `2^(2^31) < chazelleC, chazelleK < 2^(2^32)` (`…Constants.Bounds`; `docs/hardening/time-accounting.md` §4); proved without evaluating either constant |
| inspectable listing | `docs/hardening/program-listing.txt`: the structured listing (27 002 distinct `Stmt` DAG nodes; root code size 5 379 788 169, then `halt`), generated from the term itself by `Checks/ProgramListing.lean`; a flat listing would exceed 100 GB.  The link to the named program is the kernel-checked `chazelleProgram_eq` plus the generator reading the term of `chazelleStmt` (not separately kernel-checked) |

No step evaluates `chazelleC`/`chazelleK`: they are closed natural-number terms of astronomical
size (e.g. `2 ^ (2 ^ 30 + 15)`).  `Validation.lean` checks their types and the program's
equation syntactically, computability by the `noncomputable` flag and axioms by
`collectAxioms`; positivity is a proved theorem.  A kernel comparison with a non-identical term
would trigger closed-`Nat` evaluation and exhaust memory (13 GB measured).

## 3. Safety theorem

| item | declaration | status |
|---|---|---|
| guarded semantics, agreement on safe runs | `Chazelle.Hardening.stepG_eq_step₂`, `Chazelle.Hardening.safeRun_iff` | **checked** |
| static well-formedness | `Chazelle.Hardening.wellFormed` (computable), `Chazelle.Hardening.wellFormed_run_pc_lt` | **checked** |
| static well-formedness of the submitted program | `chazelleProgram_wellFormed : wellFormed chazelleProgram = true` | **checked** |
| safety of the submitted program on every valid input (no out-of-range read, valid fetches, nonzero divisors — the guarded semantics faults on each) | `chazelleProgram_safe : ∀ P, P.Simple → ∃ out, SafeRun chazelleProgram P (chazelleK * (P.n + 1)) (chazelleC * (P.n + 1)) out ∧ P.Triangulates out` | **checked** |

## 4. Geometry-validation theorems

| item | declarations (namespace `Chazelle.Hardening` unless stated) | status |
|---|---|---|
| explicit interior region; `IsBoundedSet` = metric boundedness | `Chazelle.Polygon.InteriorRegion`, `Chazelle.Polygon.filled'` (pinned by `rfl`); `filled'_eq_filled`, `mem_filled_iff_interiorRegion`, `interiorRegion_eq`, `isBoundedSet_iff_isBounded` | **checked** |
| `Simple` ↔ injective PL traversal | `trav` (pinned by `trav_nat_add_smul`, `trav_periodic`), `range_trav`, `simple_iff_injOn`, `simple_iff_injOn_Icc`, `simple_iff_injective_travCircle`, `simple_homeomorph_boundary`, `simple_boundary_homeomorph_circle` | **checked** |
| components, interior, compactness, frontier, closure | `simple_components`, `simple_components_encard`, `simple_card_connectedComponents`, `simple_interior_filled_nonempty`, `isCompact_filled'`, `simple_frontier_filled`, `simple_closure_interior_filled` | **checked** |
| every vertex used | `Chazelle.Polygon.UsesAllVertices`, `Chazelle.Polygon.TriangulatesAll` (pinned by `Iff.rfl`); `triangulates_iff_triangulatesAll`, `usesAllVertices_of_triangulates` | **checked** |
| edge incidence, `n − 3` diagonals, dual tree, triangulated disk | namespace `Chazelle.Hardening.Combinatorics`; sides as unordered pairs with multiplicity (`triSides`, `sideList`, `cornerList`, `Polygon.cycleEdge(s)`, `sideSeg`, `dualGraph`, all pinned by `rfl`): `count_cycleEdge` (boundary edge: once), `count_of_not_mem_cycleEdges` (other side: twice), `card_interiorSides` (`n − 3` diagonals), `card_sides` (`2n − 3`), `usedVertices_eq`, `euler_characteristic` (V − E + F = 1), `boundary_sides_eq` and `union_boundary_sides` (the boundary complex is the input cycle), `dualGraph_connected`, `card_edgeSet_dualGraph`, `dualGraph_isTree`; bundle `triangulates_disk` (in the library) | **checked** |
| invariance | namespace `Chazelle.Hardening.Invariance` (`shiftPoly`, `reversePoly`, `mapPoly`, `triMap`, `TriInRange`, `TriPerm` pinned by `rfl`): output permutations `triangulates_perm_iff`; corner permutations `triangulates_triPerm_iff`; cyclic shift `simple_shiftPoly_iff`, `triangulates_shiftPoly`, `triangulates_of_triangulates_shiftPoly`, `triangulates_shiftPoly_iff`, `triangulates_shiftPoly_iff_of_lt`; reversal `simple_reversePoly_iff`, `triangulates_reversePoly`, `triangulates_of_triangulates_reversePoly`, `triangulates_reversePoly_iff`; invertible affine maps `simple_mapPoly_iff`, `triangulates_mapPoly_iff`, `filled_mapPoly` | **checked** |
| nonvacuity | `exists_simple_polygon : ∀ n ≥ 3, ∃ P, P.n = n ∧ P.Simple`, `exists_simple_polygon_triangulates`; explicit family `parabolaPoly n` (vertices `(i, i²)`, pinned by `rfl`), `parabolaPoly_simple`, `parabolaPoly_integer` (integer coordinates) | **checked** |

Finding (every vertex used): the specification's comment that the count plus conformity force every vertex,
straight-angle vertices included, to be a corner holds (`usesAllVertices_of_triangulates`).

Finding (traversal): `Simple` ↔ injectivity of the traversal holds with no extra condition beyond
`3 ≤ n` (equivalently `0 < n`).

## 5. Machine semantics

| item | declarations (namespace `Chazelle.Hardening`) | status |
|---|---|---|
| outcomes `continue / halted / fault reason` | `step_eq_cont?`, `runsWithin_iff_succeedsWithin₂` | **checked** |
| traces and execution laws | `runsWithin_iff_trace`, `run_deterministic`, `IsTrace.unique`, `RunsExactly.unique` (`RunsExactly` pinned by `Iff.rfl`), `runsWithin_mono`, `RunsWithin.n_sub_one_le` | **checked** |
| resources | `RunsWithin.mem_zero_of_lt`, `RunsWithin.size_le` (also in the library: `accessedNRegs_finite`, `nreg_zero_of_never_written`, `RunsWithin.addr_le`) | **checked** |
| unit-cost convention | `docs/hardening/unit-cost-convention.md`, `docs/hardening/resource-interpretation.md` | documented |

## 6. Refinement and cost theorems

| item | declarations / document | status |
|---|---|---|
| structured code → the submitted program (output, safety, instruction counts, word bounds) | `Chazelle.Machine.Stmt.compile` (computable, **checked**), `Chazelle.Machine.runsWithin_of_exec`, `chazelleProgram_eq`; `docs/hardening/structured-refinement.md` | proved in the library; the end-to-end consequence is `chazelleProgram_correct`/`chazelleProgram_safe` (**checked**) |
| stage-by-stage cost accounting (every stage, every charged operation) | `docs/hardening/time-accounting.md`; the constants of `…Program.Defs` | documented; the bound is the proved `chazelleProgram_correct` |
| merge-level refinement: the run of `chazelleProgram` is, merge by merge, a run of the abstract model `Alg` of Chazelle's algorithm (Lemma 3.5 merges, Lemma 4.1 up phase, Lemma 4.2 down phase) | `Chazelle.Refinement.chazelleProgram_refines` (`Chazelle/Refinement/Final.lean`); `docs/hardening/refinement-design.md` (statement §6, reader's guide §9). Scope: the down phase recurses only for `n ≥ 2^30 + 2`; below that it has no merge (finding R1) | **checked** |
| degeneracies handled and charged (no general position, no ε chosen by the program) | `docs/hardening/degeneracies.md`; `Chazelle.Core.shearInvariance`, `Chazelle.Core.signKernel` | documented; covered by `chazelleProgram_correct` (no hypothesis beyond `Simple`) |

## 7. Executable rational interpreter

| item | declarations (namespace `Chazelle.Hardening.Rational`) | status |
|---|---|---|
| computable interpreters | `qexec`, `qexecW`, `checkRunsWithin`, structured `qexecStmtG` (computable defs) | **checked** |
| embedding pinned | `QPolygon.toPolygon` = coordinate-wise cast (by `rfl`) | **checked** |
| step-for-step simulation | `step_toConfig`, `run_toConfig` | **checked** |
| exact characterisation / decision of `RunsWithin` | `qexec_eq_some_iff`, `qexec_eq_none_iff`, `runsWithin_iff_qexecW`, `checkRunsWithin_iff` | **checked** |
| structured interpreter is cost-exact w.r.t. the compiled code | `qexecStmtG_runsWithin`, `qexecStmt_runsWithin` | **checked** |
| runs of the submitted program | `chazelle_runsWithin_of_qexecStmtG`, `chazelle_meetsSpec`, `chazelle_safe_of_runsWithin`, `chazelle_qexecStmtG_triangulates`, `runsWithin_output_unique` (**checked**); `chazelle_runsWithin_of_stagesG`, `chazelle_stagesG_triangulates` (library) | **checked** |
| limitation | no complete verified checker of `Triangulates`/`Simple` on rational inputs (only the combinatorial clauses, `checkTriangleList`) | — |

**Observed runs of `chazelleProgram` (evidence by `#eval`, not a proof).**  `Checks/ChazelleRun.lean`
(`docs/hardening/rational-interpreter.md`).  Instruction counts are exact
for the runs observed; every output also passes `checkTriangleList` and the independent exact
checker `scripts/check_triangulation.py`.  What is *proved* is only that a completed run yields
`RunsWithin`/`SafeRun`/`Triangulates` (`chazelle_qexecStmtG_triangulates`).

| polygon | n | setup | up | down | output | final | total k (charged k+1) | max word | wall | triangles |
|---|---|---|---|---|---|---|---|---|---|---|
| triangle | 3 | 66 | 151378 | 11009 | 294 | 578 | 163325 | 2^30+2 | 1.1 s | (0,1,2) |
| square | 4 | 82 | 301002 | 22750 | 425 | 1193 | 325452 | 2^30+2 | 2.2 s | (0,1,3) (1,3,2) |
| arrowhead | 4 | 82 | 303630 | 21790 | 430 | 1183 | 327115 | 2^30+2 | 2.0 s | (1,0,2) (3,0,2) |
| L-shape | 6 | 98 | 679888 | 52332 | 698 | 2067 | 735083 | 2^30+2 | 4.5 s | (0,2,1) (3,4,0) (3,0,2) (4,0,5) |
| collinear | 6 | 98 | 679153 | 52813 | 699 | 1645 | 734408 | 2^30+2 | 4.6 s | (3,4,0) (2,3,0) (1,2,0) (4,0,5) |
| star | 10 | 115 | 1624740 | 127277 | 1226 | 3764 | 1757122 | 2^30+2 | 11.9 s | 8 triangles |
| zigzag-20 | 22 | 131 | 5206685 | 427619 | 2904 | 9011 | 5646350 | 2^30+2 | 42.5 s | 20 triangles |

## 8. Regression suite

| suite | location | kind |
|---|---|---|
| machine micro-tests (halt cost, invalid fetch, division by zero, register aliasing, memory, input bounds, output accumulation) | `Chazelle/Hardening/Machine/Tests.lean` (namespace `Chazelle.Hardening.Tests`) | proofs |
| positive geometric examples (triangle, concave arrowhead, L-shape with axis-parallel edges and repeated coordinates, chain of collinear vertices, reversed, shifted, affine image): `ex*_simple`, `ex*_triangulates` with explicit outputs, `exCollinear_straight` | `Chazelle/Hardening/Examples/Positive.lean`; every polygon pinned to its vertex list and every theorem **checked** in `Validation.lean` | proofs |
| negative examples (bow tie = crossing, pinched = repeated vertex, spike = overlapping edges, vertex touching a non-incident edge, digon): `ex*_not_simple` | `Chazelle/Hardening/Examples/Negative.lean`; **checked** in `Validation.lean` | proofs |
| executable runs on rational inputs | `Checks/RationalDemo.lean`, `Checks/Demo.lean` (imported by nothing; `#eval` prints only) | executable tests, separate from proofs |

## 9. Axiom reports

* `docs/verification/validation/<run>/axioms.txt` — `scripts/audit_axioms.py --extra-module
  Validation --allow Chazelle.linear_time_triangulation@Challenge`: every declaration of every
  `Chazelle.*` module, `Solution` and `Validation`.
* `#print axioms Chazelle.linear_time_triangulation` = `[propext, Classical.choice, Quot.sound]`
  (pinned in `Validation.lean` by `#guard_msgs`).

### Orphan modules

Four superseded intermediate files under `Chazelle/` (`Chazelle.Core.ClusterQueue`,
`Chazelle.Core.RestoreAlign`, `Chazelle.Core.RestoreDecide`, `Chazelle.Core.RestoreGood`),
which lay outside the import closure of `Chazelle`, `Solution`, `Validation` and the hardening
modules and were imported by nothing, have been removed; no proof depended on them.  Every
`.lean` file under `Chazelle/` is now in the audited closure.

The audit keeps its orphan mechanism as a safeguard: `scripts/audit_axioms.py` detects, from the
import graph, any `Chazelle/` file outside the closure and audits it alone
(`Checks/AxiomAuditSeparate<i>.lean`, generated and not tracked), under the same allowlist, with
its declarations tagged `[separate]` in the report (a superseded file may declare names that
clash with the library, so it cannot be imported together with it).

## 10. Checker results

The results of the latest full run are in `docs/verification/validation/LATEST.md` (written by
`scripts/validate.sh`; the per-run directory holds the axiom report, the required names, the
Spec-identity, validation and self-test logs, the pins and the SHA-256 of the trusted inputs).
See also `trust-statement.md` §3.

| check | what it establishes |
|---|---|
| `lake comparator` (Lean kernel, nanoda, con-ron; `scripts/run_comparator.sh`) | Palomar's judge: Challenge and Solution agree, permitted axioms only |
| `Checks/SpecIdentity.lean` | the 207 constants of `Chazelle.Spec` are `Challenge`'s (plus the sorried target), with equal docstrings; the closure of the target (8861 constants) is equal |
| `lake env leanchecker --fresh Validation` | the complete closure of the main theorem (Lean core, Mathlib, all of `Chazelle.*` it uses) replays in a fresh environment (≈ 35 min, peak RSS ≈ 4.5 GB) |
| `Validation.lean` elaboration | every required entry is VALIDATED |
| `scripts/replay_nanoda.py` on `Validation` and `Solution` (nanoda, leanchecker, con-ron; with `--paranoid` also leanchecker-paranoid, lean4lean, con-leche) | the external kernels accept the exported closure |

## 11. Reproduction

```
# pinned toolchain: lean-toolchain = leanprover/lean4:v4.35.0-rc2; lake-manifest.json (Mathlib 0653561…)
lake build Chazelle Challenge Solution Validation   # organizer checks are elaborated by the build
# full validation, split into invocations that each fit a 2-hour job (one record per run id):
R=$(date -u +%Y%m%dT%H%M%SZ)
scripts/validate.sh --paranoid --run-id $R --only pins,gen-check,headers,build,spec-identity,validation,selftest,axioms,replay
scripts/validate.sh --paranoid --run-id $R --only replay-paranoid        # leanchecker-paranoid, lean4lean, con-leche
scripts/validate.sh --paranoid --run-id $R --only replay-sol
scripts/validate.sh --paranoid --run-id $R --only replay-sol-paranoid
scripts/validate.sh --run-id $R --only fresh                              # leanchecker --fresh Validation
scripts/validate.sh --run-id $R --comparator --only comparator            # Palomar's judge
# or everything in one go (≈ 6 h): scripts/validate.sh --paranoid --comparator
# individual checks:
scripts/run_comparator.sh                    # Palomar's judge alone
lake env lean Checks/SpecIdentity.lean       # Spec ≡ Challenge
lake env leanchecker --fresh Validation      # Lean kernel, whole closure, fresh environment
```

Kernel steps run under `ulimit -v 14000000` and delete their NDJSON exports afterwards (the
`Validation` export is ≈ 2.4 GB, 112 518 declaration records).

## 12. Specification revisions

Each entry is a change to a trusted file or a new formulation proved against the original.
Principle: the compared statement is never weakened; new formulations are new definitions with
a proved equivalence (or strengthening) to the original.

| revision | files | kind | evidence |
|---|---|---|---|
| fidelity review A1–A6 | `Spec.lean` docstrings, `Challenge.lean` regenerated | docstrings only (no definition changed) | `docs/fidelity-review.md`; frozen SHA-256 `312b5855…` |
| module docstrings (`Spec.lean`, `Challenge.lean`; `scripts/gen_challenge.py` regenerates the Challenge header) | `Spec.lean` module docstring, `Challenge.lean` header (generator text) | comments only: the text from `@[expose] public section` to the end is byte-identical in both files | `Checks/SpecIdentity.lean` (constants and docstrings equal), comparator; new SHA-256: `Challenge.lean` `56ff25fcbaabf0bd6787aaa83bcd1c0c1c2005984f3025d5628e404614b162bd` (296 lines, 13 815 bytes), `Chazelle/Spec.lean` `93a01f0f71b4d411cf0de02ee68dc909cb98615342992cf6e7d91da6fc2e4795` (after a further comment-only edit of its module docstring, which leaves `Challenge.lean` unchanged) |
| explicit interior region `filled'` | new definitions | equivalent reformulation | `filled'_eq_filled` |
| traversal characterisation of `Simple` | new definition `trav` | equivalent reformulation (companion) | `simple_iff_injOn`, `simple_iff_injOn_Icc`, `simple_iff_injective_travCircle` |
| "every vertex used" in the contract | new definitions `UsesAllVertices`, `TriangulatesAll` | equivalent reformulation (on simple polygons) | `triangulates_iff_triangulatesAll` |
| incidence/combinatorics | new definitions (sides, dual graph) | consequences (companion theorems) | `count_cycleEdge`, `card_interiorSides`, `dualGraph_isTree`, … |
| invariance and nonvacuity | new definitions (`shiftPoly`, `reversePoly`, `mapPoly`, `parabolaPoly`) | consequences (companion theorems); **finding, intentional reformulation**: the shift/reversal `iff` is false for arbitrary index lists (out-of-range indices are mapped to valid ones, e.g. `[(n,1,2)]` vs `[(0,1,2)]`), so it is proved one-directionally for all lists and as an `iff` under `∀ t ∈ T, TriInRange P.n t` | `triangulates_shiftPoly`, `triangulates_shiftPoly_iff`, `triangulates_reversePoly_iff`, `exists_simple_polygon` |
| explicit outcomes | new semantics `step₂` | equivalent reformulation | `step_eq_cont?`, `runsWithin_iff_succeedsWithin₂` |
| guarded input reads | new semantics `stepG`, `SafeRun` | equivalent on safe executions; **intentional strengthening** for the submitted program (it never reads out of range, never fetches outside the program, never divides by zero) | `stepG_eq_step₂`, `safeRun_iff`, `chazelleProgram_safe`, `chazelleProgram_wellFormed` |
| traces | new definitions `IsTrace`, `RunsExactly` | equivalent reformulation | `runsWithin_iff_trace`, `runsExactly_iff_trace` |
| resources | — | consequences | `RunsWithin.size_le`, `RunsWithin.mem_zero_of_lt` |
| named program and constants | new definitions (`chazelleProgram`, read-guarded; `chazelleC`, `chazelleK`) | **intentional strengthening** (explicit computable witnesses; existential as corollary) | `chazelleProgram_correct`, `linear_time_triangulation_named` |
| structured refinement, time accounting, degeneracies | documents + library theorems | documentation of the proof (no change to the statement) | `structured-refinement.md`, `time-accounting.md`, `degeneracies.md` |
| rational interpreter | new executable definitions | additional artefact (simulation theorems) | `run_toConfig`, `checkRunsWithin_iff` |
| validation module, `lakefile.toml` lib `Validation` | `Validation.lean`, `lakefile.toml` | acceptance procedure only | `lake build Validation` |
| merge-level refinement | new definitions (the model `Alg`, the template `chazelleStmtH`, the observed semantics `ExecH`) | additional theorem about the named program (no change to the statement) | `Chazelle.Refinement.chazelleProgram_refines`; `docs/hardening/refinement-design.md` |
