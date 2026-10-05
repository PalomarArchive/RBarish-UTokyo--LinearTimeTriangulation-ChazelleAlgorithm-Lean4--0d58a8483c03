# Linear-Time Triangulation of Simple Polygons (Chazelle's Algorithm) in Lean 4

**A formalization and provably correct implementation of a linear-time algorithm for
triangulating a simple polygon**, in Lean 4 with Mathlib.

* **The implementation** is one concrete program for an explicit exact real RAM.
* **What Lean proves:** on every simple polygon with `n` vertices, the program halts within
  `C(n+1)` steps, with every natural-number word at most `K(n+1)`, and outputs a triangulation of
  the polygon.
* **Axioms:** the proofs use exactly Lean's three standard axioms (`propext`,
  `Classical.choice`, `Quot.sound`).  There is no `sorry` in the proof, no other axiom and no
  `native_decide`.
* **Checking:** the Lean kernel checks the proofs, and independent kernels replay them
  ([Trust base](#trust-base)).

The algorithm is a variant of Bernard Chazelle's (*Triangulating a simple polygon in linear
time*, Discrete & Computational Geometry 6 (1991), 485–524).  The result proves the
triangulation conclusion of his Theorem 4.3: every simple polygon can be triangulated in linear
time.  The development is laid out for the [Palomar registry](https://palomar-registry.org/)
following the [PalomarTemplate](https://github.com/PalomarRegistry/PalomarTemplate).

The program follows the structure of Chazelle's algorithm, but it is not the paper's algorithm
verbatim:

* it fixes choices the paper leaves open;
* it changes some parameters and steps;
* in one respect it changes what runs on inputs of realistic size.

These departures are listed in
[Relation to the paper's algorithm](#relation-to-the-papers-algorithm).  **The running-time
bound is proved for this program only.  Nothing here proves a running time for the algorithm as
the paper describes it.**

Author: Robert D. Barish.  The development was produced with AI coding agents under the
author's direction, mainly Claude (Anthropic); some of the very earliest work may have come from
an OpenAI model.  See `formalization.yaml` (`automation`, `review`).

## What is proved

**Main theorem.** `Chazelle.linear_time_triangulation : Chazelle.LinearTimeTriangulation`
(`Solution.lean`; the proof is `Chazelle.Core.linearTimeTriangulation` in
`Chazelle/Core/MainTheorem.lean`).  The statement is in [`Challenge.lean`](Challenge.lean), a
generated copy of the specification [`Chazelle/Spec.lean`](Chazelle/Spec.lean) (Mathlib imports
only).  In words: there is one fixed program for an exact real RAM and constants `C, K > 0`
such that, for every simple polygon with `n` vertices, the run of the program on the polygon —
with every natural-number word at most `K(n+1)` at every step — halts within `C(n+1)` steps and
outputs a triangulation: exactly `n − 2` nondegenerate triangles on the input vertices that
cover the closed region bounded by the polygon, have pairwise disjoint interiors and are
conforming.  No general-position assumption is made (collinear vertices, horizontal edges and
equal heights are allowed); the program and the constants are chosen before the polygon.  This
is the triangulation conclusion of Theorem 4.3; the visibility-map conclusion is not part of the
target.  Meaning of the statement in detail: [`docs/hardening/contract.md`](docs/hardening/contract.md).

**Named program and explicit constants** (namespace `Chazelle.Hardening.Program`).
`chazelleProgram : Program` is a closed, computable definition — the read-guarded compilation of
the structured program `chazelleStmt` (`chazelleProgram_eq`), of length 5 379 788 170
instructions (`chazelleProgram_length`) — and `chazelleC`, `chazelleK : ℕ` are explicit
computable constants.  `chazelleProgram_correct` proves the target with these witnesses;
`chazelleProgram_safe` adds that no run on a valid input reads out of range, fetches outside the
program or divides by zero.  The constants are astronomically large and are never evaluated;
their size is certified by `chazelleC_log_bounds`
(`2^(2^31 + 617673) ≤ chazelleC < 2^(2^31 + 617675)`) and `chazelleK_log_bounds`, i.e. about
6.5 · 10^8 decimal digits each ([`docs/hardening/time-accounting.md`](docs/hardening/time-accounting.md) §4).
They are bounds of the proof, not the program's real cost: runs on small test polygons take about
2.5 · 10^5 steps per vertex.

**Merge-level refinement.** `Chazelle.Refinement.chazelleProgram_refines` states that, for every
simple polygon, the run of `chazelleProgram` is, merge by merge and in order, a run of an
abstract model `Alg`, and that its output triangulates the polygon.  `Alg` describes the
algorithm as implemented: it is written from the paper (Lemma 3.5 merges, the up phase of
Lemma 4.1, the down phase of Lemma 4.2), with the departures listed below built in.  The theorem
says nothing about cost.  That `Alg` matches the paper up to those departures is not
machine-checked: it is about 900 lines of definitions for a reader to compare with the paper.
Because of the threshold described below, the theorem's down-phase content is empty for every
polygon with fewer than `2^30 + 2` vertices, and all observed merges are then up-phase merges
(review finding R1, [`docs/hardening/refinement-alg-review.md`](docs/hardening/refinement-alg-review.md)).
Design, statement, departures and reader's guide:
[`docs/hardening/refinement-design.md`](docs/hardening/refinement-design.md).

**Companion theorems** (hardening, namespace `Chazelle.Hardening`): an explicit interior region
and a traversal characterisation of `Simple`; that every vertex is used and the combinatorics of
a triangulation (`n − 3` diagonals, dual tree, Euler characteristic); invariance under
relabelling, cyclic shift, reversal and invertible affine maps; nonvacuity; explicit outcome,
guarded, trace and resource semantics of the machine; an executable exact-rational interpreter
with a simulation theorem; positive and negative examples.  Every item, with the check that
covers it: [`docs/hardening/acceptance-manifest.md`](docs/hardening/acceptance-manifest.md).

## Relation to the paper's algorithm

Every stage of the paper has a counterpart in the program.  [`docs/paper-lemma-map.md`](docs/paper-lemma-map.md)
§7 maps each stage to its Lean declarations:

* visibility maps of chains and their submaps (§2);
* merging by fusion, conformality restoration and granularity enforcement (Lemma 3.5);
* the ray-shooting and arc-cutting oracles of Lemma 3.6, built on planar separators;
* the up phase (Lemma 4.1) and the down phase (Lemma 4.2);
* the final stage, from the visibility map to a triangulation.

The departures are listed in
[`docs/hardening/refinement-design.md`](docs/hardening/refinement-design.md) §7.  In summary:

* **Choices the paper leaves open.**
  * A box with a vertical slit replaces the spherical plane as the model of a subchain.
  * Degeneracies are handled by exact lexicographic tests (with a symbolic shear in the proof)
    instead of symbolic perturbation.
  * Fixed rules for how chains are partitioned and in which order regions and pieces are
    processed.
  * An algorithm for the final stage, for which the paper gives none.
* **Changed parameters and steps.**
  * Fusion adds glue chords and loses one unit of granularity.
  * A revised granularity schedule replaces `2^⌈βλ⌉` and the reset step of Lemma 4.1.
  * The down phase's grade step is `⌈βλ⌉ + 11` instead of `⌈βλ⌉`.
  * Down-phase pieces are merged one after another instead of two by two, under a degree cap
    of 130.
  * `n` is not padded to `2^p + 1`.
* **A change in what runs.**  The paper's down phase recurses for every `n`; this program enters
  the down-phase recursion only when `n ≥ 2^30 + 2`.  Below that size it finishes differently.
  After the up phase, it completes the visibility map directly, region by region.  The cost of
  this step is not linear in `n`; it is bounded only because `n` is bounded there.
  * So on every polygon with fewer than `2^30 + 2` (about 1.07 · 10^9) vertices, the program
    runs its versions of the up phase and the final stage, but none of the down phase's
    recursion.
  * The threshold is what makes the capacity bounds of the oracles hold in the cost proof.
    Lowering it would require re-proving those bounds.
  * The linear bound absorbs every polygon below the threshold into the constants.  The cost
    bound of the direct completion is what makes the constants so large.

The linear bound and the constants `C`, `K` are proved for this program, and the proof depends
on these choices.  The main theorem holds for every `n`.

## Trust base

* **Axioms:** only `propext`, `Classical.choice` and `Quot.sound`.  No `sorry` outside the
  Challenge's deliberate hole, no custom axiom, no `native_decide`, no `implemented_by`.
* **What a reader must check by hand:** the specification `Chazelle/Spec.lean` (≈ 330 lines)
  and the Mathlib notions it uses, and the expected types written in `Validation.lean`.  For
  the refinement theorem, also the abstract model `Chazelle/Refinement/Alg/` against the paper.
* **Checkers** (all bundled with the pinned toolchain): the Lean kernel; `lake comparator`
  (Palomar's judge, with nanoda and con-ron); independent replays of the exported closure with
  nanoda, `leanchecker`, con-ron and, with `--paranoid`, `leanchecker-paranoid`, lean4lean and
  con-leche; `leanchecker --fresh Validation` (the whole import closure, Lean core and Mathlib
  included, replayed into a fresh environment); an environment-level axiom audit of every
  declaration.
* **Not trusted:** `scripts/gen_challenge.py` (the identity of Challenge and Spec is checked by
  the comparator and by `Checks/SpecIdentity.lean`).

Details, checker hashes and known divergences:
[`docs/hardening/trust-statement.md`](docs/hardening/trust-statement.md).  Statement fidelity
review: [`docs/fidelity-review.md`](docs/fidelity-review.md).

## Build and validate

Toolchain: Lean `leanprover/lean4:v4.35.0-rc2` (`lean-toolchain`), Mathlib
`065356127b1dc0016f66b7283ce0ce2c4055aa55` (tag `v4.35.0-rc2`), pinned in `lakefile.toml` and
`lake-manifest.json`.  Project options `autoImplicit = false`, `relaxedAutoImplicit = false`;
every `.lean` file uses the module system.

```text
lake exe cache get                    # where the Mathlib cache is reachable
lake build                            # default targets: Chazelle, Challenge, Solution
lake build Validation                 # the organizer-side checks (fails unless all pass)
```

A build of this project from scratch, with Mathlib from its cache, took about 65 minutes on a
4-core machine; some modules need up to about 10 GB of memory.  The build prints exactly one
warning: the deliberate `sorry` of `Challenge.lean`, which states the theorem without proof for
the comparator.

The acceptance procedure is [`scripts/validate.sh`](scripts/validate.sh) (`--help` lists the
steps): pins, the generator check, Palomar's source rules, the build, the Spec/Challenge
identity, `Validation.lean` (over a hundred required results checked against organizer-written types,
declaring module and axiom allowlist), a negative self-test of those checks, the axiom audit,
the external kernel replays, `leanchecker --fresh Validation`, and with `--comparator` the
comparator.  Each run is recorded in `docs/verification/validation/<run id>/`; the latest
report is [`docs/verification/validation/LATEST.md`](docs/verification/validation/LATEST.md).

```text
scripts/validate.sh --paranoid --comparator        # everything (about 9 h on 4 cores; the comparator needs bwrap)
scripts/validate.sh --no-fresh --no-replay         # quick: build, checks, self-test, axiom audit
scripts/run_comparator.sh                          # Palomar's judge alone
```

A long run can be split into chunks with `--run-id` and `--only`
([`docs/hardening/acceptance-manifest.md`](docs/hardening/acceptance-manifest.md) §11).
The individual tools are described in
[`docs/verification/README.md`](docs/verification/README.md).

## Repository layout

- `Challenge.lean` — the statement Palomar displays: the specification and the compared theorem
  `Chazelle.linear_time_triangulation` (with `sorry`), generated from `Chazelle/Spec.lean` by
  `scripts/gen_challenge.py`.
- `Solution.lean` — the same theorem, proved; `comparator.json` — the comparator configuration
  (the one theorem, the three permitted axioms).
- `Validation.lean` — organizer-side acceptance checks; `Checks/` — Spec/Challenge identity, the
  program listing generator, executable demo runs (not imported by the proof).
- `Chazelle/Spec.lean` — the trusted specification: points, simple polygons, filled region,
  triangulations, the exact real RAM, the target.
- `Chazelle/Core/` — the linear-time algorithm and its proof: specifications of the stages,
  merging (Lemma 3.5), conformality restoration and the Lemma 3.2 search, granularity, the
  ray-shooting and arc-cutting oracles with planar separators, the up phase (Lemma 4.1), the down
  phase (Lemma 4.2), the assembly and `MainTheorem.lean`.
- `Chazelle/Machine/`, `Programs/`, `Exec/`, `Cost/` — machine lemmas, the structured language
  and its cost-exact compiler, small verified RAM kernels, the exact-rational interpreter, the
  explicit-constant cost arithmetic of §4.
- `Chazelle/Geometry/`, `Jordan/`, `Existence/`, `Ears/`, `EarClip/` — geometric basics, the
  polygonal Jordan curve theorem, existence of triangulations, a verified cubic-time ear-clipping
  program.
- `Chazelle/Visibility/`, `Chain/`, `Merge/`, `Separator/` — visibility maps, the subchain (box
  and slit) model, the Euclidean parts of fusion, restoration and granularity, planar separators.
- `Chazelle/Mountain/`, `Split/`, `Final/` — the final stage: visibility map to triangulation via
  trapezoid diagonals, splitting along them, and monotone mountains.
- `Chazelle/Hardening/` — the named program and constants, their size bounds, and the companion
  theorems; `Chazelle/Refinement/` — the merge-level refinement theorem.
- `scripts/` — verification tooling; `docs/` — documentation (below); `LICENSE` — Apache 2.0;
  `formalization.yaml` — registry metadata.

Documentation:

- [`docs/hardening/`](docs/hardening/acceptance-manifest.md) — acceptance manifest, contract,
  trust statement, unit-cost convention, resource interpretation, degeneracies, structured
  refinement, time accounting, rational interpreter, merge-level refinement (design, review,
  down-phase plan), and the structured program listing.
- [`docs/paper-lemma-map.md`](docs/paper-lemma-map.md) — the paper's statements transcribed,
  and (§7) each paper construction mapped to its Lean declarations.
- `docs/design-*.md` — design records of the stages; `docs/*-review-independent.md` — independent
  reviews of the core specs and of the merge layer; [`docs/fidelity-review.md`](docs/fidelity-review.md).
- [`docs/verification/`](docs/verification/README.md) — tooling, validation records, comparator
  dry runs, demo runs.

## The machine model

An exact real RAM (`Chazelle/Spec.lean`): natural registers and memory, real registers and
memory, a program counter and an output list.  Instructions: `halt`; `inputSize`; natural
`constN`, `copyN`, `addN`, `subN` (truncated), `loadN`, `storeN`; real `constR` (integer
literal), `copyR`, `addR`, `subR`, `mulR`, `divR` (faults on a zero divisor), `loadR`, `storeR`;
input `readX`, `readY` (one coordinate of one vertex); `jump`, `brLtN`, `brLtR`; `emit` (append
a triangle of three natural registers).  There is no floor, rounding, natural multiplication or
division, conversion between naturals and reals, hashing or geometric primitive.  Every executed
instruction, including every input read and the final `halt`, costs one step
([`docs/hardening/unit-cost-convention.md`](docs/hardening/unit-cost-convention.md)).

## Sources

- B. Chazelle, *Triangulating a simple polygon in linear time*, Discrete & Computational
  Geometry 6(3) (1991), 485–524, doi:[10.1007/BF02574703](https://doi.org/10.1007/BF02574703)
  (conference version: FOCS 1990, 220–230).  Lemma and page numbers follow the journal version.
- Background: Chazelle–Incerpi (1984) and Fournier–Montuno (1984) for the final stage;
  Edelsbrunner–Mücke (1988) and Yap (1988), cited by the paper for symbolic perturbation, are not
  used — degeneracies are handled directly, with the `(y, x)`-lexicographic order and a symbolic
  shear ([`docs/hardening/degeneracies.md`](docs/hardening/degeneracies.md)).
- Where the paper is informal the proof departs from it: a box with a vertical slit replaces the
  spherical plane ([`docs/design-subchain-model.md`](docs/design-subchain-model.md)).  The
  departures of the program from the paper's algorithm are summarised under
  [Relation to the paper's algorithm](#relation-to-the-papers-algorithm) and listed in
  `docs/hardening/refinement-design.md` §7.
- Prior formal work: a web search (arXiv, the Isabelle Archive of Formal Proofs, Lean sources)
  found no earlier formalization of a linear-time polygon triangulation.  Related mechanized
  work covers naive and Delaunay triangulation in Coq (Bertot; Dufourd–Bertot, ITP 2010) and a
  specified triangulation algorithm in Isabelle/HOL.  No systematic literature review has been
  made.  Authorship, the production process and the review status are recorded in
  `formalization.yaml` (`project`, `automation`, `review`).

## Licence

Apache License 2.0 — see [`LICENSE`](LICENSE).  The licence covers this repository only; the
cited papers and the dependencies (Lean, Mathlib) keep their own licences.
