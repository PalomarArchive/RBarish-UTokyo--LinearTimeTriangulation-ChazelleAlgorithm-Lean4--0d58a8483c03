# Verification tooling

All scripts live in `scripts/`, run from any directory, take `--help`, and prepend
`/opt/lean/lean-4.35.0-rc2-linux/bin` to `PATH` themselves (the bundled tools of the pinned
toolchain; adjust that path, or put the toolchain's `bin` first on `PATH`, on another machine).
Python 3 standard library only.  Large artefacts (NDJSON exports, from ~34 MB to ~2.4 GB) go to
`.lake/verification/` (ignored by git) and only their SHA-256 and size are recorded.

The acceptance procedure is `scripts/validate.sh` (§0); the other scripts are its steps and can
be run alone.

| Tool | What it checks | Output |
|---|---|---|
| `scripts/validate.sh` | the whole acceptance run: pins, generator check, source rules, build, Spec/Challenge identity, `Validation.lean`, negative self-test, axiom audit, external kernel replays, `leanchecker --fresh`, optionally `lake comparator` | `docs/verification/validation/<run id>/`, `LATEST.md` |
| `scripts/gen_challenge.py --check` | `Challenge.lean` is the generated copy of `Chazelle/Spec.lean` plus the sorried target | exit status |
| `scripts/check_module_headers.py` | Palomar Lean-source rules: `module` header, ≤ 10,000 lines, UTF-8, no symlinks; Challenge size limits | per-file table, exit status |
| `scripts/scan_sorry.py` | textual scan for `sorry`/`admit`/`axiom`/`native_decide`/`ofReduceBool`/`unsafe`/`implemented_by`/`partial def`/`opaque` | file:line list, per-category counts, exit status |
| `scripts/audit_axioms.py` | environment-level axiom audit of *every* constant of the project modules (`Lean.collectAxioms`) | report (`--report FILE`), exit status |
| `scripts/replay_nanoda.py` | independent kernel replay: `leanexport` → `nanoda_bin`, `leanchecker`, `con-ron` (+ `--paranoid`: `leanchecker-paranoid`, `lean4lean`, `con-leche`) | `.lake/verification/export-*.ndjson`, `logs/replay.md` (not tracked) |
| `scripts/run_comparator.sh` | the registry's judge: `lake comparator` with the bundled NanoDa + con-ron | stdout / `--log FILE` |
| `scripts/check_triangulation.py` | independent exact check of the triangulations printed by the demo runs | `demo-runs.md` |

## 0. `validate.sh`

```
scripts/validate.sh [--no-build] [--no-fresh] [--no-replay] [--paranoid] [--comparator]
                    [--jobs N] [--run-id ID] [--only STEP,STEP,...]
```

The steps, their order and the options are documented in the script header (`--help`).  Each
run writes `docs/verification/validation/<run id>/` (`report.md` with the results table, the
axiom report `axioms.txt`, `required-names.txt`, the pins, Spec-identity, validation and
self-test logs, and `sha256-trusted.txt`) and copies the report to
`docs/verification/validation/LATEST.md`; full logs go to `logs/validation-<run id>/` (not
committed).  A trusted input that changes during the run fails it.  A long run can be split
into several invocations with the same `--run-id`; the record accumulates the latest result of
each step.  Exit 0 only if every executed step passed.

## 1. `check_module_headers.py`

```
python3 scripts/check_module_headers.py [--root DIR] [--exclude PREFIX ...] [--quiet]
```

`scripts/check-lean-sources.py` is an unmodified copy (three attribution comment lines added after
the shebang: deleting lines 2–4 gives the upstream file byte for byte) of `scripts/check-lean-sources.py`
of the [PalomarTemplate](https://github.com/PalomarRegistry/PalomarTemplate), whose scanner functions follow `PalomarSubmission/scripts/source_requirements.py`.  The wrapper imports it and applies
`has_module_header`, `physical_lines` and `lean_source_files` to every `.lean` file outside
`.git`/`.lake`, exactly as Palomar would scan the repository (`--exclude PREFIX` skips a
directory; `validate.sh` passes `--exclude docs`).  It also prints `Challenge.lean` size versus the
hard limit (1,000 lines / 100 KiB) and the warning threshold (300 lines / 32 KiB).

Output: one `ok`/`FAIL` line per file and `checked N .lean files ...: K failing`; exit 1 if K > 0.

## 2. `scan_sorry.py`

```
python3 scripts/scan_sorry.py [--allow FILE:DECL | FILE:LINE ...] [--include-docs] [--quiet-prose]
```

Purely textual.  A small Lean lexer separates code from `--`/`/- -/` comments and string
literals, so prose mentions (module docstrings saying "the single `sorry`") are reported as
informational *prose hits* and never fail the scan.  Code hits fail unless matched by an allow
pattern: `FILE:DECL` (a `sorry`/`admit` whose enclosing declaration header — tracked through
`namespace`/`end` — is `DECL`) or `FILE:LINE`.  Default allow list:
`Challenge.lean:Chazelle.linear_time_triangulation` and `Solution.lean:Chazelle.linear_time_triangulation`
(the Challenge's deliberate hole; the Solution has none).  `--allow ''` allows nothing.  `docs/`
is skipped by default (`--include-docs`).

Output: `summary (code hits / prose hits)` per category, the lists of prose, allowed and
unexpected hits; exit 1 on any unexpected code hit.

## 3. `audit_axioms.py`

```
python3 scripts/audit_axioms.py [--allow NAME,NAME|''] [--extra-module M] [--report FILE]
                                [--include-generated] [--via-lake-build] [--generate-only]
```

Generates `Checks/AxiomAudit.lean` (`import all` of `Chazelle`, every `Chazelle/**/*.lean`
module, `Solution` and each `--extra-module`) and `Checks/AxiomAuditChallenge.lean` (`import all
Challenge`; separate because `Challenge` redeclares the `Chazelle.*` spec constants and cannot be
imported alongside `Chazelle.Spec`); a `Chazelle/` file outside the import closure would get its
own `Checks/AxiomAuditSeparate<i>.lean` (there is none).  The generated files are not tracked.  Each file runs a `run_cmd` metaprogram that walks `env.constants.map₁`,
keeps the constants whose `env.getModuleIdxFor?` points to one of our modules
(`env.header.moduleNames`), and prints `AXIOMS\t<name>\t<module>\t<Lean.collectAxioms name>`.
Because it enumerates the environment it sees auxiliary and private constants that a source
scan would miss.  The files are elaborated with `lake env lean Checks/AxiomAudit.lean` (they
only print; project options are irrelevant), ~10 s each; `--via-lake-build` uses
`lake build Checks.AxiomAudit Checks.AxiomAuditChallenge` instead (do not use while another
`lake build` runs).  The generated files are not imported by `Checks.lean`, so a plain
`lake build` never elaborates them.

Report (default `docs/verification/axioms.txt`, not committed; `validate.sh` writes it into the
run record): header comments (date, permitted set, allow list, counts,
per-axiom usage, PASS/FAIL), then one sorted line per declaration `name : axiom1, axiom2`;
Challenge copies are suffixed ` [Challenge]`; violations are tagged `# VIOLATION`, allowed holes
`# ALLOWED sorryAx`.  Compiler-generated companions (`.rec`, `.casesOn`, `match_n`, `proof_n`,
...) with a clean axiom set are counted but omitted from the listing unless `--include-generated`.

Pass criterion: every axiom set ⊆ {`propext`, `Classical.choice`, `Quot.sound`}, except that
declarations named in `--allow` may additionally use `sorryAx`; these are listed explicitly in
the report and on stdout.  Exit 1 otherwise.  `validate.sh` passes
`--allow Chazelle.linear_time_triangulation@Challenge`: only the Challenge's deliberate hole may
use `sorryAx`, and the `Solution` theorem must not.

## 4. `replay_nanoda.py`

```
python3 scripts/replay_nanoda.py [MODULE ... | --library] [--theorem NAME ...] [--all-decls | --full]
                                 [--expect-sorry] [--paranoid] [--jobs N] [--no-record] [--keep-going]
```

Default modules: `Solution` then `Challenge` (`Challenge` implies `--expect-sorry`).
`--library` replaces the module list by every module `public import`ed by `Chazelle.lean`
(parsed at run time), exported and replayed *together* as one unit named
`Chazelle-library` (one `lake env leanexport M1 … Mk -- …`, one export
`.lake/verification/export-Chazelle-library.ndjson`, one record).

Exact CLI syntax discovered (toolchain v4.35.0-rc2):

* `leanexport MODULE [MODULE ...] [-- CONST ...]` — needs `LEAN_PATH`, hence
  `lake env leanexport ...`.  Writes lean4export **format 3.1.0 NDJSON to stdout**
  (`{"meta":...}` first line, then `in`/`il`/`ie` interning records and `def`/`thm`/`axiom`/
  `inductive`/`opaque`/`quot` declaration records).  Without `--` the *whole environment* is
  exported (Chazelle.Machine.Basic: 1.28 GB, 22.5 M records, 87 s — the Mathlib closure).
  With `-- CONST ...` only the transitive closure of the listed constants is exported (34 MB,
  4 s).  An unknown constant only *panics* and continues with exit 0, so the script sets
  `LEAN_ABORT_ON_PANIC=1` (as `lake comparator` does), which turns it into exit 134.
  `--help` prints nothing but the meta line; `--export-unsafe`/`--export-mdata` exist upstream.
* The export target list is exactly `lake comparator`'s (`Lake/CLI/Check.lean`, `compareIt`):
  `Quot Quot.mk Quot.lift Quot.ind` (when `Quot.sound` is permitted) + `theorem_names` +
  `permitted_axioms` + the kernel primitives `Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div
  Nat.mod Nat.beq Nat.ble Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight String.ofList
  Char.ofNat List eagerReduce Nat String String.mk Char optParam autoParam semiOutParam outParam`
  + `definition_names`.  An export missing the primitives makes the comparator fail with
  `Const not found in challenge 'semiOutParam'`.  Theorem names default to `comparator.json`.
* `nanoda_bin CONFIG.json` — no CLI flags; the JSON config used is
  `{"export_file_path": ..., "use_stdin": false, "permitted_axioms": ["propext","Classical.choice","Quot.sound"],
  "unpermitted_axiom_hard_error": true, "nat_extension": true, "string_extension": true, "num_threads": N,
  "pp_declars": [], "pp_to_stdout": true, "print_success_message": true}`.
  With `pp_to_stdout: true` nanoda echoes every axiom it admitted (`axiom propext ...`) before
  `Checked N declarations with no errors`; with `pp_to_stdout: false` and no `pp_output_path` it
  reports a spurious `1 pretty printer errors: ["Unable to print axioms"]` (exit still 0).
  An unpermitted axiom record gives `Error: export file declares unpermitted axiom "sorryAx"`,
  exit 1.  With `unpermitted_axiom_hard_error: false` (what `lake comparator` passes) a *used*
  unpermitted axiom makes nanoda panic (`declaration not found in infer_const, sorryAx`, exit 101).
  `pp_options` values must be booleans/numbers if given (`"all": null` from the upstream example
  is rejected); the script omits `pp_options`.
* `leanchecker [--verbose|--silent] MODULE ...` replays modules from `.olean`s (needs
  `lake env`); `leanchecker --from-export FILE.ndjson` replays an export and prints
  `Lean default kernel accepts the solution`.  **It does not police axioms**: an export with
  `sorryAx` is accepted (sorryAx is a legitimate axiom to the kernel), so the axiom check must
  be done separately — the script scans the export's `axiom` records itself and fails on
  anything outside the permitted three (`--expect-sorry` tolerates `sorryAx`).
  `--fresh` (single module only) replays the imports too.
* `con-ron [--verified|--trusted] [--jobs=N] [--progress] FILE.ndjson`: prints
  `con-ron: accepted N declarations (--verified)` (exit 0) or
  `con-ron: declined (... 1 skipped for tolerated axioms) ...: 1 via sorryAx; first skipped: Chazelle.linear_time_triangulation`
  (exit 2).  Default worker count is one per hardware thread; the script passes `--jobs`.
* `--paranoid` adds `leanchecker-paranoid --from-export FILE`, `lake env lean4lean --import FILE`
  (`checked N declarations`) and `con-leche [--jobs=N] FILE` — the same set `lake comparator --paranoid` runs.

Per module the script prints and records (in `logs/replay.md`, not tracked, newest last; the validation record keeps the logs of each run): the
exact export command, export path/size/record count/SHA-256, exporter and Lean versions, the
declaration-record counts, **the names of every axiom record in the export**, export time, and
each kernel's exit code, time and summary line, plus git HEAD.  Verdicts: `PASS` (all kernels
accept, only permitted axioms), `EXPECTED-REJECT (sorryAx tolerated; ...)` (only with
`--expect-sorry`/Challenge: Lean's kernel accepts, nanoda and con-ron reject the hole),
`FAIL` otherwise.  Exit 0 only if no module failed.

`--all-decls` exports the closure of *every* declaration of the module (enumerated by the same
environment walk as the axiom audit, generated into `.lake/verification/ListDecls-<unit>.lean`)
— the right mode for checking a library module such as `Chazelle.Machine.Basic` where the main
theorem does not occur.  Two kinds of constants are **not** used as export targets, because
they are code-generation artefacts rather than proof content (the axiom audit still covers
them):

* `unsafe`/`partial` constants (`ConstantInfo.isUnsafe`/`isPartial`).  Every structurally
  recursive definition compiled for execution gets a `foo._unsafe_rec` companion of safety
  `partial` (e.g. `Chazelle.Machine.Stmt.block._unsafe_rec`, `Stmt.codeSize._unsafe_rec`,
  `Stmt.compile._unsafe_rec`).  No proof can use them, `lake comparator` never exports them
  (it exports the theorem closure), and the external kernels reject them by design: nanoda
  panics (exit 101), con-ron/con-leche print `declined: definition with safety 'partial'`
  (exit 2) — which is what made `--all-decls Chazelle.Machine.Structured` FAIL before.
* non-theorem constants with implementation-detail names, i.e. `Lean.Name.isInternalDetail`
  after `privateToUserName` (a component starting with `_`, or `match_n`/`eq_n`/`proof_n`
  with a numeric suffix): `match_n`, `_sunfold`, `_f`, `_sizeOf_n`, `_sparseCasesOn_n`,
  `mk._flat_ctor`, tactic `_aux_…_macroRules_…`.  Theorems are always kept whatever their name
  (private lemmas, `eq_n`, `proof_n`), and a skipped definition still reaches the export
  through the closure of whatever uses it.

The console lists every skipped constant with its reason (`partial`, `unsafe`,
`internal-detail name`) and the record groups them by reason.  Because the target list of an
`--all-decls` export runs to hundreds of names, it is written to
`.lake/verification/targets-<unit>.txt` and the recorded command refers to that file (with its
SHA-256) instead of inlining it.

`Challenge`: EXPECTED-REJECT (its deliberate hole).  `Solution` and `Validation` (with
`--theorem` for every required name, as `validate.sh` runs it) must PASS on every checker run;
the results are in the latest validation record.  `lean4lean` runs with `--config:lazyDelta=1000000000`
(`docs/hardening/trust-statement.md` §3).

## 5. `run_comparator.sh`

```
scripts/run_comparator.sh [--from-exports] [--paranoid] [--log FILE] [--config FILE] [--export-dir DIR]
```

Adapted from `scripts/verify-comparator.sh` of the upstream
[PalomarTemplate](https://github.com/PalomarRegistry/PalomarTemplate) without
`lake exe cache get`.  It checks `bwrap lake lean python3` and the five bundled tools, rewrites
`comparator.json` into a temp config with
`external_kernels = {nanoda: [<prefix>/bin/nanoda_bin], con-ron: [<prefix>/bin/con-ron]}`
(refusing a submitted `external_kernels`, dropping `enable_nanoda`), and runs
`lake comparator --config <tmp>`.

* Default (what Palomar runs): `lake comparator` resolves dependencies, builds `Challenge` and
  `Solution`, exports them and judges — every step inside `bwrap` (`/` read-only, `/home`,
  `/root`, `/tmp`, `/run`, `/var` covered by tmpfs, the project directory bound read-only again,
  **only `<project>/.lake` bound writable**, network only for dependency resolution).  Because the
  real `.lake` is bound, the existing build (including `.lake/packages/mathlib/.lake/build`) is
  reused: a `lake build Challenge Solution --no-build` inside an identical bwrap reports
  `All targets up-to-date (1666 jobs)`.  See `comparator-dry-run.md`.
* `--from-exports`: passes `--challenge-from-export .lake/verification/export-Challenge.ndjson
  --solution-from-export .lake/verification/export-Solution.ndjson` (produced by
  `replay_nanoda.py`), skipping the sandboxed build; the kernels still run inside bwrap.
  Note the comparator's own caveat: this does not check that the exports match the project.

Exit codes: 0 `Your solution is okay!`; 1 rejected (`error: Illegal axiom detected: 'sorryAx'`,
statement mismatch, kernel rejection, failed build); 2 could not start.

## Records

| record | content |
|---|---|
| [`validation/LATEST.md`](validation/LATEST.md) | report of the latest `scripts/validate.sh` run (per-run directories next to it) |
| [`comparator-dry-run.md`](comparator-dry-run.md) | how `lake comparator` sandboxes, and its runs on this project |
| [`demo-runs.md`](demo-runs.md) | runs of the verified ear-clipping and monotone-mountain programs on the exact-rational interpreter |
| [`../hardening/acceptance-manifest.md`](../hardening/acceptance-manifest.md) | what is accepted, by which checks |
| [`../hardening/trust-statement.md`](../hardening/trust-statement.md) | trust base, checkers and their SHA-256 |
| [`../fidelity-review.md`](../fidelity-review.md) | fidelity review of the Challenge and its disposition |
