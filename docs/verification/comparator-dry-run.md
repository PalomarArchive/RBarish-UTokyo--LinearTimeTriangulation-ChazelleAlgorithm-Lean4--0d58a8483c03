# `lake comparator` dry runs (toolchain v4.35.0-rc2)

These runs were made while the Solution still held a deliberate `sorry`, to check the sandbox,
the export route and the rejection path.  The comparator's acceptance of the finished Solution
("Your solution is okay!") is recorded by `scripts/validate.sh --comparator`
(`docs/verification/validation/LATEST.md`).

## How `lake comparator` sandboxes (from `src/lean/lake/Lake/CLI/Check.lean` in the toolchain)

Every step runs under `bwrap` with, in this order: `--ro-bind / /`, `--tmpfs /home`,
`--tmpfs /root`, `--tmpfs /run/user`, `--tmpfs /tmp`, `--dir /tmp/home`, `--dev /dev`,
`--proc /proc`, `--clearenv`, then `--tmpfs /run --tmpfs /var` (the "forbidden paths"), then the
step's `readablePaths` bound back read-only (`--ro-bind P P`), its `writablePaths` bound
read-write (`--bind P P`), `--setenv` for the few variables passed through (`PATH`,
`LEAN_ABORT_ON_PANIC=1`, `HOME=/tmp/home`, for the exporter also `LEAN_PATH`),
`--unshare-all --die-with-parent --new-session`, `--share-net` only for dependency resolution,
`--chdir <project>`.

| step | command in sandbox | readable | writable | network |
|---|---|---|---|---|
| resolve | `lake resolve-deps` / `lake env` | project, Lean prefix, Lake home | `<project>/.lake` | yes |
| build | `lake build Challenge` then `lake build Solution` | project, Lean prefix, Lake home | `<project>/.lake` | no |
| export | `leanexport <module> -- <targets>` (stdout to a temp file outside the sandbox) | project, `.lake`, Lean prefix, exporter | none | no |
| kernels | `con-ron <export>`, `nanoda_bin <cfg>`, `leanchecker --silent --from-export <export>` (+ `--paranoid`: leanchecker-paranoid, lean4lean, con-leche) | export, config, kernel exe, Lean prefix | none | no |

Consequences for this machine:

* **The project's real `.lake` directory is bound writable**, so the sandboxed build re-uses
  `.lake/build` and `.lake/packages/mathlib/.lake/build`.  Nothing is copied.  A dry run of the
  build step in an identical sandbox (`bwrap ... -- lake build Challenge Solution --no-build`)
  printed

  ```
  ⚠ [1661/1666] Replayed Challenge
  warning: Challenge.lean:280:8: declaration uses `sorry`
  ⚠ [1665/1666] Replayed Solution
  warning: Solution.lean:18:8: declaration uses `sorry`
  All targets up-to-date (1666 jobs).
  ```

  so a real `lake comparator --config` here would **not** rebuild Mathlib; it only needs the
  project to be built and up to date beforehand (as it is).  If `.lake` were missing or stale the
  sandboxed `lake build` would build Mathlib from source (no cache: `lake exe cache get` is not
  run and the cache host is unreachable) — hours on 2 cores; abort it if `Building Mathlib...`
  lines start scrolling.
* Dependency resolution has network but the sandbox clears the environment, so `HTTPS_PROXY`
  is not visible inside; with `lake-manifest.json` present and `.lake/packages/*` already
  materialised, `lake resolve-deps` has nothing to fetch.
* The nanoda config the comparator writes is `{"use_stdin": false, "export_file_path": ...,
  "permitted_axioms": [...], "unpermitted_axiom_hard_error": false, "num_threads": 4,
  "nat_extension": true, "string_extension": true}`; the axiom check on the theorem's closure
  (`Lake.Check.checkAxioms`) runs *before* any kernel, so a `sorryAx` is reported as
  `Illegal axiom detected` rather than as a nanoda panic.
* `bwrap` works unprivileged in this container (the kernels above ran inside it).

## Run 1 — export route, current project (Solution still sorried) — REJECTED as expected

```
$ scripts/run_comparator.sh --from-exports
generated comparator config:
{ "challenge_module": "Challenge", "solution_module": "Solution",
  "theorem_names": ["Chazelle.linear_time_triangulation"], "definition_names": [],
  "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
  "external_kernels": { "nanoda": ["/opt/lean/lean-4.35.0-rc2-linux/bin/nanoda_bin"],
                        "con-ron": ["/opt/lean/lean-4.35.0-rc2-linux/bin/con-ron"] } }
judging exports: c9f9f814ba433ea7695cc12759c301cc089c62de77b2a49ae40ef389e8186e2c  .lake/verification/export-Challenge.ndjson
                 9dd437075f898ac3bc2e160ffcc6c8db0b4f2e5c374a5b6a154809e65e78701f  .lake/verification/export-Solution.ndjson
running: lake comparator --config /tmp/palomar-comparator.x0fR5M --challenge-from-export .lake/verification/export-Challenge.ndjson --solution-from-export .lake/verification/export-Solution.ndjson
error: Illegal axiom detected: 'sorryAx'
lake comparator exit code: 1 (4s)
```

The statement comparison passed (no `statement do not match` error); the axiom closure of
`Chazelle.linear_time_triangulation` in the Solution export contains `sorryAx`, so the judge
stops before running any kernel.  Exit 1 = rejected.

An earlier attempt with exports restricted to the theorem name alone failed with
`error: Const not found in challenge 'semiOutParam'`: the comparator's statement walk starts from
its primitive-constant list, so exports for `--*-from-export` must contain the same target list
the comparator itself exports (now built into `replay_nanoda.py`).

## Run 2 — export route, success path smoke test — ACCEPTED

To see the full success path with the current toolchain, a config naming a *proved* lemma with
`Chazelle.Machine.Basic` as both challenge and solution module was judged from one export:

```
$ lake comparator --config comparator-smoke.json --challenge-from-export export-smoke.ndjson --solution-from-export export-smoke.ndjson
Running con-ron kernel on solution
con-ron: 1 inductive blocks modelled in-process: Lean.Syntax (30 generated records, ...)
con-ron: accepted 6135 declarations (--verified)
con-ron kernel accepts the solution
Running nanoda kernel on solution
nanoda kernel accepts the solution
Running Lean default kernel on solution
Lean default kernel accepts the solution
Your solution is okay!
exit=0  (25 s)
```

## Run 3 — sandboxed build route (`scripts/run_comparator.sh`, no `--from-exports`) — REJECTED as expected

Run after the Mathlib build had finished:

```
$ scripts/run_comparator.sh --log logs/comparator-sandboxed.log
running: lake comparator --config /tmp/palomar-comparator.0ua3Yx
Resolving dependencies
Building Challenge
⚠ [1661/1662] Replayed Challenge
warning: Challenge.lean:280:8: declaration uses `sorry`
Build completed successfully (1662 jobs).
Exporting #[Quot, Quot.mk, Quot.lift, Quot.ind, Chazelle.linear_time_triangulation, propext, Quot.sound, Classical.choice, Nat.add, Nat.sub, Nat.mul, Nat.pow, Nat.gcd, Nat.div, Nat.mod, Nat.beq, Nat.ble, Nat.land, Nat.lor, Nat.xor, Nat.shiftLeft, Nat.shiftRight, String.ofList, Char.ofNat, List, eagerReduce, Nat, String, String.mk, Char, optParam, autoParam, semiOutParam, outParam] from Challenge
Building Solution
⚠ [1663/1664] Replayed Solution
warning: Solution.lean:18:8: declaration uses `sorry`
Build completed successfully (1664 jobs).
error: Illegal axiom detected: 'sorryAx'
Exporting #[Quot, Quot.mk, Quot.lift, Quot.ind, Chazelle.linear_time_triangulation, propext, Quot.sound, Classical.choice, Nat.add, Nat.sub, Nat.mul, Nat.pow, Nat.gcd, Nat.div, Nat.mod, Nat.beq, Nat.ble, Nat.land, Nat.lor, Nat.xor, Nat.shiftLeft, Nat.shiftRight, String.ofList, Char.ofNat, List, eagerReduce, Nat, String, String.mk, Char, optParam, autoParam, semiOutParam, outParam] from Solution
lake comparator exit code: 1 (13s)
```

Observations: the whole run took 13 s.  `Resolving dependencies` fetched nothing; both
sandboxed `lake build`s found everything up to date (`Replayed Challenge` / `Replayed Solution`
only, 1662 and 1664 jobs, no Mathlib compilation), confirming that `lake comparator` re-uses the
project's existing `.lake` build and does not need `lake exe cache get` here.  The exports use
exactly the target list reproduced in `scripts/replay_nanoda.py`.  The verdict is the same as
the export route: `Illegal axiom detected: 'sorryAx'`, exit 1, before any kernel runs.  (The
`error:` line goes to stderr and interleaves before the second `Exporting` line in the
combined log.)  With a real proof in `Solution.lean` the expected tail is
`Running con-ron kernel on solution ... Running nanoda kernel ... Running Lean default kernel ... Your solution is okay!`
as in Run 2.
