#!/usr/bin/env python3
"""Independent kernel replay of a module's theorems (leanexport + nanoda + leanchecker + con-ron).

For each MODULE (default: Solution and Challenge):

 1. `LEAN_ABORT_ON_PANIC=1 lake env leanexport MODULE -- <targets>` writes an NDJSON export
    (lean4export format 3.1.0) to .lake/verification/export-<MODULE>.ndjson.  The targets are
    exactly what `lake comparator` exports (see Lake/CLI/Check.lean `compareIt`): the
    theorem names, the permitted axioms, `Quot`/`Quot.mk`/`Quot.lift`/`Quot.ind`, the kernel's
    primitive constants (Nat.add, ..., outParam) and the definition holes.  Only the
    transitive closure of those constants is exported (~34 MB, a few seconds); the export is
    therefore directly usable with `lake comparator --challenge-from-export/--solution-from-export`.
    The theorem names come from comparator.json unless `--theorem` is given.
    `--all-decls` instead exports the closure of *every* declaration of MODULE (found by the
    same environment walk as audit_axioms.py, minus code-generation artefacts: constants whose
    safety is `unsafe` or `partial` -- e.g. the `foo._unsafe_rec` companions of structurally
    recursive definitions, which the external kernels reject by design -- and non-theorem
    constants with implementation-detail names, `Lean.Name.isInternalDetail` after stripping
    the private prefix, such as `match_n`/`_sunfold`; these are reachable through the closure
    of whatever uses them anyway.  Every skipped constant and its reason is recorded).
    `--full` exports the whole environment (~1.3 GB, ~90 s: the entire Mathlib closure).
    `--library` replaces the MODULE list by every module `public import`ed by Chazelle.lean,
    exported *together* as one unit `Chazelle-library` (one export, one record); combined
    with `--all-decls --paranoid` this replays the whole development in one invocation.
 2. The export is scanned: SHA-256, size, number of declaration records (def/thm/axiom/
    inductive/opaque/quot), and the *names of every axiom record*.  Any axiom outside
    {propext, Classical.choice, Quot.sound} fails loudly (`--expect-sorry` downgrades a
    `sorryAx` to a recorded expectation, for replaying the Challenge, which is a sorried
    statement by design).
 3. Kernels, each timed: `nanoda_bin <config.json>` (permitted_axioms = the three,
    unpermitted_axiom_hard_error = true, Nat/String extensions on, pretty printer to stdout so
    the axioms it admitted are echoed), `leanchecker --from-export`, `con-ron --jobs=N`.
    `--paranoid` adds `leanchecker-paranoid`, `lean4lean --import` and `con-leche`, i.e. every
    checker `lake comparator --paranoid` would run.
 4. A record is appended to logs/replay.md (not tracked); exports are never committed
    (.lake/ is ignored), only their hashes and sizes.

Exit status: 0 only if every kernel accepted every module and no unexpected axiom appeared.

Usage:
    python3 scripts/replay_nanoda.py                      # Solution and Challenge (Challenge with --expect-sorry implied)
    python3 scripts/replay_nanoda.py Solution
    python3 scripts/replay_nanoda.py Chazelle.Machine.Basic --theorem Chazelle.Machine.step_halt
    python3 scripts/replay_nanoda.py Chazelle.Machine.Basic --all-decls
    python3 scripts/replay_nanoda.py Solution --paranoid
    python3 scripts/replay_nanoda.py --library --all-decls --paranoid   # the whole Chazelle.* library
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
LEAN_BIN = Path("/opt/lean/lean-4.35.0-rc2-linux/bin")
PERMITTED = ["propext", "Classical.choice", "Quot.sound"]
DEFAULT_THEOREMS = ["Chazelle.linear_time_triangulation"]
OUT_DIR = ROOT / ".lake" / "verification"
RECORD = ROOT / "logs" / "replay.md"
# `primitiveTargets` in Lake/CLI/Check.lean (toolchain v4.35.0-rc2)
PRIMITIVE = ["Nat.add", "Nat.sub", "Nat.mul", "Nat.pow", "Nat.gcd", "Nat.div", "Nat.mod", "Nat.beq",
             "Nat.ble", "Nat.land", "Nat.lor", "Nat.xor", "Nat.shiftLeft", "Nat.shiftRight",
             "String.ofList", "Char.ofNat", "List", "eagerReduce", "Nat", "String", "String.mk",
             "Char", "optParam", "autoParam", "semiOutParam", "outParam"]
BUILTIN_QUOT = ["Quot", "Quot.mk", "Quot.lift", "Quot.ind"]
DECL_KEYS = ("def", "thm", "axiom", "inductive", "opaque", "quot")


def env_with_lean() -> dict[str, str]:
    env = dict(os.environ)
    env["PATH"] = str(LEAN_BIN) + os.pathsep + env.get("PATH", "")
    env["LEAN_ABORT_ON_PANIC"] = "1"
    return env


def sh(cmd: list[str], **kw) -> tuple[int, str, float]:
    start = time.time()
    p = subprocess.run(cmd, cwd=ROOT, env=env_with_lean(), capture_output=True, text=True, **kw)
    return p.returncode, p.stdout + p.stderr, time.time() - start


def comparator_targets(theorems: list[str], definitions: list[str], permitted: list[str]) -> list[str]:
    builtin = BUILTIN_QUOT if "Quot.sound" in permitted else []
    return builtin + theorems + permitted + PRIMITIVE + definitions


LIBRARY_ROOT = ROOT / "Chazelle.lean"
LIBRARY_UNIT = "Chazelle-library"

# Same environment walk as audit_axioms.py (every constant whose defining module is one of
# ours), but code-generation artefacts are not export targets:
#  * `unsafe`/`partial` constants (`ConstantInfo.isUnsafe`/`isPartial`): the `foo._unsafe_rec`
#    companions the compiler emits for structurally recursive definitions.  They are never
#    used by a proof, `lake comparator` never exports them (it exports the theorem closure),
#    and nanoda/con-ron/con-leche reject them by design ("definition with safety 'partial'").
#  * non-theorem constants with implementation-detail names (`Lean.Name.isInternalDetail`
#    after `privateToUserName`, i.e. a component starting with `_`, or `match_n`, `eq_n`,
#    `proof_n`, ...; private theorems and `eq_n`/`proof_n` *theorems* are kept): `match_n`,
#    `_sunfold`, `_proof_n` definitions and the like, which reach the export through the
#    closure of whatever uses them.
LIST_HEADER = """module

-- GENERATED by scripts/replay_nanoda.py; do not edit.  Not part of the `Checks` root import.
{imports}

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let ours : Array Name := #[{modules}]
  let mut kept := 0
  let mut skipped := 0
  for (n, c) in env.constants.map₁.toList do
    if let some idx := env.getModuleIdxFor? n then
      let mod := env.header.moduleNames[idx.toNat]!
      if ours.contains mod then
        let reason : Option String :=
          if c.isUnsafe then some "unsafe"
          else if c.isPartial then some "partial"
          else if !c.isTheorem && (privateToUserName n).isInternalDetail then some "internal-detail name"
          else none
        match reason with
        | some r =>
          IO.println s!"SKIP\\t{{n}}\\t{{mod}}\\t{{r}}"
          skipped := skipped + 1
        | none =>
          IO.println s!"DECL\\t{{n}}\\t{{mod}}"
          kept := kept + 1
  IO.println s!"COUNT\\t{{kept}}\\t{{skipped}}"
"""


def library_modules() -> list[str]:
    """Every module `public import`ed by Chazelle.lean, in file order."""
    mods = []
    for line in LIBRARY_ROOT.read_text(encoding="utf-8").splitlines():
        m = re.match(r"^public import (Chazelle(?:\.[A-Za-z0-9_]+)*)\s*$", line)
        if m:
            mods.append(m.group(1))
    if not mods:
        raise SystemExit(f"error: no `public import Chazelle.…` lines found in {LIBRARY_ROOT}")
    return mods


def module_declarations(unit: str, modules: list[str]) -> tuple[list[str], list[tuple[str, str, str]]]:
    """(export targets, skipped [(name, module, reason)]) over all constants of MODULES."""
    OUT_DIR.mkdir(parents=True, exist_ok=True)
    path = OUT_DIR / f"ListDecls-{unit.replace('.', '_')}.lean"
    path.write_text(LIST_HEADER.format(imports="\n".join(f"import all {m}" for m in modules),
                                       modules=", ".join(f"`{m}" for m in modules)), encoding="utf-8")
    rc, out, _ = sh(["lake", "env", "lean", str(path)])
    if rc != 0:
        sys.stderr.write(out)
        raise SystemExit(f"error: could not enumerate the declarations of {unit}")
    decls: list[str] = []
    skipped: list[tuple[str, str, str]] = []
    count = None
    for line in out.splitlines():
        parts = line.rstrip("\r\n").split("\t")
        if parts[0] == "DECL" and len(parts) == 3:
            decls.append(parts[1])
        elif parts[0] == "SKIP" and len(parts) == 4:
            skipped.append((parts[1], parts[2], parts[3]))
        elif parts[0] == "COUNT" and len(parts) == 3:
            count = (int(parts[1]), int(parts[2]))
    if count != (len(decls), len(skipped)):
        sys.stderr.write(out)
        raise SystemExit(f"error: could not parse the declaration list of {unit} "
                         f"(COUNT={count}, parsed={len(decls)}/{len(skipped)})")
    return sorted(decls), sorted(skipped)


def export(modules: list[str], targets: list[str] | None, out: Path) -> tuple[float, str]:
    """Run leanexport; returns (seconds, command as recorded).

    Long target lists (--all-decls) are also written next to the export as
    `targets-<unit>.txt` (one name per line) and the recorded command refers to that file
    instead of inlining hundreds of names."""
    cmd = ["lake", "env", "leanexport"] + modules
    shown = list(cmd)
    if targets is not None:
        cmd += ["--"] + targets
        if len(targets) > 64:
            tfile = out.with_name("targets-" + out.name.removeprefix("export-").removesuffix(".ndjson") + ".txt")
            tfile.write_text("\n".join(targets) + "\n", encoding="utf-8")
            shown += ["--", f"$(cat {tfile.relative_to(ROOT) if tfile.is_relative_to(ROOT) else tfile})",
                      f"# {len(targets)} targets, SHA-256 {hashlib.sha256(tfile.read_bytes()).hexdigest()}"]
        else:
            shown += ["--"] + targets
    start = time.time()
    with out.open("wb") as fh:
        p = subprocess.run(cmd, cwd=ROOT, env=env_with_lean(), stdout=fh, stderr=subprocess.PIPE)
    secs = time.time() - start
    if p.returncode != 0 or out.stat().st_size == 0:
        sys.stderr.write(p.stderr.decode(errors="replace"))
        raise SystemExit(f"error: leanexport {' '.join(modules)} failed (exit {p.returncode})")
    return secs, " ".join(shown)


def scan_export(path: Path) -> dict:
    """SHA-256, size, declaration counts and the names of all axiom records."""
    names: dict[int, tuple[int, str]] = {0: (0, "")}
    axiom_ids: list[int] = []
    counts = {k: 0 for k in DECL_KEYS}
    h = hashlib.sha256()
    n_lines = 0
    meta = None
    with path.open("rb") as fh:
        for raw in fh:
            h.update(raw)
            n_lines += 1
            if raw.startswith(b'{"in":'):
                rec = json.loads(raw)
                if "str" in rec:
                    names[rec["in"]] = (rec["str"]["pre"], rec["str"]["str"])
                else:
                    names[rec["in"]] = (rec["num"]["pre"], str(rec["num"]["i"]))
                continue
            for k in DECL_KEYS:
                if raw.startswith(b'{"' + k.encode() + b'":'):
                    counts[k] += 1
                    if k == "axiom":
                        axiom_ids.append(json.loads(raw)["axiom"]["name"])
                    break
            else:
                if raw.startswith(b'{"meta":'):
                    meta = json.loads(raw)["meta"]

    def resolve(i: int) -> str:
        parts = []
        while i:
            pre, s = names[i]
            parts.append(s)
            i = pre
        return ".".join(reversed(parts))

    return {
        "sha256": h.hexdigest(),
        "size": path.stat().st_size,
        "lines": n_lines,
        "counts": counts,
        "declarations": sum(counts.values()),
        "axioms": sorted(resolve(i) for i in axiom_ids),
        "meta": meta,
    }


def nanoda_config(export_path: Path, cfg_path: Path, permitted: list[str], threads: int) -> None:
    cfg = {
        "export_file_path": str(export_path),
        "use_stdin": False,
        "permitted_axioms": permitted,
        "unpermitted_axiom_hard_error": True,
        "nat_extension": True,
        "string_extension": True,
        "num_threads": threads,
        "pp_declars": [],
        "pp_to_stdout": True,
        "print_success_message": True,
    }
    cfg_path.write_text(json.dumps(cfg, indent=2) + "\n", encoding="utf-8")


# Fuel for lean4lean's lazy delta reduction (its default is too small for this development).
LEAN4LEAN_LAZY_DELTA = 1000000000

ALL_KERNELS = ["nanoda", "leanchecker", "con-ron", "leanchecker-paranoid", "lean4lean", "con-leche"]


def run_kernels(export_path: Path, permitted: list[str], jobs: int, paranoid: bool,
                only: list[str] | None = None) -> list[dict]:
    cfg_path = export_path.with_suffix(".nanoda.json")
    nanoda_config(export_path, cfg_path, permitted, jobs)
    kernels = [
        ("nanoda", [str(LEAN_BIN / "nanoda_bin"), str(cfg_path)]),
        ("leanchecker", [str(LEAN_BIN / "leanchecker"), "--from-export", str(export_path)]),
        ("con-ron", [str(LEAN_BIN / "con-ron"), f"--jobs={jobs}", str(export_path)]),
    ]
    if paranoid:
        kernels += [
            ("leanchecker-paranoid", [str(LEAN_BIN / "leanchecker-paranoid"), "--from-export", str(export_path)]),
            # lean4lean's default `lazyDelta` fuel is exhausted on large definitional unfoldings
            # (e.g. Chazelle.Core.ShotList.leafCmp_exec: "(kernel) deterministic timeout"); fuel only
            # bounds the work, it never makes a check succeed that would otherwise fail.
            ("lean4lean", ["lake", "env", str(LEAN_BIN / "lean4lean"),
                           f"--config:lazyDelta={LEAN4LEAN_LAZY_DELTA}", "--import", str(export_path)]),
            ("con-leche", [str(LEAN_BIN / "con-leche"), f"--jobs={jobs}", str(export_path)]),
        ]
    if only is not None:
        kernels = [(n, c) for n, c in kernels if n in only]
    results = []
    for name, cmd in kernels:
        print(f"  running {name} ...", end="", flush=True)
        rc, out, secs = sh(cmd)
        out = out.strip()
        summary = out.splitlines()[-1] if out else ""
        if name in ("con-ron", "con-leche"):
            m = re.search(rf"^{name}: (accepted|declined|rejected).*", out, re.M)
            summary = m.group(0) if m else summary
        if name == "nanoda":
            m = re.search(r"Checked \d+ declarations.*", out) or re.search(r"^(Error:|thread 'main' panicked).*", out, re.M)
            summary = m.group(0) if m else summary
            admitted = [re.sub(r"\.\{.*$", "", a) for a in re.findall(r"^axiom (\S+)", out, re.M)]
            summary += f"  [axioms admitted: {', '.join(admitted) or 'none'}]"
        print(f" exit {rc} in {secs:.1f}s: {summary}")
        results.append({"kernel": name, "cmd": " ".join(cmd), "exit": rc, "secs": secs,
                        "summary": summary, "output": out})
    return results


def append_record(text: str) -> None:
    RECORD.parent.mkdir(parents=True, exist_ok=True)
    if not RECORD.exists():
        RECORD.write_text("# Independent kernel replays (scripts/replay_nanoda.py)\n\n"
                          "Exports live in `.lake/verification/` (not committed); each run records their "
                          "SHA-256 and size.  Newest record last.\n", encoding="utf-8")
    with RECORD.open("a", encoding="utf-8") as fh:
        fh.write(text)


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("modules", nargs="*", default=["Solution", "Challenge"], help="modules to export and replay")
    ap.add_argument("--theorem", action="append", default=None,
                    help="theorem name(s) whose closure to export (default: theorem_names of comparator.json)")
    ap.add_argument("--all-decls", action="store_true", help="export the closure of every declaration of the module")
    ap.add_argument("--full", action="store_true", help="export the whole environment (very large)")
    ap.add_argument("--library", action="store_true",
                    help=f"replay every module `public import`ed by Chazelle.lean as one unit `{LIBRARY_UNIT}` "
                         "(instead of the MODULE arguments); usually with --all-decls")
    ap.add_argument("--expect-sorry", action="store_true",
                    help="tolerate a sorryAx axiom record in the export (records it, still runs the kernels)")
    ap.add_argument("--paranoid", action="store_true", help="also run leanchecker-paranoid, lean4lean and con-leche")
    ap.add_argument("--kernels", default=None,
                    help="comma-separated subset of " + ",".join(ALL_KERNELS) + " to run (default: the first "
                         "three, all six with --paranoid); lets a long replay be split across invocations")
    ap.add_argument("--jobs", type=int, default=2, help="worker threads for nanoda/con-ron (default 2)")
    ap.add_argument("--out-dir", default=str(OUT_DIR), help="where exports are written (default .lake/verification)")
    ap.add_argument("--no-record", action="store_true", help="do not append to logs/replay.md")
    ap.add_argument("--keep-going", action="store_true", help="continue with the next module after a failure")
    args = ap.parse_args()

    out_dir = Path(args.out_dir)
    out_dir.mkdir(parents=True, exist_ok=True)
    cfg = {}
    if (ROOT / "comparator.json").exists():
        cfg = json.loads((ROOT / "comparator.json").read_text(encoding="utf-8"))
    theorems = args.theorem or cfg.get("theorem_names", DEFAULT_THEOREMS)
    definitions = cfg.get("definition_names", [])
    permitted = cfg.get("permitted_axioms", PERMITTED)
    if set(permitted) - set(PERMITTED):
        raise SystemExit(f"error: comparator.json permits axioms outside {PERMITTED}: {permitted}")

    # Each unit is (label, [modules]); a plain MODULE is a unit of its own.
    if args.library:
        if args.modules != ap.get_default("modules"):
            ap.error("--library replaces the MODULE arguments; do not give both")
        units = [(LIBRARY_UNIT, library_modules())]
    else:
        units = [(m, [m]) for m in args.modules]

    overall_ok = True
    for module, modules in units:
        print(f"== {module}" + (f" ({len(modules)} modules: {' '.join(modules)})" if len(modules) > 1 else ""))
        expect_sorry = args.expect_sorry or (module == "Challenge" and args.theorem is None and not args.all_decls)
        skipped: list[tuple[str, str, str]] = []
        if args.full:
            targets = None
            mode = "full environment"
        elif args.all_decls:
            print("  enumerating declarations ...", end="", flush=True)
            decls, skipped = module_declarations(module, modules)
            targets = comparator_targets(decls, definitions, permitted)
            mode = (f"closure of all {len(decls)} declarations of {module} (+ comparator targets); "
                    f"{len(skipped)} constants skipped as code-generation artefacts")
            print(f" {len(decls)} targets, {len(skipped)} skipped")
            for name, mod, reason in skipped:
                print(f"    skipped ({reason}): {name}" + (f" [{mod}]" if len(modules) > 1 else ""))
        else:
            targets = comparator_targets(theorems, definitions, permitted)
            mode = f"comparator targets for theorems {theorems}"
        export_path = out_dir / f"export-{module}.ndjson"
        print(f"  exporting ({mode}) ...", end="", flush=True)
        secs, cmd = export(modules, targets, export_path)
        info = scan_export(export_path)
        print(f" {info['size']} bytes in {secs:.1f}s, sha256 {info['sha256'][:16]}..., "
              f"{info['declarations']} declaration records, axioms: {', '.join(info['axioms'])}")
        unexpected = [a for a in info["axioms"] if a not in permitted]
        tolerated = [a for a in unexpected if a == "sorryAx" and expect_sorry]
        unexpected = [a for a in unexpected if a not in tolerated]
        ok = True
        if unexpected:
            print(f"  FAIL: export declares axioms outside the permitted set: {unexpected}")
            ok = False
        if tolerated:
            print(f"  note: export declares sorryAx (expected for {module}; the kernels are still run)")

        only = None
        if args.kernels is not None:
            only = [k.strip() for k in args.kernels.split(",") if k.strip()]
            bad = [k for k in only if k not in ALL_KERNELS]
            if bad:
                raise SystemExit(f"error: unknown kernel(s) {bad}; choose from {ALL_KERNELS}")
        results = run_kernels(export_path, permitted, args.jobs, args.paranoid or bool(only), only)
        rejected = [r["kernel"] for r in results if r["exit"] != 0]
        if tolerated:
            # A sorried module: nanoda refuses the unpermitted axiom and con-ron "declines" the
            # declaration using it; only Lean's own kernel (leanchecker, which does not police
            # axioms) is expected to accept.  That outcome is recorded, not counted as failure.
            leanchecker_ok = all(r["exit"] == 0 for r in results if r["kernel"].startswith("leanchecker"))
            ok = ok and leanchecker_ok
            verdict = ("EXPECTED-REJECT (sorryAx tolerated; rejected by " + ", ".join(rejected) + ")") if ok \
                else "FAIL (sorryAx tolerated but Lean's kernel rejected the export)"
        else:
            ok = ok and not rejected
            verdict = "PASS" if ok else "FAIL (rejected by " + ", ".join(rejected) + ")" if rejected else "FAIL"
        print(f"  {verdict}")
        overall_ok = overall_ok and ok

        if not args.no_record:
            lines = [f"\n## {time.strftime('%Y-%m-%d %H:%M:%S %Z')} — module `{module}` — {verdict}\n",
                     f"- command: `{cmd}`"]
            if len(modules) > 1:
                lines.append(f"- modules ({len(modules)}, from `{LIBRARY_ROOT.name}`): {', '.join(modules)}")
            lines += [
                f"- export: `{export_path.relative_to(ROOT) if export_path.is_relative_to(ROOT) else export_path}`"
                f" — {info['size']} bytes, {info['lines']} records, SHA-256 `{info['sha256']}`",
                f"- exporter: lean4export {info['meta']['exporter']['version'] if info['meta'] else '?'}, "
                f"Lean {info['meta']['lean']['version'] if info['meta'] else '?'}",
                f"- export mode: {mode}",
                f"- declaration records: {info['declarations']} "
                f"({', '.join(f'{k}={v}' for k, v in info['counts'].items())})",
                f"- axiom records in export: {', '.join(info['axioms']) or 'none'}"
                + (f" — **unexpected: {unexpected}**" if unexpected else "")
                + (" — sorryAx tolerated (`--expect-sorry`)" if tolerated else ""),
                f"- export time: {secs:.1f}s"]
            if args.all_decls:
                by_reason: dict[str, list[str]] = {}
                for name, mod, reason in skipped:
                    by_reason.setdefault(reason, []).append(name)
                lines.append(f"- skipped as code-generation artefacts (not export targets): {len(skipped)}"
                             + ("".join(f"\n  - {reason} ({len(names)}): " + ", ".join(f"`{n}`" for n in names)
                                        for reason, names in sorted(by_reason.items())) if skipped else " — none"))
            lines.append("- kernels:")
            for r in results:
                lines.append(f"  - {r['kernel']}: exit {r['exit']}, {r['secs']:.1f}s — {r['summary']}")
            lines.append(f"- git HEAD: {git_head()}")
            append_record("\n".join(lines) + "\n")
        if not ok and not args.keep_going:
            break
    print("OVERALL:", "PASS" if overall_ok else "FAIL")
    return 0 if overall_ok else 1


def git_head() -> str:
    try:
        return subprocess.run(["git", "rev-parse", "HEAD"], cwd=ROOT, capture_output=True, text=True).stdout.strip() or "n/a"
    except OSError:
        return "n/a"


if __name__ == "__main__":
    raise SystemExit(main())
