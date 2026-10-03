#!/usr/bin/env python3
"""Palomar Lean-source requirements check (module header + 10,000-line cap) for the project.

Wraps the unchanged PalomarTemplate copy in scripts/check-lean-sources.py (its scanner
functions follow PalomarSubmission/scripts/source_requirements.py) and applies them to the
project root, exactly as Palomar does: every regular `.lean` file outside `.git`/`.lake`
must begin with `module` (only `--` and plain `/- -/` comments may precede it), be ≤ 10,000
physical lines, be valid UTF-8 and not be a symlink; `lakefile.lean` is exempt from the header.

In addition it reports the Challenge size limits (hard: ≤ 1,000 lines and ≤ 100 KiB;
warning above 300 lines / 32 KiB).

Usage:
    python3 scripts/check_module_headers.py             # check this repository
    python3 scripts/check_module_headers.py --root DIR  # check another checkout
    python3 scripts/check_module_headers.py --exclude docs
Exit status 1 when any file fails a hard requirement.
"""
from __future__ import annotations

import argparse
import importlib.util
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent


def load_checker():
    spec = importlib.util.spec_from_file_location("check_lean_sources", HERE / "check-lean-sources.py")
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)  # type: ignore[union-attr]
    return mod


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--root", default=str(ROOT), help="project root to scan (default: repository root)")
    ap.add_argument("--exclude", action="append", default=[],
                    help="path prefix (relative to root) to skip, repeatable; Palomar skips nothing")
    ap.add_argument("--quiet", action="store_true", help="only print failures and the summary")
    args = ap.parse_args()
    root = Path(args.root).resolve()
    chk = load_checker()

    failed = 0
    checked = 0
    for path in chk.lean_source_files(root):
        rel = path.relative_to(root)
        if any(str(rel).startswith(e.rstrip("/") + "/") or str(rel) == e.rstrip("/") for e in args.exclude):
            continue
        checked += 1
        problems = []
        if path.is_symlink():
            problems.append("must be a regular Lean file, not a symbolic link")
        else:
            try:
                text = path.read_bytes().decode("utf-8")
            except UnicodeDecodeError:
                text = None
                problems.append("source is not valid UTF-8")
            if text is not None:
                if path.name != "lakefile.lean" and not chk.has_module_header(text):
                    problems.append("must use the module header keyword")
                n = chk.physical_lines(text)
                if n > 10_000:
                    problems.append(f"exceeds 10,000 lines ({n}); split into smaller modules")
        if problems:
            failed += 1
            for p in problems:
                print(f"FAIL {rel}: {p}")
        elif not args.quiet:
            print(f"ok   {rel} ({chk.physical_lines(text)} lines)")

    challenge = root / "Challenge.lean"
    if challenge.is_file():
        text = challenge.read_bytes()
        lines = chk.physical_lines(text.decode("utf-8", errors="replace"))
        size = len(text)
        status = "ok"
        if lines > 1000 or size > 100 * 1024:
            status = "FAIL (hard limit 1,000 lines / 100 KiB)"
            failed += 1
        elif lines > 300 or size > 32 * 1024:
            status = "WARNING (above 300 lines / 32 KiB: Palomar issues a mechanical warning)"
        print(f"Challenge.lean: {lines} lines, {size} bytes -> {status}")

    print(f"checked {checked} .lean files under {root}: {failed} failing")
    return int(failed > 0)


if __name__ == "__main__":
    raise SystemExit(main())
