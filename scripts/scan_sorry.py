#!/usr/bin/env python3
"""Textual scan of the project's Lean sources for proof-hygiene escape hatches.

Scans every `.lean` file under the project root (excluding `.lake`, `.git` and, by default,
`docs/`) for the tokens

    sorry  admit  axiom  native_decide  ofReduceBool  unsafe  implemented_by  partial def  opaque

Every hit is printed as `file:line: category: <source line>`.  Hits inside comments or
string literals are classified as prose and only reported (a simple Lean lexer tracks
`--` line comments, nested `/- -/` block comments and string literals).  Hits in code fail
the scan unless they match an allow pattern:

    FILE:DECL    a `sorry`/`admit` in FILE whose enclosing declaration is named DECL
    FILE:LINE    a hit in FILE on physical line LINE (any category)

The default allow list is the deliberate hole `Chazelle.linear_time_triangulation` in
Challenge.lean.  `partial def` is accepted in the metaprogramming files listed in `META_FILES`
(proof-producing tactics and the program-listing generator): they run at elaboration time and
every term they build is checked by the kernel, so their termination is not a soundness issue.  The exit status is 1 when any unexpected code hit exists.

Usage:
    python3 scripts/scan_sorry.py
    python3 scripts/scan_sorry.py --allow Challenge.lean:Chazelle.linear_time_triangulation
    python3 scripts/scan_sorry.py --allow ''          # nothing is allowed (final state)
    python3 scripts/scan_sorry.py --include-docs      # also scan docs/**.lean
"""
from __future__ import annotations

import argparse
import os
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
# Metaprogramming files (tactics building proof terms, listing generator) where `partial def`
# is accepted: the terms they produce are checked by the kernel.
META_FILES = {
    "Chazelle/Hardening/Program/Extract.lean",
    "Chazelle/Hardening/Program/StmtOKGen.lean",
    "Chazelle/Refinement/HookTac.lean",
    "Checks/ProgramListing.lean",
}
DEFAULT_ALLOW = [
    "Challenge.lean:Chazelle.linear_time_triangulation",
]
CATEGORIES = [
    ("sorry", re.compile(r"\bsorry\b")),
    ("admit", re.compile(r"\badmit\b")),
    ("axiom", re.compile(r"\baxiom\b")),
    ("native_decide", re.compile(r"\bnative_decide\b")),
    ("ofReduceBool", re.compile(r"\bofReduceBool\b")),
    ("unsafe", re.compile(r"\bunsafe\b")),
    ("implemented_by", re.compile(r"\bimplemented_by\b")),
    ("partial def", re.compile(r"\bpartial\s+def\b")),
    ("opaque", re.compile(r"\bopaque\b")),
]
DECL_RE = re.compile(
    r"^\s*(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|public|noncomputable|unsafe|partial|nonrec)\s+)*"
    r"(?:theorem|lemma|def|abbrev|instance|structure|inductive|class|opaque|axiom|example)\s+"
    r"([^\s(:{\[]+)?"
)
NAMESPACE_RE = re.compile(r"^\s*namespace\s+([^\s]+)")
END_RE = re.compile(r"^\s*end(?:\s+([^\s]+))?\s*$")
SECTION_RE = re.compile(r"^\s*(?:@\[[^\]]*\]\s*)?(?:public\s+)?section\b")


def code_mask(text: str) -> list[bool]:
    """mask[i] is True when text[i] is code (not in a comment or string literal)."""
    mask = [True] * len(text)
    i, n = 0, len(text)
    while i < n:
        if text.startswith("--", i):
            j = text.find("\n", i)
            j = n if j < 0 else j
            for k in range(i, j):
                mask[k] = False
            i = j
        elif text.startswith("/-", i):
            depth, j = 1, i + 2
            while j < n and depth:
                if text.startswith("/-", j):
                    depth += 1
                    j += 2
                elif text.startswith("-/", j):
                    depth -= 1
                    j += 2
                else:
                    j += 1
            for k in range(i, j):
                mask[k] = False
            i = j
        elif text[i] == '"':
            j = i + 1
            while j < n and text[j] != '"':
                j += 2 if text[j] == "\\" else 1
            j = min(j + 1, n)
            for k in range(i, j):
                mask[k] = False
            i = j
        else:
            i += 1
    return mask


def lean_files(root: Path, include_docs: bool) -> list[Path]:
    out = []
    for d, subdirs, names in os.walk(root, followlinks=False):
        rel = Path(d).relative_to(root)
        subdirs[:] = sorted(s for s in subdirs if s not in {".git", ".lake"}
                            and not (rel == Path(".") and s == "docs" and not include_docs))
        for name in sorted(names):
            if name.endswith(".lean"):
                out.append(Path(d) / name)
    return out


def enclosing_decls(lines: list[str]) -> list[str | None]:
    """For each line, the fully-qualified name of the most recent declaration header."""
    result: list[str | None] = []
    ns: list[str] = []
    current: str | None = None
    for line in lines:
        m = NAMESPACE_RE.match(line)
        if m:
            ns.append(m.group(1))
            current = None
        elif END_RE.match(line):
            m = END_RE.match(line)
            if m and m.group(1) and ns and ns[-1] == m.group(1):
                ns.pop()
            current = None
        elif SECTION_RE.match(line):
            current = None
        else:
            m = DECL_RE.match(line)
            if m:
                name = m.group(1) or "<anonymous>"
                if name.startswith("Chazelle.") or not ns or name == "<anonymous>":
                    current = name
                else:
                    current = ".".join(ns + [name])
        result.append(current)
    return result


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--allow", action="append", default=None,
                    help="allow pattern FILE:DECL or FILE:LINE (repeatable, comma-separated; "
                         f"default: {' '.join(DEFAULT_ALLOW)}; '' allows nothing)")
    ap.add_argument("--include-docs", action="store_true", help="also scan .lean files under docs/")
    ap.add_argument("--quiet-prose", action="store_true", help="do not list hits inside comments/strings")
    args = ap.parse_args()

    allow_raw = DEFAULT_ALLOW if args.allow is None else [x for a in args.allow for x in a.split(",")]
    allow = [a.strip() for a in allow_raw if a.strip()]

    counts = {c: [0, 0] for c, _ in CATEGORIES}  # [code, prose]
    unexpected: list[str] = []
    allowed_hits: list[str] = []
    prose_hits: list[str] = []
    used_allow: set[str] = set()
    files = lean_files(ROOT, args.include_docs)
    for path in files:
        text = path.read_text(encoding="utf-8", errors="replace")
        rel = str(path.relative_to(ROOT))
        mask = code_mask(text)
        lines = text.split("\n")
        decls = enclosing_decls(lines)
        offset = 0
        for lineno, line in enumerate(lines, 1):
            for cat, rx in CATEGORIES:
                for m in rx.finditer(line):
                    in_code = mask[offset + m.start()]
                    counts[cat][0 if in_code else 1] += 1
                    desc = f"{rel}:{lineno}: {cat}: {line.strip()}"
                    if not in_code:
                        prose_hits.append(desc)
                        continue
                    decl = decls[lineno - 1]
                    ok = None
                    if cat == "partial def" and rel in META_FILES:
                        allowed_hits.append(desc + "   [metaprogramming file]")
                        continue
                    for a in allow:
                        f, _, what = a.rpartition(":")
                        if f != rel:
                            continue
                        if what.isdigit() and int(what) == lineno:
                            ok = a
                        elif cat in ("sorry", "admit") and what == decl:
                            ok = a
                    if ok:
                        used_allow.add(ok)
                        allowed_hits.append(f"{desc}   (allowed by {ok}; declaration {decl})")
                    else:
                        unexpected.append(f"{desc}   (declaration {decl})")
            offset += len(line) + 1

    print(f"scanned {len(files)} .lean files under {ROOT} (excluding .lake, .git"
          + ("" if args.include_docs else ", docs") + ")")
    print("summary (code hits / prose hits):")
    for cat, _ in CATEGORIES:
        print(f"  {cat:15s} {counts[cat][0]:4d} / {counts[cat][1]:4d}")
    if prose_hits and not args.quiet_prose:
        print("hits inside comments or strings (informational):")
        for h in prose_hits:
            print("  " + h)
    if allowed_hits:
        print("allowed code hits (deliberate holes):")
        for h in allowed_hits:
            print("  " + h)
    for a in allow:
        if a not in used_allow:
            print(f"note: allow pattern {a} matched nothing")
    if unexpected:
        print(f"FAIL: {len(unexpected)} unexpected code hit(s):")
        for h in unexpected:
            print("  " + h)
        return 1
    print("PASS: no unexpected sorry/admit/axiom/native_decide/ofReduceBool/unsafe/implemented_by/partial def/opaque in code")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
