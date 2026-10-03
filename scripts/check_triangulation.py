#!/usr/bin/env python3
"""Independent exact checker for the triangulations printed by Checks/Demo.lean.

Reads the output of `lake env lean Checks/Demo.lean` (stdin or a file), and for every

    CASE <program> <name>
    POLY x0 y0 x1 y1 ...
    TRIS a0 b0 c0 ...
    STATUS halted STEPS k CHARGED k+1 BOUND B WORD w WORDBOUND W

block checks, in exact rational arithmetic (fractions.Fraction):

  simple      the input polygon is simple (>= 3 pairwise distinct vertices; two distinct edges
              meet exactly in their shared endpoints -- the definition in Chazelle/Spec.lean)
  mountain    (mountain cases only) vertices strictly increasing in (y, x)-lex order
  count       exactly n - 2 triangles
  valid       indices in range, nondegenerate (det != 0)
  area        sum of triangle areas = polygon area (shoelace)
  disjoint    pairwise disjoint interiors (separating-axis test over the six edges)
  inside      every triangle's centroid lies strictly inside the polygon
  conforming  no polygon vertex lies in a triangle except as one of its corners
  bounds      CHARGED <= BOUND and WORD <= WORDBOUND

Together, area + disjoint + inside make the union of the triangles equal to the filled polygon
up to a null set, and conforming rules out T-junctions.  (This is only an independent sanity
check; the correctness proof is `Chazelle.Exec.earClip_runQ_triangulates`.)

Usage:
    lake env lean Checks/Demo.lean > demo.out
    python3 scripts/check_triangulation.py demo.out [--markdown] [--dump-programs DIR]
Exit status 1 if any check fails.
"""
from __future__ import annotations

import argparse
import sys
from fractions import Fraction
from itertools import combinations
from pathlib import Path


def det(a, b, c):
    return (b[0] - a[0]) * (c[1] - a[1]) - (c[0] - a[0]) * (b[1] - a[1])


def on_segment(p, a, b):
    """p lies on the closed segment [a, b]."""
    if det(a, b, p) != 0:
        return False
    return min(a[0], b[0]) <= p[0] <= max(a[0], b[0]) and min(a[1], b[1]) <= p[1] <= max(a[1], b[1])


def seg_intersection_points(a, b, c, d):
    """The intersection of closed segments [a,b] and [c,d]: returns 'empty', a set of points
    (when it is finite and we know it), or 'overlap' (infinitely many points)."""
    d1, d2, d3, d4 = det(c, d, a), det(c, d, b), det(a, b, c), det(a, b, d)
    if d1 == 0 and d2 == 0:  # collinear
        pts = {p for p in (a, b) if on_segment(p, c, d)} | {p for p in (c, d) if on_segment(p, a, b)}
        if len(pts) >= 2:
            return "overlap"
        return pts
    if ((d1 > 0 and d2 > 0) or (d1 < 0 and d2 < 0)) or ((d3 > 0 and d4 > 0) or (d3 < 0 and d4 < 0)):
        return set()
    # proper or touching intersection: a single point
    t = d1 / (d1 - d2)
    return {(a[0] + t * (b[0] - a[0]), a[1] + t * (b[1] - a[1]))}


def is_simple(P):
    n = len(P)
    if n < 3 or len(set(P)) != n:
        return False
    edges = [(P[i], P[(i + 1) % n]) for i in range(n)]
    for i, j in combinations(range(n), 2):
        a, b = edges[i]
        c, d = edges[j]
        common = {a, b} & {c, d}
        inter = seg_intersection_points(a, b, c, d)
        if inter == "overlap" or inter != common:
            return False
    return True


def is_mountain(P):
    return all((P[i][1], P[i][0]) < (P[i + 1][1], P[i + 1][0]) for i in range(len(P) - 1))


def signed_area2(P):
    n = len(P)
    return sum(P[i][0] * P[(i + 1) % n][1] - P[(i + 1) % n][0] * P[i][1] for i in range(n))


def point_in_polygon_strict(p, P):
    """Even-odd rule; returns False on the boundary."""
    n = len(P)
    for i in range(n):
        if on_segment(p, P[i], P[(i + 1) % n]):
            return False
    inside = False
    for i in range(n):
        a, b = P[i], P[(i + 1) % n]
        if (a[1] > p[1]) != (b[1] > p[1]):
            x = a[0] + (p[1] - a[1]) * (b[0] - a[0]) / (b[1] - a[1])
            if x > p[0]:
                inside = not inside
    return inside


def interiors_disjoint(T1, T2):
    """Two nondegenerate triangles have disjoint interiors iff some edge line of one of them
    weakly separates them."""
    for tri, other in ((T1, T2), (T2, T1)):
        orient = det(*tri)
        for i in range(3):
            a, b = tri[i], tri[(i + 1) % 3]
            # the triangle is on the side where sign(det(a,b,.)) == sign(orient)
            if all(det(a, b, q) * orient <= 0 for q in other):
                return True
    return False


def in_closed_triangle(p, tri):
    s = [det(tri[i], tri[(i + 1) % 3], p) for i in range(3)]
    return all(x >= 0 for x in s) or all(x <= 0 for x in s)


def check_case(prog, name, P, tris, status):
    n = len(P)
    res = {}
    res["simple"] = is_simple(P)
    if prog == "mountain":
        res["mountain"] = is_mountain(P)
    res["count"] = len(tris) == n - 2
    valid = all(0 <= i < n for t in tris for i in t) and all(det(P[t[0]], P[t[1]], P[t[2]]) != 0 for t in tris if all(0 <= i < n for i in t))
    res["valid"] = valid
    if not valid:
        return res
    T = [(P[a], P[b], P[c]) for a, b, c in tris]
    res["area"] = sum(abs(det(*t)) for t in T) == abs(signed_area2(P))
    res["disjoint"] = all(interiors_disjoint(s, t) for s, t in combinations(T, 2))
    res["inside"] = all(point_in_polygon_strict(((t[0][0] + t[1][0] + t[2][0]) / 3, (t[0][1] + t[1][1] + t[2][1]) / 3), P) for t in T)
    res["conforming"] = all(not in_closed_triangle(v, t) or v in t for t in T for v in P)
    res["bounds"] = status["CHARGED"] <= status["BOUND"] and status["WORD"] <= status["WORDBOUND"]
    return res


def parse(lines):
    cases, programs = [], {}
    cur, prog_name, listing = None, None, None
    for line in lines:
        line = line.rstrip("\n")
        if listing is not None:
            if line.startswith("END "):
                programs[prog_name] = listing
                listing = None
            else:
                listing.append(line)
            continue
        if line.startswith("PROGRAM "):
            prog_name = line.split()[1]
            listing = [line]
        elif line.startswith("CASE "):
            _, prog, name = line.split(maxsplit=2)
            cur = {"prog": prog, "name": name}
            cases.append(cur)
        elif line.startswith("POLY"):
            xs = [Fraction(v) for v in line.split()[1:]]
            cur["P"] = [(xs[i], xs[i + 1]) for i in range(0, len(xs), 2)]
        elif line.startswith("TRIS"):
            xs = [int(v) for v in line.split()[1:]]
            cur["T"] = [tuple(xs[i:i + 3]) for i in range(0, len(xs), 3)]
        elif line.startswith("STATUS"):
            parts = line.split()
            cur["status"] = {"state": parts[1]}
            for k, v in zip(parts[2::2], parts[3::2]):
                cur["status"][k] = int(v)
    return cases, programs


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("file", nargs="?", help="demo output (default: stdin)")
    ap.add_argument("--markdown", action="store_true", help="print a Markdown table")
    ap.add_argument("--dump-programs", metavar="DIR", help="write the printed instruction listings to DIR/<name>.txt")
    args = ap.parse_args()
    lines = Path(args.file).read_text().splitlines() if args.file else sys.stdin.read().splitlines()
    cases, programs = parse(lines)
    if args.dump_programs:
        for name, listing in programs.items():
            Path(args.dump_programs, f"{name}.txt").write_text("\n".join(listing) + "\n")
    ok_all = True
    checks = ["simple", "mountain", "count", "valid", "area", "disjoint", "inside", "conforming", "bounds"]
    if args.markdown:
        print("| program | polygon | n | steps k | charged k+1 | proved bound | max word | word bound | triangles | checks |")
        print("|---|---|---|---|---|---|---|---|---|---|")
    for c in cases:
        st = c["status"]
        if st["state"] != "halted":
            ok_all = False
            print(f"{c['prog']} {c['name']}: run did not halt ({st})")
            continue
        res = check_case(c["prog"], c["name"], c["P"], c["T"], st)
        ok = all(res.values())
        ok_all &= ok
        summary = "all pass" if ok else "FAIL: " + ", ".join(k for k in checks if k in res and not res[k])
        if args.markdown:
            print(f"| {c['prog']} | {c['name']} | {len(c['P'])} | {st['STEPS']} | {st['CHARGED']} | {st['BOUND']} | "
                  f"{st['WORD']} | {st['WORDBOUND']} | {len(c['T'])} | {summary} ({', '.join(k for k in checks if k in res)}) |")
        else:
            print(f"{c['prog']:9} {c['name']:22} n={len(c['P']):4} steps={st['STEPS']:7} bound={st['BOUND']:9} "
                  f"word={st['WORD']}/{st['WORDBOUND']} tris={len(c['T'])}: {summary}")
    return 0 if ok_all else 1


if __name__ == "__main__":
    sys.exit(main())
