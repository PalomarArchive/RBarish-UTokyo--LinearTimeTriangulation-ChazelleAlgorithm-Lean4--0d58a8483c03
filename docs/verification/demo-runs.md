# Demo runs of the verified RAM programs

The real-number machine semantics of `Chazelle/Spec.lean` (`step`, `run`) is noncomputable.
`Chazelle/Exec/` adds an exact-rational interpreter and proves that it simulates the real
semantics on rational inputs; `Checks/Demo.lean` runs the two verified programs on concrete
polygons, and `scripts/check_triangulation.py` checks the printed triangulations independently.

## Reproduce

```
export PATH=/opt/lean/lean-4.35.0-rc2-linux/bin:$PATH
lake build Chazelle.Exec.Interp Chazelle.Exec.Simulation Chazelle.Exec.Certified
lake env lean Checks/Demo.lean > demo.out        # about 4 s, the runs only print
python3 scripts/check_triangulation.py demo.out --markdown --dump-programs docs/verification
```

## What is proved (all with axioms `propext`, `Classical.choice`, `Quot.sound` only)

* `Chazelle.Exec.step_castConfig`: `step prog (castPoly Pq) (castConfig c) = (stepQ prog Pq c).map castConfig`.
* `Chazelle.Exec.run_castConfig`: `run prog (castPoly Pq) k (castConfig c) = (runStepsQ prog Pq k c).map castConfig`.
* `Chazelle.Exec.runQ_sound`: `runQ prog Pq fuel = some (cq, k)` implies
  `∃ c, run prog (castPoly Pq) k initConfig = some c ∧ AtHalt prog c ∧ c.output = cq.output`.
* `Chazelle.Exec.runQW_runsWithin`: `runQW prog Pq fuel = some (cq, k, w)`, `w ≤ W`, `k + 1 ≤ S` imply
  `RunsWithin prog (castPoly Pq) W S cq.output` (the interpreter records the largest natural word written).
* `Chazelle.Exec.runQ_complete`: a real run reaching `halt` after `k ≤ fuel` steps is found by `runQ`.
* `Chazelle.Exec.earClip_runQ_triangulates`: if `castPoly Pq` is simple, every halting `runQ earClipProgram`
  run outputs a triangulation after at most `70 (n+1)^3 - 1` instructions; `earClip_runQ`: with fuel
  `70 (n+1)^3` the run does halt.  `mountain_runQ_triangulates` / `mountain_runQ`: the same for
  `mountainProgram` on monotone mountains with bound `58 (n+1)`.

So each "halted" line below whose input is simple (resp. a mountain) is, by these theorems, a
triangulation; the Python checker confirms it independently in exact rational arithmetic.

## Programs

| program | instructions | listing |
|---|---|---|
| `Chazelle.EarClip.earClipProgram` | 147 | `docs/verification/earClipProgram.txt` |
| `Chazelle.Mountain.mountainProgram` | 64 | `docs/verification/mountainProgram.txt` |

## Runs and independent checks

"steps k" is the number of executed instructions; `RunsWithin` charges `k + 1` (the final
`halt` included), compared with the proved bound (`70 (n+1)^3` for ear clipping, `58 (n+1)` for
mountains).  "max word" is the largest natural number written along the run (proved word bound
`n + 1` for both programs).  Fuel was `10^6` for every run.

| program | polygon | n | steps k | charged k+1 | proved bound | max word | word bound | triangles | checks |
|---|---|---|---|---|---|---|---|---|---|
| earClip | square | 4 | 179 | 180 | 8750 | 4 | 5 | 2 | all pass (simple, count, valid, area, disjoint, inside, conforming, bounds) |
| earClip | hexagon | 6 | 587 | 588 | 24010 | 6 | 7 | 4 | all pass (simple, count, valid, area, disjoint, inside, conforming, bounds) |
| earClip | L-shape | 6 | 563 | 564 | 24010 | 6 | 7 | 4 | all pass (simple, count, valid, area, disjoint, inside, conforming, bounds) |
| earClip | L-shape-clockwise | 6 | 719 | 720 | 24010 | 6 | 7 | 4 | all pass (simple, count, valid, area, disjoint, inside, conforming, bounds) |
| earClip | comb | 16 | 6948 | 6949 | 343910 | 16 | 17 | 14 | all pass (simple, count, valid, area, disjoint, inside, conforming, bounds) |
| earClip | battlement | 16 | 5715 | 5716 | 343910 | 16 | 17 | 14 | all pass (simple, count, valid, area, disjoint, inside, conforming, bounds) |
| earClip | star | 10 | 2271 | 2272 | 93170 | 10 | 11 | 8 | all pass (simple, count, valid, area, disjoint, inside, conforming, bounds) |
| earClip | collinear-top-20 | 22 | 10456 | 10457 | 851690 | 22 | 23 | 20 | all pass (simple, count, valid, area, disjoint, inside, conforming, bounds) |
| earClip | zigzag-20 | 22 | 14115 | 14116 | 851690 | 22 | 23 | 20 | all pass (simple, count, valid, area, disjoint, inside, conforming, bounds) |
| earClip | zigzag-40 | 42 | 52335 | 52336 | 5565490 | 42 | 43 | 40 | all pass (simple, count, valid, area, disjoint, inside, conforming, bounds) |
| earClip | zigzag-60 | 62 | 114555 | 114556 | 17503290 | 62 | 63 | 60 | all pass (simple, count, valid, area, disjoint, inside, conforming, bounds) |
| mountain | triangle | 3 | 64 | 65 | 232 | 3 | 4 | 1 | all pass (simple, mountain, count, valid, area, disjoint, inside, conforming, bounds) |
| mountain | trapezoid | 4 | 101 | 102 | 290 | 4 | 5 | 2 | all pass (simple, mountain, count, valid, area, disjoint, inside, conforming, bounds) |
| mountain | half-hexagon | 6 | 175 | 176 | 406 | 6 | 7 | 4 | all pass (simple, mountain, count, valid, area, disjoint, inside, conforming, bounds) |
| mountain | staircase-L | 5 | 159 | 160 | 348 | 5 | 6 | 3 | all pass (simple, mountain, count, valid, area, disjoint, inside, conforming, bounds) |
| mountain | comb | 11 | 486 | 487 | 696 | 11 | 12 | 9 | all pass (simple, mountain, count, valid, area, disjoint, inside, conforming, bounds) |
| mountain | equal-heights | 12 | 544 | 545 | 754 | 12 | 13 | 10 | all pass (simple, mountain, count, valid, area, disjoint, inside, conforming, bounds) |
| mountain | zigzag-40 | 42 | 1927 | 1928 | 2494 | 42 | 43 | 40 | all pass (simple, mountain, count, valid, area, disjoint, inside, conforming, bounds) |
| mountain | zigzag-200 | 202 | 9527 | 9528 | 11774 | 202 | 203 | 200 | all pass (simple, mountain, count, valid, area, disjoint, inside, conforming, bounds) |

Checks (exact arithmetic, `fractions.Fraction`): *simple* — the input is simple in the sense of
`Polygon.Simple`; *mountain* — (mountain runs) `(y, x)`-lex increasing chain; *count* — `n − 2`
triangles; *valid* — indices in range, `det ≠ 0`; *area* — sum of triangle areas equals the
polygon's shoelace area; *disjoint* — pairwise disjoint interiors (separating edge line);
*inside* — every centroid strictly inside the polygon; *conforming* — no polygon vertex lies in a
triangle except as a corner; *bounds* — charged steps and max word within the proved bounds.
The checker was also run on hand-made bad inputs (overlapping triangles, a bow-tie, a non-mountain)
and rejects them.

Observations: the mountain program uses about `47 n` instructions on the zig-zag mountains
(bound `58 (n+1)`), so the linear constant is nearly tight; ear clipping on the 62-vertex zig-zag
uses 114,555 instructions, about 0.48 n^3, i.e. 150 times below its cubic bound.  The largest
natural word written is always exactly `n`.

## Sample outputs

```
CASE earClip square
POLY 0 0 1 0 1 1 0 1
TRIS 0 1 2 0 2 3
STATUS halted STEPS 179 CHARGED 180 BOUND 8750 WORD 4 WORDBOUND 5
```

```
CASE earClip L-shape
POLY 0 0 2 0 2 1 1 1 1 2 0 2
TRIS 0 1 2 0 2 3 0 3 4 0 4 5
STATUS halted STEPS 563 CHARGED 564 BOUND 24010 WORD 6 WORDBOUND 7
```

```
CASE earClip comb
POLY 0 0 3 0 6 0 6 3/2 6 3 5 3 5 1 4 1 4 3 3 3 3 1 2 1 2 3 1 3 1 1 0 1
TRIS 3 4 5 3 5 6 7 8 9 7 9 10 11 12 13 11 13 14 14 15 0 14 0 1 14 1 2 2 3 6 2 6 7 2 7 10 2 10 11 2 11 14
STATUS halted STEPS 6948 CHARGED 6949 BOUND 343910 WORD 16 WORDBOUND 17
```

```
CASE mountain equal-heights
POLY 0 0 1 0 2 0 3 0 4 0 5 1 1 2 2 2 3 2 4 2 5 2 0 3
TRIS 3 4 5 2 3 5 1 2 5 0 1 5 0 5 6 9 10 11 8 9 11 7 8 11 6 7 11 0 6 11
STATUS halted STEPS 544 CHARGED 545 BOUND 754 WORD 12 WORDBOUND 13
```
