module

public import Chazelle.Hardening.Rational.Words
public import Chazelle.Hardening.Rational.Check
public import Chazelle.Hardening.Rational.Guarded
public import Chazelle.EarClip.Theorem
public import Chazelle.Mountain.RamTheorem
public meta import Chazelle.Hardening.Rational.Words
public meta import Chazelle.Hardening.Rational.Check
public meta import Chazelle.Hardening.Rational.Guarded
public meta import Chazelle.EarClip.Theorem
public meta import Chazelle.Mountain.RamTheorem

/-!
# Demo: the exact-rational interpreter on concrete programs and polygons

Not imported by the library or by `Checks.lean`; it only prints.  Run it with

    lake env lean Checks/RationalDemo.lean

It runs small hand-written programs (showing halting, faults on division by zero and on a bad
program counter, fuel exhaustion) and the verified programs `earClipProgram` and
`mountainProgram` with the interpreter of `Chazelle/Hardening/Rational/Interp.lean`
(`qexec`, `qexecW`), which is proved to agree step for step with the real RAM of
`Chazelle/Spec.lean` (`step_toConfig`, `run_toConfig`, `qexec_eq_some_iff`,
`runsWithin_iff_qexecW`).

For each run it prints the number `k` of executed instructions (the real-RAM cost is `k + 1`,
counting the final `halt`), the largest natural word `w`, the output, the verdict of the
computable `RunsWithin` decision procedure `checkRunsWithin` (`checkRunsWithin_iff`) against
the proved bounds, and of the partial output check `checkTriangleList`
(`checkTriangleList_iff`: valid triangles, exactly `n - 2` of them, every vertex used).
It also prints the native wall-clock time of the interpreter, which is **not** the real-RAM
instruction count (see `docs/hardening/rational-interpreter.md`).

`#eval` is used only to print; nothing here is proved by evaluation.
-/

namespace Chazelle.Hardening.Rational.Demo

open Chazelle Chazelle.Hardening.Rational

/-- The status of a fuel-bounded run, from `Exec.runQOutcome`. -/
meta def statusStr (prog : Program) (P : QPolygon) (fuel : ℕ) : String :=
  match Exec.runQOutcome prog P.vertices fuel with
  | .halted _ k w => s!"halted STEPS {k} CHARGED {k + 1} WORD {w}"
  | .fault c k _ => s!"fault PC {c.pc} STEPS {k}"
  | .outOfFuel c k _ => s!"outOfFuel PC {c.pc} STEPS {k}"

/-- Run `prog` on `P` and print the result block.  `stepBound n` and `wordBound n` are the
proved bounds (if any) against which `checkRunsWithin` is evaluated. -/
meta def demo (progName : String) (prog : Program) (stepBound wordBound : ℕ → ℕ) (name : String)
    (P : QPolygon) (fuel : ℕ := 10000000) : IO Unit := do
  let n := P.n
  IO.println s!"CASE {progName} {name} n={n}"
  let t0 ← IO.monoNanosNow
  let r := qexecW prog P fuel
  -- force the evaluation before reading the clock
  let st := match r with
    | some (k, _, _) => k
    | none => 0
  let t1 ← IO.monoNanosNow
  IO.println s!"  STATUS {statusStr prog P fuel}"
  match r with
  | some (k, out, w) =>
    let shown := if out.length ≤ 24 then out else out.take 12
    let more := if out.length ≤ 24 then "" else s!" ... ({out.length} triangles)"
    IO.println ("  TRIS" ++ String.join (shown.map fun t => s!" ({t.1},{t.2.1},{t.2.2})") ++ more)
    IO.println s!"  qexecW: k={st} (charged {k + 1}), max word {w}; wall-clock {(t1 - t0) / 1000} µs"
    IO.println (s!"  checkRunsWithin (W = {wordBound n}, S = {stepBound n}): " ++
      s!"{checkRunsWithin prog P (wordBound n) (stepBound n) out}")
    IO.println s!"  checkTriangleList (valid, n-2 triangles, all vertices used): {checkTriangleList P out}"
  | none => IO.println s!"  qexecW: none (no halt within fuel {fuel})"

/-! ## Hand-written programs -/

/-- Fan triangulation `(0, i, i+1)`, `i = 1 … n-2`: correct for convex polygons only.
Executes `5 n - 4` instructions before `halt` (for `n ≥ 2`). -/
meta def fanProgram : Program :=
  [ .inputSize 0,      -- 0: n0 := n
    .constN 1 1,       -- 1: n1 := 1        (i)
    .constN 2 1,       -- 2: n2 := 1        (the constant one)
    .constN 3 0,       -- 3: n3 := 0
    .addN 4 1 2,       -- 4: n4 := i + 1
    .brLtN 4 0 7,      -- 5: if i + 1 < n goto 7
    .halt,             -- 6
    .emit 3 1 4,       -- 7: emit (0, i, i+1)
    .copyN 1 4,        -- 8: i := i + 1
    .jump 4 ]          -- 9

/-- Reads the first three vertices, computes `det` exactly over `ℚ`, and emits `(0,1,2)` if it
is positive, `(0,2,1)` otherwise. -/
meta def orientProgram : Program :=
  [ .constN 0 0, .constN 1 1, .constN 2 2,                     -- 0-2
    .readX 0 0, .readY 1 0, .readX 2 1, .readY 3 1,            -- 3-6: a = (r0,r1), b = (r2,r3)
    .readX 4 2, .readY 5 2,                                    -- 7-8: c = (r4,r5)
    .subR 6 2 0, .subR 7 5 1, .mulR 8 6 7,                     -- 9-11: (bx-ax)(cy-ay)
    .subR 6 4 0, .subR 7 3 1, .mulR 9 6 7,                     -- 12-14: (cx-ax)(by-ay)
    .subR 10 8 9, .constR 11 0,                                -- 15-16: d = det, r11 = 0
    .brLtR 11 10 20,                                           -- 17: 0 < d → 20
    .emit 0 2 1, .halt,                                        -- 18-19
    .emit 0 1 2, .halt ]                                       -- 20-21

/-- Divides by a zero register: the run faults (as in `Chazelle.step`). -/
meta def divZeroProgram : Program := [.constR 0 7, .divR 1 0 2, .halt]

/-- Divides `7 / 3` exactly and halts. -/
meta def divProgram : Program := [.constR 0 7, .constR 2 3, .divR 1 0 2, .halt]

/-- Jumps outside the program: the run faults. -/
meta def badJumpProgram : Program := [.jump 7, .halt]

/-- Loops forever: every fuel runs out. -/
meta def loopProgram : Program := [.jump 0]

/-- Reads the `x`-coordinate of an out-of-range vertex (index `n`): the specification's
`Polygon.vtx` gives the origin, so the read yields `0` (no fault in `Chazelle/Spec.lean`). -/
meta def outOfRangeReadProgram : Program :=
  [ .inputSize 0, .readX 0 0, .constR 1 0, .brLtR 0 1 5, .brLtR 1 0 5, .halt ]

/-! ## Polygons -/

meta def tri : QPolygon := ⟨[(0, 0), (1, 0), (0, 1)]⟩
meta def triCW : QPolygon := ⟨[(0, 0), (0, 1), (1, 0)]⟩
meta def square : QPolygon := ⟨[(0, 0), (1, 0), (1, 1), (0, 1)]⟩
meta def hexagon : QPolygon := ⟨[(2, 0), (4, 1), (4, 3), (2, 4), (0, 3), (0, 1)]⟩
meta def lShape : QPolygon := ⟨[(0, 0), (2, 0), (2, 1), (1, 1), (1, 2), (0, 2)]⟩
meta def star : QPolygon :=
  ⟨[(0, 3), (1, 1), (3, 1), (3/2, -1/2), (2, -3), (0, -3/2), (-2, -3), (-3/2, -1/2), (-3, 1),
    (-1, 1)]⟩
/-- A regular-ish convex polygon with `m` vertices on the parabola `y = x²` (rational). -/
meta def parabola (m : ℕ) : QPolygon :=
  ⟨(List.range m).map fun (i : ℕ) => ((i : ℚ), ((i * i : ℕ) : ℚ))⟩
/-- A zig-zag with `m` teeth on top of a slab (`m + 2` vertices). -/
meta def zigzag (m : ℕ) : QPolygon :=
  ⟨(List.range m).map (fun (i : ℕ) => ((i : ℚ), if i % 2 = 0 then (0 : ℚ) else 1)) ++
    [((m : ℚ), -5), (0, -5)]⟩
meta def mHexagon : QPolygon := ⟨[(0, 0), (2, 1), (3, 2), (3, 3), (2, 4), (0, 5)]⟩
meta def mZigzag (m : ℕ) : QPolygon :=
  ⟨[(0, 0)] ++
    (List.range m).map (fun (i : ℕ) => (if i % 2 = 0 then (1 : ℚ) else 3, ((i + 1 : ℕ) : ℚ)))
    ++ [(0, ((m + 1 : ℕ) : ℚ))]⟩

/-- No proved bound: check against `5 n - 3` steps and words `≤ n + 1`. -/
meta def fanBound (n : ℕ) : ℕ := 5 * n - 3
meta def wordN1 (n : ℕ) : ℕ := n + 1
meta def earBound (n : ℕ) : ℕ := 70 * (n + 1) ^ 3
meta def mtnBound (n : ℕ) : ℕ := 58 * (n + 1)

/-! ## Runs -/

#eval do
  let d := demo "fan" fanProgram fanBound wordN1
  d "triangle" tri
  d "square" square
  d "hexagon" hexagon
  d "parabola-12" (parabola 12)
  -- the L-shape is star-shaped from vertex 0, so the fan is still a triangulation
  d "L-shape" lShape
  -- the star is not star-shaped from vertex 0: the fan output is NOT a triangulation, yet it
  -- passes the (partial) combinatorial check `checkTriangleList`
  d "star(not-a-triangulation)" star

#eval do
  let d := demo "orient" orientProgram (fun _ => 100) (fun _ => 2)
  d "triangle-ccw" tri
  d "triangle-cw" triCW

#eval do
  demo "divZero" divZeroProgram (fun _ => 10) (fun _ => 0) "triangle" tri
  demo "div" divProgram (fun _ => 10) (fun _ => 0) "triangle" tri
  demo "badJump" badJumpProgram (fun _ => 10) (fun _ => 0) "triangle" tri
  demo "loop" loopProgram (fun _ => 10) (fun _ => 0) "triangle" tri (fuel := 1000)
  demo "outOfRangeRead" outOfRangeReadProgram (fun _ => 10) wordN1 "triangle" tri

/-! ## The verified programs -/

#eval do
  let d := demo "earClip" EarClip.earClipProgram earBound wordN1
  d "square" square
  d "hexagon" hexagon
  d "L-shape" lShape
  d "star" star
  d "zigzag-20" (zigzag 20)

#eval do
  let d := demo "mountain" Mountain.mountainProgram mtnBound wordN1
  d "half-hexagon" mHexagon
  d "zigzag-40" (mZigzag 40)
  d "zigzag-400" (mZigzag 400)

/-! ## Guarded semantics (`stepG`): out-of-range input reads fault

`qexecGOutcome` counts transitions `t`, the final `halt` included (`SucceedsExactlyWith`); a
fault is reported with its `FaultReason` (`qexecGOutcome_fault`). -/

/-- Print the guarded run of `prog` on `P`, and the `SafeRun` check with the given bounds. -/
meta def demoG (progName : String) (prog : Program) (W S : ℕ) (name : String) (P : QPolygon)
    (fuel : ℕ := 10000000) : IO Unit := do
  IO.println s!"GUARDED {progName} {name} n={P.n}"
  match qexecGOutcome prog P fuel with
  | .halted c t w =>
    IO.println s!"  halted after {t} transitions (halt included), max word {w}, {c.output.length} triangles"
    IO.println s!"  checkSafeRun (W = {W}, S = {S}): {checkSafeRun prog P W S c.output}"
  | .fault r c t =>
    IO.println s!"  fault {repr r} at pc {c.pc} after {t} transitions"
  | .outOfFuel c t => IO.println s!"  outOfFuel at pc {c.pc} after {t} transitions"

#eval do
  -- the specification reads the origin (halts above); the guarded semantics faults
  demoG "outOfRangeRead" outOfRangeReadProgram 10 10 "triangle" tri
  demoG "divZero" divZeroProgram 10 10 "triangle" tri
  demoG "badJump" badJumpProgram 10 10 "triangle" tri
  demoG "loop" loopProgram 10 10 "triangle" tri (fuel := 1000)
  demoG "fan" fanProgram 7 27 "hexagon" hexagon
  demoG "orient" orientProgram 2 20 "triangle-cw" triCW
  demoG "earClip" EarClip.earClipProgram 11 (earBound 10) "star" star
  demoG "mountain" Mountain.mountainProgram 403 (mtnBound 402) "zigzag-400" (mZigzag 400)

/-! ## The theorems behind the demo -/

#check @step_toConfig
#check @run_toConfig
#check @qexec_eq_some_iff
#check @runsWithin_iff_qexecW
#check @checkRunsWithin_iff
#check @checkTriangleList_iff
#print axioms step_toConfig
#print axioms qexec_eq_some_iff
#print axioms runsWithin_iff_qexecW
#print axioms checkRunsWithin_iff
#print axioms checkTriangleList_iff
#check @qstepG_toStepResult
#check @safeRun_iff_qexecG
#check @qexecGOutcome_fault
#print axioms qstepG_toStepResult
#print axioms safeRun_iff_qexecG
#print axioms qexecGOutcome_fault

end Chazelle.Hardening.Rational.Demo
