module

public import Chazelle.Exec.Certified
public meta import Chazelle.Exec.Certified

/-!
# Demo: running the verified RAM programs on concrete rational polygons

Not imported by the library or by `Checks.lean`; it only prints.  Run it with

    lake env lean Checks/Demo.lean

The runs use the executable exact-rational interpreter `Chazelle.Exec.runQOutcome`, which is
proved to simulate the real RAM of `Chazelle/Spec.lean` (`Chazelle.Exec.runQ_sound`,
`Chazelle.Exec.runQW_runsWithin`), and for simple inputs every halting run of
`earClipProgram` / of `mountainProgram` on a mountain provably outputs a triangulation
(`Chazelle.Exec.earClip_runQ_triangulates`, `Chazelle.Exec.mountain_runQ_triangulates`).

Output format (one block per run; parsed by `scripts/check_triangulation.py`):

    CASE <program> <name>
    POLY x0 y0 x1 y1 ...
    TRIS a0 b0 c0 a1 b1 c1 ...
    STATUS halted STEPS k CHARGED k+1 BOUND <proved step bound> WORD w WORDBOUND <proved word bound>

`#eval` is used only to print; nothing here is proved by evaluation.
-/

namespace Chazelle.Exec.Demo

open Chazelle Chazelle.Exec

/-- Print one instruction. -/
meta def instrStr : Instr → String
  | .halt => "halt"
  | .inputSize r => s!"inputSize n{r}"
  | .constN r k => s!"constN n{r} {k}"
  | .copyN r a => s!"copyN n{r} n{a}"
  | .addN r a b => s!"addN n{r} n{a} n{b}"
  | .subN r a b => s!"subN n{r} n{a} n{b}"
  | .loadN r a => s!"loadN n{r} [n{a}]"
  | .storeN a r => s!"storeN [n{a}] n{r}"
  | .constR r z => s!"constR r{r} {z}"
  | .copyR r a => s!"copyR r{r} r{a}"
  | .addR r a b => s!"addR r{r} r{a} r{b}"
  | .subR r a b => s!"subR r{r} r{a} r{b}"
  | .mulR r a b => s!"mulR r{r} r{a} r{b}"
  | .divR r a b => s!"divR r{r} r{a} r{b}"
  | .loadR r a => s!"loadR r{r} [n{a}]"
  | .storeR a r => s!"storeR [n{a}] r{r}"
  | .readX r a => s!"readX r{r} n{a}"
  | .readY r a => s!"readY r{r} n{a}"
  | .jump l => s!"jump {l}"
  | .brLtN a b l => s!"brLtN n{a} n{b} {l}"
  | .brLtR a b l => s!"brLtR r{a} r{b} {l}"
  | .emit a b c => s!"emit n{a} n{b} n{c}"

/-- Print a program, one numbered instruction per line. -/
meta def printProgram (name : String) (prog : Program) : IO Unit := do
  IO.println s!"PROGRAM {name} ({prog.length} instructions)"
  let mut i := 0
  for ins in prog do
    IO.println s!"{i}: {instrStr ins}"
    i := i + 1
  IO.println s!"END {name}"

/-- Run `prog` on `Pq` with the given fuel and print the result block. -/
meta def demo (progName : String) (prog : Program) (stepBound : ℕ → ℕ) (name : String)
    (Pq : QPolygon) (fuel : ℕ := 1000000) : IO Unit := do
  let n := Pq.length
  IO.println s!"CASE {progName} {name}"
  IO.println ("POLY" ++ String.join (Pq.map fun p => s!" {p.1} {p.2}"))
  match runQOutcome prog Pq fuel with
  | .halted c k w =>
    IO.println ("TRIS" ++ String.join (c.output.map fun t => s!" {t.1} {t.2.1} {t.2.2}"))
    IO.println (s!"STATUS halted STEPS {k} CHARGED {k + 1} BOUND {stepBound n} " ++
      s!"WORD {w} WORDBOUND {n + 1}")
  | .fault c k _ => IO.println s!"STATUS fault PC {c.pc} STEPS {k}"
  | .outOfFuel c k _ => IO.println s!"STATUS outOfFuel PC {c.pc} STEPS {k}"

/-- The proved step bound of `earClipProgram`. -/
meta def earBound (n : ℕ) : ℕ := 70 * (n + 1) ^ 3

/-- The proved step bound of `mountainProgram`. -/
meta def mtnBound (n : ℕ) : ℕ := 58 * (n + 1)

/-! ### General simple polygons (for `earClipProgram`) -/

meta def square : QPolygon := [(0, 0), (1, 0), (1, 1), (0, 1)]
meta def hexagon : QPolygon := [(2, 0), (4, 1), (4, 3), (2, 4), (0, 3), (0, 1)]
meta def lShape : QPolygon := [(0, 0), (2, 0), (2, 1), (1, 1), (1, 2), (0, 2)]
/-- The L-shape traversed clockwise. -/
meta def lShapeCW : QPolygon := lShape.reverse
/-- A comb: horizontal edges, a collinear vertex on the bottom edge and on the right edge. -/
meta def comb : QPolygon :=
  [(0, 0), (3, 0), (6, 0), (6, 3/2), (6, 3), (5, 3), (5, 1), (4, 1), (4, 3), (3, 3), (3, 1),
   (2, 1), (2, 3), (1, 3), (1, 1), (0, 1)]
/-- Many vertices at equal heights: eight collinear vertices at `y = 0`, a battlement on top
alternating between heights `1` and `2`. -/
meta def battlement : QPolygon :=
  [(0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (5, 0), (6, 0), (7, 0), (7, 2), (6, 1), (5, 2),
   (4, 1), (3, 2), (2, 1), (1, 2), (0, 1)]
/-- A non-convex star with rational coordinates. -/
meta def star : QPolygon :=
  [(0, 3), (1, 1), (3, 1), (3/2, -1/2), (2, -3), (0, -3/2), (-2, -3), (-3/2, -1/2), (-3, 1),
   (-1, 1)]
/-- A zig-zag with `m` teeth on top of a slab (`m + 2` vertices). -/
meta def zigzag (m : ℕ) : QPolygon :=
  (List.range m).map (fun (i : ℕ) => ((i : ℚ), if i % 2 = 0 then (0 : ℚ) else 1)) ++
    [((m : ℚ), -5), (0, -5)]
/-- A slab whose top edge carries `m` collinear vertices (`m + 2` vertices, `m - 2` straight
angles). -/
meta def collinearTop (m : ℕ) : QPolygon :=
  (List.range m).map (fun (i : ℕ) => ((i : ℚ), (0 : ℚ))) ++ [((m : ℚ), -5), (0, -5)]

/-! ### Monotone mountains (for `mountainProgram`)

`IsMountain`: vertices `v₀ … v_{n-1}` strictly increasing in `(y, x)`-lexicographic order and the
polygon simple; the base edge is `v_{n-1} v₀`. -/

meta def mTriangle : QPolygon := [(0, 0), (2, 1), (0, 2)]
meta def mTrapezoid : QPolygon := [(0, 0), (3, 1), (3, 2), (0, 3)]
/-- Half of a convex hexagon over a vertical base. -/
meta def mHexagon : QPolygon := [(0, 0), (2, 1), (3, 2), (3, 3), (2, 4), (0, 5)]
/-- A staircase L-shape with horizontal edges over a diagonal base. -/
meta def mStair : QPolygon := [(0, 0), (2, 0), (2, 1), (3, 1), (3, 3)]
/-- A zig-zag mountain with collinear vertices and horizontal edges. -/
meta def mComb : QPolygon :=
  [(0, 0), (2, 0), (4, 0), (1, 1), (3, 1), (5, 1), (1, 2), (4, 2), (2, 3), (3, 3), (0, 5)]
/-- Many vertices at equal heights. -/
meta def mEqual : QPolygon :=
  [(0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (5, 1), (1, 2), (2, 2), (3, 2), (4, 2), (5, 2),
   (0, 3)]
/-- A long zig-zag mountain (`m + 2` vertices). -/
meta def mZigzag (m : ℕ) : QPolygon :=
  [(0, 0)] ++
    (List.range m).map (fun (i : ℕ) => (if i % 2 = 0 then (1 : ℚ) else 3, ((i + 1 : ℕ) : ℚ)))
    ++ [(0, ((m + 1 : ℕ) : ℚ))]

/-! ### The programs -/

#eval IO.println s!"earClipProgram: {EarClip.earClipProgram.length} instructions"
#eval IO.println s!"mountainProgram: {Mountain.mountainProgram.length} instructions"

/-! ### Runs of `earClipProgram` (proved bound `70 (n+1)^3` steps, words `≤ n+1`) -/

#eval do
  let d := demo "earClip" EarClip.earClipProgram earBound
  d "square" square
  d "hexagon" hexagon
  d "L-shape" lShape
  d "L-shape-clockwise" lShapeCW
  d "comb" comb
  d "battlement" battlement
  d "star" star
  d "collinear-top-20" (collinearTop 20)
  d "zigzag-20" (zigzag 20)
  d "zigzag-40" (zigzag 40)
  d "zigzag-60" (zigzag 60)

/-! ### Runs of `mountainProgram` (proved bound `58 (n+1)` steps, words `≤ n+1`) -/

#eval do
  let d := demo "mountain" Mountain.mountainProgram mtnBound
  d "triangle" mTriangle
  d "trapezoid" mTrapezoid
  d "half-hexagon" mHexagon
  d "staircase-L" mStair
  d "comb" mComb
  d "equal-heights" mEqual
  d "zigzag-40" (mZigzag 40)
  d "zigzag-200" (mZigzag 200)

/-! ### The instruction listings -/

#eval printProgram "earClipProgram" EarClip.earClipProgram
#eval printProgram "mountainProgram" Mountain.mountainProgram

/-! ### The theorems behind the demo -/

#check @runQ_sound
#check @runQW_runsWithin
#check @earClip_runQ_triangulates
#check @mountain_runQ_triangulates
#print axioms runQ_sound
#print axioms runQW_runsWithin
#print axioms runQ_complete
#print axioms earClip_runQ
#print axioms earClip_runQ_triangulates
#print axioms mountain_runQ
#print axioms mountain_runQ_triangulates

end Chazelle.Exec.Demo
