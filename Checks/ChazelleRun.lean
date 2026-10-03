module

public import Chazelle.Hardening.Rational.ChazelleRun
public import Chazelle.Hardening.Rational.Check
public meta import Chazelle.Hardening.Rational.ChazelleRun
public meta import Chazelle.Hardening.Rational.Check

/-!
# Running the named Chazelle program on concrete rational polygons

Not imported by the library, by `Checks.lean` or by `Validation.lean`; it only prints.  Run with

    lake env lean Checks/ChazelleRun.lean

The flat `chazelleProgram` (`≥ 10^8` instructions, every hook inlined) is never materialised.
The structured program `chazelleStmt = (Setup.prog ; chzUp ; chzDown ; Output.prog) ;
Final.finalStmt` is interpreted directly, stage by stage, counting machine instructions exactly
as the compiled code executes them: by `qexecStmtG chazelleT` (read guards of
`guard chazelleT` inserted on the fly) for the named program
`chazelleProgram = compile (guard chazelleT chazelleStmt) 0 ++ [halt]`, and by `qexecStmt` for
`chazelleProgramUnguarded`.  By `chazelle_runsWithin_of_stagesG`, five completed guarded stage
runs give `RunsWithin chazelleProgram P W (k₁ + ⋯ + k₅ + 1) out` with `W` the largest written
word; by `chazelle_stagesG_triangulates` (with `chazelleProgram_safe`), `out` triangulates `P`
and is the output of its safe run whenever `P` is simple.  (That the runs
complete is observed here by evaluation, not proved.)

For each polygon: per stage the executed instructions `k`, the largest natural word written
`w` and the wall-clock time (which is **not** the instruction count); then the total charged
cost `k + 1`, the output, and the verified partial check `checkTriangleList`
(`checkTriangleList_iff`: valid triangles, `n - 2` of them, every vertex used).
-/

namespace Chazelle.Hardening.Rational.ChazelleRunDemo

open Chazelle Chazelle.Machine Chazelle.Hardening.Program Chazelle.Hardening.Rational

/-- The five stages of `chazelleStmt`, in order. -/
meta def stages : List (String × Stmt) :=
  [("setup", Core.Setup.prog), ("up", chzUp), ("down", chzDown), ("output", Core.Output.prog),
   ("final", Final.finalStmt)]

/-- Run the five stages on `P`, each with an instruction limit `limit`, and print. -/
meta def runChazelle (guarded : Bool) (name : String) (P : QPolygon) (limit : ℕ := 1000000000) :
    IO Unit := do
  let prog := if guarded then "chazelleProgram(guarded)" else "chazelleProgramUnguarded"
  IO.println s!"RUN {prog} {name} n={P.n} POLY {P.vertices}"
  let mut c := qinit
  let mut ktot := 0
  let mut wmax := 0
  let mut ttot := 0
  for (nm, s) in stages do
    let t0 ← IO.monoMsNow
    let o := if guarded then qexecStmtG chazelleT s P c limit else qexecStmt s P c limit
    let k := match o with
      | .ok _ k _ => k
      | .fault _ k _ => k
      | .budget _ k => k
    let t1 ← IO.monoMsNow
    ttot := ttot + (t1 - t0)
    match o with
    | .ok c' _ w =>
      IO.println s!"  stage {nm}: k={k} maxword={w} wall={t1 - t0}ms"
      c := c'
      ktot := ktot + k
      wmax := max wmax w
    | .fault c' _ _ =>
      IO.println s!"  stage {nm}: FAULT at an instruction after k={k} (pc {c'.pc}) wall={t1 - t0}ms"
      return
    | .budget _ _ =>
      IO.println s!"  stage {nm}: instruction limit {limit} reached after k={k} wall={t1 - t0}ms"
      return
  IO.println s!"  TOTAL instructions k={ktot}, charged k+1={ktot + 1}, maxword={wmax}, wall={ttot}ms"
  IO.println ("  TRIS" ++ String.join (c.output.map fun t => s!" ({t.1},{t.2.1},{t.2.2})"))
  IO.println s!"  checkTriangleList: {checkTriangleList P c.output}"
  -- the same run in the block format of `scripts/check_triangulation.py` (independent exact
  -- check of simplicity, coverage, disjointness, conformity); the proved bounds
  -- `chazelleC (n+1)`, `chazelleK (n+1)` are symbolic and never evaluated, so BOUND/WORDBOUND
  -- below just repeat the observed values
  IO.println s!"CASE {if guarded then "chazelleG" else "chazelleU"} {name}"
  IO.println ("POLY" ++ String.join (P.vertices.map fun p => s!" {p.1} {p.2}"))
  IO.println ("TRIS" ++ String.join (c.output.map fun t => s!" {t.1} {t.2.1} {t.2.2}"))
  IO.println s!"STATUS halted STEPS {ktot} CHARGED {ktot + 1} BOUND {ktot + 1} WORD {wmax} WORDBOUND {wmax}"

/-- The triangle of `Chazelle/Hardening/Examples/Positive.lean` (`exTriangle`). -/
meta def triangle : QPolygon := ⟨[(0, 0), (1, 0), (0, 1)]⟩
/-- The unit square. -/
meta def square : QPolygon := ⟨[(0, 0), (1, 0), (1, 1), (0, 1)]⟩
/-- `exArrowhead`: a concave quadrilateral with a reflex vertex `0`. -/
meta def arrowhead : QPolygon := ⟨[(2, 1), (4, 0), (2, 4), (0, 0)]⟩
/-- `exLShape`: all edges horizontal or vertical. -/
meta def lShape : QPolygon := ⟨[(1, 1), (1, 2), (0, 2), (0, 0), (2, 0), (2, 1)]⟩
/-- `exCollinear`: four consecutive collinear vertices (two straight angles). -/
meta def collinear : QPolygon := ⟨[(0, 2), (0, 0), (1, 0), (2, 0), (3, 0), (3, 2)]⟩
/-- A non-convex star with rational coordinates (10 vertices). -/
meta def star : QPolygon :=
  ⟨[(0, 3), (1, 1), (3, 1), (3/2, -1/2), (2, -3), (0, -3/2), (-2, -3), (-3/2, -1/2), (-3, 1),
    (-1, 1)]⟩
/-- A zig-zag with `m` teeth on top of a slab (`m + 2` vertices). -/
meta def zigzag (m : ℕ) : QPolygon :=
  ⟨(List.range m).map (fun (i : ℕ) => ((i : ℚ), if i % 2 = 0 then (0 : ℚ) else 1)) ++
    [((m : ℚ), -5), (0, -5)]⟩

/-! ### The named (read-guarded) program `chazelleProgram` -/

#eval runChazelle true "triangle" triangle
#eval runChazelle true "square" square
#eval runChazelle true "arrowhead" arrowhead
#eval runChazelle true "L-shape" lShape
#eval runChazelle true "collinear" collinear
#eval runChazelle true "star" star
#eval runChazelle true "zigzag-20" (zigzag 20)

/-! ### The unguarded program `chazelleProgramUnguarded` -/

#eval runChazelle false "triangle" triangle
#eval runChazelle false "square" square
#eval runChazelle false "arrowhead" arrowhead
#eval runChazelle false "L-shape" lShape
#eval runChazelle false "collinear" collinear
#eval runChazelle false "star" star
#eval runChazelle false "zigzag-20" (zigzag 20)

#check @chazelle_runsWithin_of_stagesG
#check @chazelleUnguarded_runsWithin_of_stages

end Chazelle.Hardening.Rational.ChazelleRunDemo
