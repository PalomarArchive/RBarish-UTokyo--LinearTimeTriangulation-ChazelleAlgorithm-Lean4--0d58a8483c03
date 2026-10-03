module

public import Chazelle.Hardening.Rational.Interp

/-!
# A verified partial output check on rational inputs

A complete computable checker for `Polygon.Triangulates` on rational inputs (exact coverage of
the filled region, disjoint interiors, conformity) is not provided here.  This file gives the
*combinatorial and arithmetic* part, which is decidable by exact rational arithmetic and proved
equivalent to the corresponding clauses of the specification:

* `qdet` (rational `det`) with `det_toPolygon_vtx`: the real `det` of embedded vertices is the
  cast of `qdet`;
* `qValidTriangle` (computable) with `qValidTriangle_iff`:
  `qValidTriangle P t = true ↔ P.toPolygon.validTriangle t`;
* `checkTriangleList` with `checkTriangleList_iff`: every triangle is valid, there are exactly
  `n - 2` of them (`T.length + 2 = n`), and every vertex index `< n` is a corner of some
  triangle.

The first two are clauses of `Polygon.Triangulates`; the third is the "every input vertex is
used" condition `Polygon.UsesAllVertices` (which follows from `Triangulates`).
-/

namespace Chazelle

namespace Hardening

namespace Rational

@[expose] public section

/-- Twice the signed area over `ℚ` (the rational `Chazelle.det`). -/
def qdet (a b c : ℚ × ℚ) : ℚ := (b.1 - a.1) * (c.2 - a.2) - (c.1 - a.1) * (b.2 - a.2)

/-- The real `det` of embedded vertices is the cast of the rational one. -/
theorem det_toPolygon_vtx (P : QPolygon) (i j k : ℕ) :
    det (P.toPolygon.vtx i) (P.toPolygon.vtx j) (P.toPolygon.vtx k) =
      ((qdet (P.vtx i) (P.vtx j) (P.vtx k) : ℚ) : ℝ) := by
  simp only [QPolygon.toPolygon_vtx, det, qdet]
  push_cast
  ring

/-- Computable `validTriangle` on a rational polygon. -/
def qValidTriangle (P : QPolygon) (t : Polygon.Triangle) : Bool :=
  decide (t.1 < P.n) && decide (t.2.1 < P.n) && decide (t.2.2 < P.n) &&
    decide (qdet (P.vtx t.1) (P.vtx t.2.1) (P.vtx t.2.2) ≠ 0)

theorem qValidTriangle_iff (P : QPolygon) (t : Polygon.Triangle) :
    qValidTriangle P t = true ↔ P.toPolygon.validTriangle t := by
  simp only [qValidTriangle, Polygon.validTriangle, Bool.and_eq_true, decide_eq_true_eq,
    QPolygon.toPolygon_n, det_toPolygon_vtx, ne_eq, Rat.cast_eq_zero, and_assoc]

/-- Whether vertex index `i` is a corner of triangle `t`. -/
def isCorner (i : ℕ) (t : Polygon.Triangle) : Bool :=
  decide (t.1 = i) || decide (t.2.1 = i) || decide (t.2.2 = i)

/-- The computable combinatorial/arithmetic check of a triangle list. -/
def checkTriangleList (P : QPolygon) (T : List Polygon.Triangle) : Bool :=
  T.all (qValidTriangle P) && decide (T.length + 2 = P.n) &&
    (List.range P.n).all fun i => T.any (isCorner i)

/-- `checkTriangleList` decides: all triangles valid, exactly `n - 2` of them, and every
vertex index used. -/
theorem checkTriangleList_iff (P : QPolygon) (T : List Polygon.Triangle) :
    checkTriangleList P T = true ↔
      (∀ t ∈ T, P.toPolygon.validTriangle t) ∧ T.length + 2 = P.toPolygon.n ∧
        ∀ i, i < P.toPolygon.n → ∃ t ∈ T, t.1 = i ∨ t.2.1 = i ∨ t.2.2 = i := by
  simp only [checkTriangleList, isCorner, Bool.and_eq_true, List.all_eq_true, List.any_eq_true,
    Bool.or_eq_true, decide_eq_true_eq, List.mem_range, QPolygon.toPolygon_n, qValidTriangle_iff,
    or_assoc, and_assoc]

end

end Rational

end Hardening

end Chazelle
