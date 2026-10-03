module

public import Chazelle.Hardening.Examples.Cert
public import Chazelle.Hardening.Invariance.Shift
public import Chazelle.Hardening.Invariance.Affine

/-!
# Proved positive examples

Concrete polygons with integer coordinates for which the specification's predicates are proved
by elementary real arithmetic (`norm_num`, `linarith`, `nlinarith`; no `native_decide`):

| polygon | feature | `Simple` | explicit `Triangulates` |
|---|---|---|---|
| `exTriangle` | the smallest polygon | ✓ | `[(0,1,2)]` |
| `exArrowhead` | concave (reflex vertex `0`) | ✓ | `[(0,1,2), (2,3,0)]` |
| `exLShape` | concave, all edges horizontal/vertical, repeated coordinate values | ✓ | 4 triangles |
| `exCollinear` | four consecutive collinear vertices (two straight angles) | ✓ | 4 triangles |
| `exLShapeRev` | `exLShape` in the opposite (clockwise) orientation | ✓ | 4 triangles |
| `exLShapeShift` | `exLShape` listed from vertex `2` | ✓ | 4 triangles |
| `exAffineImage` | image of `exLShape` under `(x, y) ↦ (2x + y + 1, 3y - 1)` | ✓ | 4 triangles |

Simplicity is checked edge pair by edge pair with separating linear functionals
(`simple_of_cert`); triangulations are built by cutting along certified diagonals
(`weakTriangulates_split`: the diagonal's open part misses the boundary, checked edge by edge,
and its midpoint has odd crossing parity, a finite computation).  The reversed, shifted and
affine examples are *also* derived from the invariance theorems
(`Chazelle.Hardening.Invariance`), which they thereby exercise.
-/

@[expose] public section

namespace Chazelle.Hardening.Examples

open Chazelle Chazelle.Existence Chazelle.Hardening.Invariance

/-- The point `1/2` of the open unit interval. -/
theorem half_mem_Ioo : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩

/-! ### A triangle -/

/-- The triangle `(0,0), (1,0), (0,1)`. -/
def exTriangle : Polygon := ⟨[(0, 0), (1, 0), (0, 1)]⟩

theorem exTriangle_simple : exTriangle.Simple := by
  unfold exTriangle; hgeo_simple

theorem exTriangle_triangulates : exTriangle.Triangulates [(0, 1, 2)] :=
  triangulates_triangle _ exTriangle_simple rfl

/-! ### A concave quadrilateral (arrowhead) -/

/-- The arrowhead `(2,1), (4,0), (2,4), (0,0)`: counterclockwise, with a reflex vertex `0`. -/
def exArrowhead : Polygon := ⟨[(2, 1), (4, 0), (2, 4), (0, 0)]⟩

/-- The arrowhead is not convex: the turn at vertex `0` is clockwise, the turn at vertex `1`
counterclockwise. -/
theorem exArrowhead_reflex :
    det (exArrowhead.vtx 3) (exArrowhead.vtx 0) (exArrowhead.vtx 1) < 0 ∧
      0 < det (exArrowhead.vtx 0) (exArrowhead.vtx 1) (exArrowhead.vtx 2) := by
  norm_num [exArrowhead, Polygon.vtx, det]

theorem exArrowhead_simple : exArrowhead.Simple := by
  unfold exArrowhead; hgeo_simple

theorem exArrowhead_triangulates : exArrowhead.Triangulates [(0, 1, 2), (2, 3, 0)] := by
  have h := weakTriangulates_split exArrowhead_simple (s := 0) (L := 2)
    (by unfold exArrowhead; hgeo_diag) half_mem_Ioo (by unfold exArrowhead; hgeo_parity)
    (Q₁ := ⟨[(2, 1), (4, 0), (2, 4)]⟩) (Q₂ := ⟨[(2, 4), (0, 0), (2, 1)]⟩) rfl rfl
    (weakTriangulates_three rfl) (weakTriangulates_three rfl)
  exact triangulates_of_weak h

/-! ### An L-shaped hexagon: concave, axis-parallel edges, repeated coordinates -/

/-- The L-shaped hexagon `(1,1), (1,2), (0,2), (0,0), (2,0), (2,1)`, listed from its reflex
vertex. -/
def exLShape : Polygon := ⟨[(1, 1), (1, 2), (0, 2), (0, 0), (2, 0), (2, 1)]⟩

/-- Every edge of the L-shape is horizontal or vertical (so many vertices share a coordinate). -/
theorem exLShape_axis_parallel : ∀ i < exLShape.n,
    (exLShape.vtx i).1 = (exLShape.vtx ((i + 1) % exLShape.n)).1 ∨
      (exLShape.vtx i).2 = (exLShape.vtx ((i + 1) % exLShape.n)).2 := by
  intro i hi
  norm_num [exLShape, Polygon.n] at hi
  interval_cases i <;> norm_num [exLShape, Polygon.vtx, Polygon.n]

/-- The L-shape is counterclockwise: the turn at its lexicographically smallest vertex `(0,0)`
is positive. -/
theorem exLShape_ccw : 0 < det (exLShape.vtx 2) (exLShape.vtx 3) (exLShape.vtx 4) := by
  norm_num [exLShape, Polygon.vtx, det]

theorem exLShape_simple : exLShape.Simple := by
  unfold exLShape; hgeo_simple

/-- The fan triangulation of the L-shape from its reflex vertex `0`. -/
def exLShapeT : List Polygon.Triangle := [(0, 1, 2), (2, 3, 0), (3, 4, 0), (4, 5, 0)]

theorem exLShape_triangulates : exLShape.Triangulates exLShapeT := by
  have h := weakTriangulates_split exLShape_simple (s := 0) (L := 4)
    (by unfold exLShape; hgeo_diag) half_mem_Ioo (by unfold exLShape; hgeo_parity)
    (Q₁ := ⟨[(1, 1), (1, 2), (0, 2), (0, 0), (2, 0)]⟩) (Q₂ := ⟨[(2, 0), (2, 1), (1, 1)]⟩) rfl rfl
    (fun h5 => weakTriangulates_split h5 (s := 0) (L := 3) (by hgeo_diag) half_mem_Ioo
      (by hgeo_parity)
      (Q₁ := ⟨[(1, 1), (1, 2), (0, 2), (0, 0)]⟩) (Q₂ := ⟨[(0, 0), (2, 0), (1, 1)]⟩) rfl rfl
      (fun h4 => weakTriangulates_split h4 (s := 0) (L := 2) (by hgeo_diag) half_mem_Ioo
        (by hgeo_parity)
        (Q₁ := ⟨[(1, 1), (1, 2), (0, 2)]⟩) (Q₂ := ⟨[(0, 2), (0, 0), (1, 1)]⟩) rfl rfl
        (weakTriangulates_three rfl) (weakTriangulates_three rfl))
      (weakTriangulates_three rfl))
    (weakTriangulates_three rfl)
  exact triangulates_of_weak h

/-! ### A long collinear chain -/

/-- The rectangle `(0,2), (0,0), (1,0), (2,0), (3,0), (3,2)`: its bottom side carries the four
consecutive collinear vertices `1, 2, 3, 4` (straight angles at `2` and `3`). -/
def exCollinear : Polygon := ⟨[(0, 2), (0, 0), (1, 0), (2, 0), (3, 0), (3, 2)]⟩

/-- Vertices `1, 2, 3, 4` are collinear, and vertices `2`, `3` lie strictly between their
neighbours (straight angles). -/
theorem exCollinear_straight :
    det (exCollinear.vtx 1) (exCollinear.vtx 2) (exCollinear.vtx 3) = 0 ∧
      det (exCollinear.vtx 2) (exCollinear.vtx 3) (exCollinear.vtx 4) = 0 ∧
      exCollinear.vtx 2 ∈ segment (exCollinear.vtx 1) (exCollinear.vtx 3) ∧
      exCollinear.vtx 3 ∈ segment (exCollinear.vtx 2) (exCollinear.vtx 4) := by
  refine ⟨by norm_num [exCollinear, Polygon.vtx, det], by norm_num [exCollinear, Polygon.vtx, det],
    ⟨1 / 2, by norm_num, by norm_num, by norm_num [exCollinear, Polygon.vtx]⟩,
    ⟨1 / 2, by norm_num, by norm_num, by norm_num [exCollinear, Polygon.vtx]⟩⟩

theorem exCollinear_simple : exCollinear.Simple := by
  unfold exCollinear; hgeo_simple

/-- The fan triangulation from vertex `0`; every straight-angle vertex is a corner. -/
theorem exCollinear_triangulates :
    exCollinear.Triangulates [(0, 1, 2), (2, 3, 0), (3, 4, 0), (4, 5, 0)] := by
  have h := weakTriangulates_split exCollinear_simple (s := 0) (L := 4)
    (by unfold exCollinear; hgeo_diag) half_mem_Ioo (by unfold exCollinear; hgeo_parity)
    (Q₁ := ⟨[(0, 2), (0, 0), (1, 0), (2, 0), (3, 0)]⟩) (Q₂ := ⟨[(3, 0), (3, 2), (0, 2)]⟩) rfl rfl
    (fun h5 => weakTriangulates_split h5 (s := 0) (L := 3) (by hgeo_diag) half_mem_Ioo
      (by hgeo_parity)
      (Q₁ := ⟨[(0, 2), (0, 0), (1, 0), (2, 0)]⟩) (Q₂ := ⟨[(2, 0), (3, 0), (0, 2)]⟩) rfl rfl
      (fun h4 => weakTriangulates_split h4 (s := 0) (L := 2) (by hgeo_diag) half_mem_Ioo
        (by hgeo_parity)
        (Q₁ := ⟨[(0, 2), (0, 0), (1, 0)]⟩) (Q₂ := ⟨[(1, 0), (2, 0), (0, 2)]⟩) rfl rfl
        (weakTriangulates_three rfl) (weakTriangulates_three rfl))
      (weakTriangulates_three rfl))
    (weakTriangulates_three rfl)
  exact triangulates_of_weak h

/-! ### Reversed orientation -/

/-- The L-shape listed in the opposite (clockwise) order. -/
def exLShapeRev : Polygon := ⟨[(2, 1), (2, 0), (0, 0), (0, 2), (1, 2), (1, 1)]⟩

theorem exLShapeRev_eq : exLShapeRev = reversePoly exLShape := rfl

/-- The reversed L-shape is clockwise: the turn at `(0,0)` is negative. -/
theorem exLShapeRev_cw : det (exLShapeRev.vtx 1) (exLShapeRev.vtx 2) (exLShapeRev.vtx 3) < 0 := by
  norm_num [exLShapeRev, Polygon.vtx, det]

/-- Simplicity of the reversed L-shape, checked directly. -/
theorem exLShapeRev_simple : exLShapeRev.Simple := by
  unfold exLShapeRev; hgeo_simple

/-- Simplicity of the reversed L-shape, from the reversal invariance. -/
theorem exLShapeRev_simple' : exLShapeRev.Simple :=
  exLShapeRev_eq ▸ (simple_reversePoly_iff exLShape).2 exLShape_simple

/-- The reversed triangulation (index map `i ↦ 5 - i`), from the reversal invariance. -/
theorem exLShapeRev_triangulates :
    exLShapeRev.Triangulates [(5, 4, 3), (3, 2, 5), (2, 1, 5), (1, 0, 5)] := by
  have := triangulates_reversePoly exLShape exLShape_triangulates
  rw [← exLShapeRev_eq] at this
  exact this

/-! ### Cyclic shift -/

/-- The L-shape listed from vertex `2`. -/
def exLShapeShift : Polygon := ⟨[(0, 2), (0, 0), (2, 0), (2, 1), (1, 1), (1, 2)]⟩

theorem exLShapeShift_eq : exLShapeShift = shiftPoly exLShape 2 := rfl

theorem exLShapeShift_simple : exLShapeShift.Simple :=
  exLShapeShift_eq ▸ (simple_shiftPoly_iff exLShape 2).2 exLShape_simple

/-- The shifted triangulation (index map `i ↦ (i + 6 - 2) % 6`), from the shift invariance. -/
theorem exLShapeShift_triangulates :
    exLShapeShift.Triangulates [(4, 5, 0), (0, 1, 4), (1, 2, 4), (2, 3, 4)] := by
  have := triangulates_shiftPoly_of_lt exLShape (s := 2) (by norm_num [exLShape, Polygon.n])
    exLShape_triangulates
  rw [← exLShapeShift_eq] at this
  exact this

/-! ### An affine image -/

/-- The linear part `(x, y) ↦ (2x + y, 3y)` (determinant `6`). -/
noncomputable def exLin : Point ≃ₗ[ℝ] Point where
  toFun p := (2 * p.1 + p.2, 3 * p.2)
  invFun p := ((p.1 - p.2 / 3) / 2, p.2 / 3)
  map_add' p q := by ext <;> simp <;> ring
  map_smul' c p := by ext <;> simp <;> ring
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp <;> ring

/-- The invertible affine map `(x, y) ↦ (2x + y + 1, 3y - 1)`. -/
noncomputable def exAff : Point ≃ᵃ[ℝ] Point :=
  exLin.toAffineEquiv.trans (AffineEquiv.constVAdd ℝ Point (1, -1))

theorem exAff_apply (p : Point) : exAff p = (2 * p.1 + p.2 + 1, 3 * p.2 - 1) := by
  simp only [exAff, AffineEquiv.trans_apply, AffineEquiv.constVAdd_apply,
    LinearEquiv.coe_toAffineEquiv, vadd_eq_add]
  ext <;> simp [exLin] <;> ring

/-- The image of the L-shape under `exAff`. -/
def exAffineImage : Polygon := ⟨[(4, 2), (5, 5), (3, 5), (1, -1), (5, -1), (6, 2)]⟩

theorem exAffineImage_eq : exAffineImage = mapPoly exAff exLShape := by
  simp only [exAffineImage, mapPoly, exLShape, List.map_cons, List.map_nil, exAff_apply]
  norm_num

/-- Simplicity of the affine image, checked directly. -/
theorem exAffineImage_simple : exAffineImage.Simple := by
  unfold exAffineImage; hgeo_simple

/-- Simplicity of the affine image, from the affine invariance. -/
theorem exAffineImage_simple' : exAffineImage.Simple :=
  exAffineImage_eq ▸ (simple_mapPoly_iff exAff exLShape).2 exLShape_simple

/-- The affine image is triangulated by the same index triples. -/
theorem exAffineImage_triangulates : exAffineImage.Triangulates exLShapeT :=
  exAffineImage_eq ▸ (triangulates_mapPoly_iff exAff exLShape).2 exLShape_triangulates

end Chazelle.Hardening.Examples
