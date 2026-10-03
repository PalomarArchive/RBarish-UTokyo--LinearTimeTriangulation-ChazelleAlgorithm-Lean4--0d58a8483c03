module

public import Chazelle.Geometry.Basic
public import Mathlib.Topology.MetricSpace.Bounded

/-!
# An explicit interior region

The specification (`Chazelle/Spec.lean`) defines

  `P.filled = P.boundary ∪ {p | IsBoundedSet (connectedComponentIn P.boundaryᶜ p)}`,

which silently relies on Mathlib's convention that `connectedComponentIn F p = ∅` when
`p ∉ F` (so that every boundary point satisfies the second clause vacuously).  This file makes
the intended reading explicit:

* `Polygon.InteriorRegion P p` : `p` is off the boundary and its component in the complement of
  the boundary is bounded;
* `Polygon.filled' P = P.boundary ∪ {p | P.InteriorRegion p}`;
* `filled'_eq_filled` : `P.filled' = P.filled` for **every** polygon (no simplicity
  hypothesis is needed);
* `isBoundedSet_iff_isBounded` : the specification's `IsBoundedSet` is Mathlib's metric
  boundedness `Bornology.IsBounded` on `Point = ℝ × ℝ` (sup metric), with the equivalent forms
  "contained in a closed ball about the origin" and "finite diameter bound".
-/

@[expose] public section

namespace Chazelle

open Set Metric

namespace Polygon

/-- The explicit interior region of a polygon: points off the boundary whose connected component
in the complement of the boundary is bounded. -/
def InteriorRegion (P : Polygon) (p : Point) : Prop :=
  p ∉ P.boundary ∧ IsBoundedSet (connectedComponentIn (P.boundary)ᶜ p)

/-- The explicit filled region: the boundary together with the explicit interior region. -/
def filled' (P : Polygon) : Set Point :=
  P.boundary ∪ {p | P.InteriorRegion p}

end Polygon

namespace Hardening

/-- **Explicit filled region.** The explicit filled region is the specification's filled region, for every polygon
(simple or not).  The only difference between the two definitions is on boundary points, which
belong to both through the explicit `P.boundary ∪ _`. -/
theorem filled'_eq_filled (P : Polygon) : P.filled' = P.filled := by
  ext p
  simp only [Polygon.filled', Polygon.filled, Polygon.InteriorRegion, mem_union, mem_ofPred_eq]
  constructor
  · rintro (h | ⟨-, h⟩)
    · exact Or.inl h
    · exact Or.inr h
  · rintro (h | h)
    · exact Or.inl h
    · by_cases hp : p ∈ P.boundary
      · exact Or.inl hp
      · exact Or.inr ⟨hp, h⟩

/-- Off the boundary, membership in the filled region is exactly the explicit interior
condition. -/
theorem mem_filled_iff_interiorRegion (P : Polygon) {p : Point} (hp : p ∉ P.boundary) :
    p ∈ P.filled ↔ P.InteriorRegion p := by
  rw [← filled'_eq_filled]
  simp only [Polygon.filled', mem_union, mem_ofPred_eq, hp, false_or]

/-- The explicit interior region is the filled region minus the boundary. -/
theorem interiorRegion_eq (P : Polygon) :
    {p | P.InteriorRegion p} = P.filled \ P.boundary := by
  ext p
  simp only [mem_ofPred_eq, mem_sdiff]
  constructor
  · intro h; exact ⟨(mem_filled_iff_interiorRegion P h.1).2 h, h.1⟩
  · rintro ⟨h, hb⟩; exact (mem_filled_iff_interiorRegion P hb).1 h

/-- **Boundedness.** The specification's `IsBoundedSet` is standard metric boundedness on
`Point = ℝ × ℝ` (Mathlib's product metric, i.e. the sup metric). -/
theorem isBoundedSet_iff_isBounded (S : Set Point) :
    IsBoundedSet S ↔ Bornology.IsBounded S :=
  Geometry.isBoundedSet_iff

/-- `IsBoundedSet S` iff `S` lies in some closed ball about the origin. -/
theorem isBoundedSet_iff_subset_closedBall (S : Set Point) :
    IsBoundedSet S ↔ ∃ R : ℝ, S ⊆ closedBall (0 : Point) R := by
  rw [isBoundedSet_iff_isBounded]
  exact isBounded_iff_subset_closedBall 0

/-- `IsBoundedSet S` iff the distances between points of `S` are uniformly bounded. -/
theorem isBoundedSet_iff_dist_le (S : Set Point) :
    IsBoundedSet S ↔ ∃ C : ℝ, ∀ ⦃x⦄, x ∈ S → ∀ ⦃y⦄, y ∈ S → dist x y ≤ C := by
  rw [isBoundedSet_iff_isBounded]
  exact Metric.isBounded_iff

end Hardening

end Chazelle
