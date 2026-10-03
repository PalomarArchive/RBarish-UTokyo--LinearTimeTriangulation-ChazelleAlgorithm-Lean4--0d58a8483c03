module

public import Chazelle.Jordan.Jordan
public import Chazelle.Hardening.Geometry.Interior

/-!
# Geometric adequacy of `Polygon.filled`

Companion theorems (no hypotheses beyond `P.Simple`; compactness even holds for every polygon)
validating that the specification's `Polygon.filled` is the closed region enclosed by a simple
polygon.  All of them are corollaries of the polygonal Jordan curve theorem of
`Chazelle.Jordan` (`Chazelle/Jordan/Jordan.lean`).

* `simple_components` : the connected components of `P.boundaryᶜ` are exactly the two sets
  `interior P.filled` (bounded) and `P.filledᶜ` (unbounded), which are distinct;
  `simple_components_encard` : there are exactly two of them;
* `simple_interior_filled_nonempty` : `(interior P.filled).Nonempty`;
* `isCompact_filled'` : `IsCompact P.filled` (every polygon);
* `simple_frontier_filled` : `frontier P.filled = P.boundary`;
* `simple_closure_interior_filled` : `closure (interior P.filled) = P.filled`;
* also `simple_interior_filled_eq` (`interior P.filled = P.filled \ P.boundary`, which is the
  explicit interior region `Polygon.InteriorRegion`) and connectedness of the interior and of the exterior.
-/

@[expose] public section

namespace Chazelle

namespace Hardening

open Set Jordan

/-- The set of connected components of the complement of the boundary
(`connectedComponentIn` of each of its points). -/
def boundaryComplComponents (P : Polygon) : Set (Set Point) :=
  {C | ∃ p, p ∉ P.boundary ∧ connectedComponentIn P.boundaryᶜ p = C}

/-- The interior of the filled region is the filled region minus the boundary. -/
theorem simple_interior_filled_eq {P : Polygon} (hP : P.Simple) :
    interior P.filled = P.filled \ P.boundary :=
  interior_filled hP

/-- The interior of the filled region is the explicit interior region `Polygon.InteriorRegion`. -/
theorem simple_interior_filled_eq_interiorRegion {P : Polygon} (hP : P.Simple) :
    interior P.filled = {p | P.InteriorRegion p} := by
  rw [interior_filled hP, interiorRegion_eq]

/-- **Nonempty interior.** The filled region of a simple polygon has nonempty interior. -/
theorem simple_interior_filled_nonempty {P : Polygon} (hP : P.Simple) :
    (interior P.filled).Nonempty := by
  rw [interior_filled hP]; exact filled_sdiff_boundary_nonempty hP

/-- **Compactness.** The filled region is compact (for every polygon, simple or not). -/
theorem isCompact_filled' (P : Polygon) : IsCompact P.filled :=
  isCompact_filled P

/-- **Frontier.** The topological frontier of the filled region is the boundary. -/
theorem simple_frontier_filled {P : Polygon} (hP : P.Simple) :
    frontier P.filled = P.boundary := by
  rw [frontier, (isClosed_filled P).closure_eq, interior_filled hP, sdiff_sdiff_cancel_left
    (boundary_subset_filled P)]

/-- **Regular closedness.** The filled region is the closure of its interior (it is a regular closed set). -/
theorem simple_closure_interior_filled {P : Polygon} (hP : P.Simple) :
    closure (interior P.filled) = P.filled := by
  apply Subset.antisymm
  · exact (closure_mono interior_subset).trans (isClosed_filled P).closure_eq.subset
  · intro p hp
    by_cases hb : p ∈ P.boundary
    · rw [interior_filled hP]; exact boundary_subset_closure_interior hP hb
    · exact subset_closure (by rw [interior_filled hP]; exact ⟨hp, hb⟩)

/-- The interior of the filled region is bounded. -/
theorem interior_filled_isBounded (P : Polygon) : Bornology.IsBounded (interior P.filled) :=
  (Geometry.isBoundedSet_iff.1 (filled_bounded P)).subset interior_subset

/-- The complement of the filled region is unbounded. -/
theorem filled_compl_not_isBounded (P : Polygon) : ¬ Bornology.IsBounded P.filledᶜ := by
  intro h
  have h' : Bornology.IsBounded (P.filled ∪ P.filledᶜ) :=
    (Geometry.isBoundedSet_iff.1 (filled_bounded P)).union h
  rw [union_compl_self] at h'
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : Point)).1 h'
  have hmem := hR (mem_univ ((|R| + 1, 0) : Point))
  rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, Real.norm_eq_abs] at hmem
  have : |(|R| + 1)| ≤ R := (le_max_left _ _).trans hmem
  rw [abs_of_pos (by positivity)] at this
  linarith [le_abs_self R]

/-- The interior of the filled region is connected. -/
theorem simple_interior_filled_isConnected {P : Polygon} (hP : P.Simple) :
    IsConnected (interior P.filled) := by
  rw [interior_filled hP]
  exact ⟨filled_sdiff_boundary_nonempty hP, filled_sdiff_boundary_connected hP⟩

/-- The exterior (complement of the filled region) is connected. -/
theorem simple_filled_compl_isConnected {P : Polygon} (hP : P.Simple) :
    IsConnected P.filledᶜ :=
  ⟨filled_compl_nonempty P, filled_compl_connected hP⟩

/-- **Components.** The components of the complement of the boundary of a simple polygon are exactly
the interior of the filled region and the complement of the filled region; the first is bounded,
the second unbounded, and they are distinct (indeed disjoint and nonempty). -/
theorem simple_components {P : Polygon} (hP : P.Simple) :
    boundaryComplComponents P = {interior P.filled, P.filledᶜ} ∧
      interior P.filled ≠ P.filledᶜ ∧
      Bornology.IsBounded (interior P.filled) ∧ ¬ Bornology.IsBounded P.filledᶜ := by
  refine ⟨?_, ?_, interior_filled_isBounded P, filled_compl_not_isBounded P⟩
  · rw [interior_filled hP]
    ext C
    simp only [boundaryComplComponents, mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨p, hp, rfl⟩
      by_cases hf : p ∈ P.filled
      · exact Or.inl (filled_sdiff_boundary_eq_component hP ⟨hf, hp⟩).symm
      · exact Or.inr (filled_compl_eq_component hP hf).symm
    · rintro (rfl | rfl)
      · obtain ⟨w, hw⟩ := filled_sdiff_boundary_nonempty hP
        exact ⟨w, hw.2, (filled_sdiff_boundary_eq_component hP hw).symm⟩
      · obtain ⟨w, hw⟩ := filled_compl_nonempty P
        exact ⟨w, fun hb => hw (boundary_subset_filled P hb),
          (filled_compl_eq_component hP hw).symm⟩
  · intro h
    obtain ⟨w, hw⟩ := simple_interior_filled_nonempty hP
    have hw' : w ∈ P.filledᶜ := h ▸ hw
    exact hw' (interior_subset hw)

/-- **Components, counting form.** The complement of the boundary of a simple polygon has exactly two
connected components, exactly one of which is bounded. -/
theorem simple_components_encard {P : Polygon} (hP : P.Simple) :
    (boundaryComplComponents P).encard = 2 ∧
      {C ∈ boundaryComplComponents P | Bornology.IsBounded C}.encard = 1 := by
  obtain ⟨hC, hne, hb, hu⟩ := simple_components hP
  rw [hC]
  refine ⟨encard_pair hne, ?_⟩
  have : {C ∈ ({interior P.filled, P.filledᶜ} : Set (Set Point)) | Bornology.IsBounded C} =
      {interior P.filled} := by
    ext C
    simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨rfl | rfl, h⟩
      · rfl
      · exact absurd h hu
    · rintro rfl; exact ⟨Or.inl rfl, hb⟩
  rw [this, encard_singleton]

/-- The component map from Mathlib's connected components of the subspace `P.boundaryᶜ` to
subsets of the plane. -/
theorem connectedComponents_toSet_spec (P : Polygon) :
    ∃ f : ConnectedComponents (P.boundaryᶜ : Set Point) → Set Point, Function.Injective f ∧
      Set.range f = boundaryComplComponents P := by
  refine ⟨Quotient.lift (fun x : (P.boundaryᶜ : Set Point) => connectedComponentIn P.boundaryᶜ x.1)
    (fun a b h => ?_), ?_, ?_⟩
  · have hb : b ∈ connectedComponent a := by
      have h' : connectedComponent a = connectedComponent b := h
      rw [h']; exact mem_connectedComponent
    have : b.1 ∈ connectedComponentIn P.boundaryᶜ a.1 := by
      rw [connectedComponentIn_eq_image a.2]; exact ⟨b, hb, rfl⟩
    exact connectedComponentIn_eq this
  · intro x y hxy
    induction x using Quotient.inductionOn with | h a => ?_
    induction y using Quotient.inductionOn with | h b => ?_
    have hxy' : connectedComponentIn P.boundaryᶜ a.1 = connectedComponentIn P.boundaryᶜ b.1 := hxy
    have hb : b.1 ∈ connectedComponentIn P.boundaryᶜ a.1 := hxy' ▸ mem_connectedComponentIn b.2
    rw [connectedComponentIn_eq_image a.2] at hb
    obtain ⟨b', hb', hbb'⟩ := hb
    have : b' = b := Subtype.ext hbb'
    subst this
    exact (ConnectedComponents.coe_eq_coe'.2 hb').symm
  · ext C
    constructor
    · rintro ⟨x, rfl⟩
      induction x using Quotient.inductionOn with | h a => exact ⟨a.1, a.2, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨Quotient.mk _ ⟨p, hp⟩, rfl⟩

/-- **Components, Mathlib form.** The subspace `P.boundaryᶜ` of the plane has exactly two connected
components (Mathlib's `ConnectedComponents`). -/
theorem simple_card_connectedComponents {P : Polygon} (hP : P.Simple) :
    Nat.card (ConnectedComponents (P.boundaryᶜ : Set Point)) = 2 := by
  obtain ⟨f, hf, hrange⟩ := connectedComponents_toSet_spec P
  obtain ⟨hC, hne, -, -⟩ := simple_components hP
  rw [← Nat.card_range_of_injective hf, hrange, hC, Nat.card_coe_set_eq, ncard_pair hne]

end Hardening

end Chazelle
