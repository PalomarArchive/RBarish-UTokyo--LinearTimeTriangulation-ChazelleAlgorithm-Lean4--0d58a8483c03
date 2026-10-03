module

public import Chazelle.Visibility.Chord

/-!
# The horizontal visibility map

`visibilityMap P` is the set of all vertex chords of `P` (`chords P`, see `Chord.lean`), and
`chordUnion P` their union: a closed subset of the filled region.  The *regions* of the map are
the connected components of the free interior `freeRegion P = (P.filled \ P.boundary) \
chordUnion P`.

This file proves the elementary structure only: the free interior is open, every region is a
nonempty open preconnected subset of it, two regions are equal or disjoint, and the regions
cover the free interior (`regions_open`, `regions_nonempty`, `regions_eq_or_disjoint`,
`sUnion_regions`).  That each region is (the interior of) a trapezoid with horizontal top and
bottom is *not* proved here.
-/

namespace Chazelle.Visibility

@[expose] public section

open Set Filter Topology
open Chazelle.Jordan

/-- The horizontal visibility map: the set of vertex chords. -/
def visibilityMap (P : Polygon) : Set (Set Point) := chords P

/-- The union of all vertex chords. -/
def chordUnion (P : Polygon) : Set Point := ⋃₀ chords P

/-- The free interior: the interior region minus all chords. -/
def freeRegion (P : Polygon) : Set Point := (P.filled \ P.boundary) \ chordUnion P

/-- The regions of the visibility map: the connected components of the free interior. -/
def regions (P : Polygon) : Set (Set Point) :=
  {C | ∃ z ∈ freeRegion P, C = connectedComponentIn (freeRegion P) z}

theorem visibilityMap_ncard_le (P : Polygon) : (visibilityMap P).ncard ≤ 2 * P.n :=
  chords_ncard_le P

/-- The union of the chords is closed (finitely many closed segments). -/
theorem isClosed_chordUnion (P : Polygon) : IsClosed (chordUnion P) :=
  (chords_finite P).isClosed_sUnion fun _ hS => chords_isClosed hS

/-- Every chord lies in the filled region. -/
theorem chordSet_subset_filled {P : Polygon} (hP : P.Simple) {i : ℕ} (hi : i < P.n) {σ : ℝ}
    (h : DirInterior P i σ) : chordSet P i σ ⊆ P.filled := by
  intro p hp
  rcases mem_chordSet_cases hP hi h hp with rfl | rfl | hint
  · exact boundary_subset_filled P ⟨i, hi, Geometry.left_mem_segment _ _⟩
  · exact boundary_subset_filled P (chordEnd_mem_boundary hP hi h)
  · exact hint.1

/-- The union of the chords lies in the filled region. -/
theorem chordUnion_subset_filled {P : Polygon} (hP : P.Simple) : chordUnion P ⊆ P.filled := by
  rintro p ⟨S, ⟨i, σ, hi, -, h, rfl⟩, hp⟩
  exact chordSet_subset_filled hP hi h hp

/-- The free interior is open. -/
theorem isOpen_freeRegion {P : Polygon} (hP : P.Simple) : IsOpen (freeRegion P) :=
  (isOpen_filled_sdiff_boundary hP).sdiff (isClosed_chordUnion P)

theorem freeRegion_subset_interior (P : Polygon) : freeRegion P ⊆ P.filled \ P.boundary :=
  fun _ h => h.1

/-- Every region is open. -/
theorem regions_open {P : Polygon} (hP : P.Simple) {C : Set Point} (hC : C ∈ regions P) :
    IsOpen C := by
  obtain ⟨z, -, rfl⟩ := hC
  exact (isOpen_freeRegion hP).connectedComponentIn

/-- Every region is nonempty. -/
theorem regions_nonempty {P : Polygon} {C : Set Point} (hC : C ∈ regions P) : C.Nonempty := by
  obtain ⟨z, hz, rfl⟩ := hC
  exact ⟨z, mem_connectedComponentIn hz⟩

/-- Every region is preconnected. -/
theorem regions_isPreconnected {P : Polygon} {C : Set Point} (hC : C ∈ regions P) :
    IsPreconnected C := by
  obtain ⟨z, -, rfl⟩ := hC
  exact isPreconnected_connectedComponentIn

/-- Every region lies in the free interior. -/
theorem regions_subset {P : Polygon} {C : Set Point} (hC : C ∈ regions P) : C ⊆ freeRegion P := by
  obtain ⟨z, -, rfl⟩ := hC
  exact connectedComponentIn_subset _ _

/-- Two regions are equal or disjoint. -/
theorem regions_eq_or_disjoint {P : Polygon} {C D : Set Point} (hC : C ∈ regions P)
    (hD : D ∈ regions P) : C = D ∨ Disjoint C D := by
  obtain ⟨z, -, rfl⟩ := hC
  obtain ⟨w, -, rfl⟩ := hD
  by_cases h : Disjoint (connectedComponentIn (freeRegion P) z)
      (connectedComponentIn (freeRegion P) w)
  · exact Or.inr h
  · left
    obtain ⟨p, hpz, hpw⟩ := not_disjoint_iff.1 h
    rw [connectedComponentIn_eq hpz, connectedComponentIn_eq hpw]

/-- The regions cover the free interior. -/
theorem sUnion_regions (P : Polygon) : ⋃₀ regions P = freeRegion P := by
  apply Subset.antisymm
  · rintro p ⟨C, hC, hp⟩
    exact regions_subset hC hp
  · intro p hp
    exact ⟨_, ⟨p, hp, rfl⟩, mem_connectedComponentIn hp⟩

/-- The regions, the chords and the boundary partition the filled region. -/
theorem filled_eq_union (P : Polygon) :
    P.filled = P.boundary ∪ (chordUnion P ∩ (P.filled \ P.boundary)) ∪ ⋃₀ regions P := by
  rw [sUnion_regions]
  ext p
  simp only [freeRegion, mem_union, mem_inter_iff, Set.mem_sdiff]
  constructor
  · intro hp
    by_cases hb : p ∈ P.boundary
    · exact Or.inl (Or.inl hb)
    · by_cases hc : p ∈ chordUnion P
      · exact Or.inl (Or.inr ⟨hc, hp, hb⟩)
      · exact Or.inr ⟨⟨hp, hb⟩, hc⟩
  · rintro ((hb | ⟨-, hf, -⟩) | ⟨⟨hf, -⟩, -⟩)
    · exact boundary_subset_filled P hb
    · exact hf
    · exact hf

end

end Chazelle.Visibility
