module

public import Chazelle.Hardening.Combinatorics.Count

/-!
# Every input vertex is used

* `Polygon.UsesAllVertices P T`: every index `i < n` is a corner index of some triangle of `T`;
* `Polygon.TriangulatesAll P T := P.Triangulates T ∧ P.UsesAllVertices T`, the contract with the
  vertex condition made explicit;
* `Hardening.usesAllVertices_of_triangulates`: for a simple polygon, a triangulation in the sense of
  the specification uses every vertex — including vertices with a straight angle;
* `Hardening.triangulates_iff_triangulatesAll`: for a simple polygon the two contracts are
  equivalent.

The proof applies the counting lemma `PtTriangulates.length_add_two` (`Count.lean`): the corner
points of the `n − 2` triangles number `(n − 2) + 2 = n`, and they are among the `n` pairwise
distinct vertices, so every vertex is a corner.
-/

namespace Chazelle

@[expose] public section

namespace Polygon

/-- **Every input vertex is used**: each index below `n` is a corner index of some output
triangle. -/
def UsesAllVertices (P : Polygon) (T : List Triangle) : Prop :=
  ∀ i < P.n, ∃ t ∈ T, i = t.1 ∨ i = t.2.1 ∨ i = t.2.2

/-- The triangulation contract with the vertex-usage condition made explicit. -/
def TriangulatesAll (P : Polygon) (T : List Triangle) : Prop :=
  P.Triangulates T ∧ P.UsesAllVertices T

end Polygon

namespace Hardening

open Combinatorics

/-- The point triangle of an index triangle. -/
def Combinatorics.ptOf (P : Polygon) (t : Polygon.Triangle) : PtTri :=
  (P.vtx t.1, P.vtx t.2.1, P.vtx t.2.2)

theorem Combinatorics.ptSet_ptOf (P : Polygon) (t : Polygon.Triangle) :
    ptSet (ptOf P t) = P.triSet t := rfl

theorem Combinatorics.ptVerts_ptOf (P : Polygon) (t : Polygon.Triangle) :
    ptVerts (ptOf P t) = P.triVertices t := rfl

/-- A triangulation, read through its corner points, triangulates in the point sense. -/
theorem Combinatorics.ptTriangulates_of_triangulates {P : Polygon} {T : List Polygon.Triangle}
    (hT : P.Triangulates T) : PtTriangulates P (T.map (ptOf P)) := by
  obtain ⟨hvalid, -, hcover, hdisj, hconf⟩ := hT
  refine ⟨?_, ?_, ?_, List.pairwise_map.2 hdisj, List.pairwise_map.2 hconf⟩
  · intro t ht
    obtain ⟨t', ht', rfl⟩ := List.mem_map.1 ht
    exact (hvalid t' ht').2.2.2
  · intro t ht p hp
    obtain ⟨t', ht', rfl⟩ := List.mem_map.1 ht
    obtain ⟨h1, h2, h3, -⟩ := hvalid t' ht'
    simp only [ptVerts, ptOf, Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨_, h1, rfl⟩
    · exact ⟨_, h2, rfl⟩
    · exact ⟨_, h3, rfl⟩
  · rw [← hcover]
    ext p
    simp only [Set.mem_ofPred_eq, List.mem_map]
    constructor
    · rintro ⟨_, ⟨t, ht, rfl⟩, hp⟩; exact ⟨t, ht, hp⟩
    · rintro ⟨t, ht, hp⟩; exact ⟨_, ⟨t, ht, rfl⟩, hp⟩

/-- **Every vertex is used.**  For a simple polygon, every triangulation in the sense of the specification uses
every input vertex as a corner (including vertices with a straight angle): the count `n − 2`
together with coverage, disjointness and conformity forces it. -/
theorem usesAllVertices_of_triangulates {P : Polygon} (hP : P.Simple)
    {T : List Polygon.Triangle} (hT : P.Triangulates T) : P.UsesAllVertices T := by
  have hpt := ptTriangulates_of_triangulates hT
  have hc := hpt.length_add_two hP
  rw [List.length_map, hT.2.1] at hc
  have hsub : cornerSet (T.map (ptOf P)) ⊆ (Finset.range P.n).image P.vtx := by
    intro x hx
    obtain ⟨t, ht, hxt⟩ := mem_cornerSet.1 hx
    obtain ⟨i, hi, rfl⟩ := hpt.vert t ht x hxt
    exact Finset.mem_image.2 ⟨i, Finset.mem_range.2 hi, rfl⟩
  have hcard : ((Finset.range P.n).image P.vtx).card = P.n := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro i hi j hj hij
    exact hP.2.1 i j (Finset.mem_range.1 hi) (Finset.mem_range.1 hj) hij
  have heq := Finset.eq_of_subset_of_card_le hsub (by rw [hcard, hc])
  intro i hi
  have hmem : P.vtx i ∈ cornerSet (T.map (ptOf P)) :=
    heq ▸ Finset.mem_image_of_mem _ (Finset.mem_range.2 hi)
  obtain ⟨t, ht, hxt⟩ := mem_cornerSet.1 hmem
  obtain ⟨t', ht', rfl⟩ := List.mem_map.1 ht
  obtain ⟨h1, h2, h3, -⟩ := hT.1 t' ht'
  refine ⟨t', ht', ?_⟩
  simp only [ptVerts, ptOf, Set.mem_insert_iff, Set.mem_singleton_iff] at hxt
  rcases hxt with h | h | h
  · exact Or.inl (hP.2.1 _ _ hi h1 h)
  · exact Or.inr (Or.inl (hP.2.1 _ _ hi h2 h))
  · exact Or.inr (Or.inr (hP.2.1 _ _ hi h3 h))

/-- **Equivalence of contracts.**  For a simple polygon, triangulating in the sense of the
specification is equivalent to triangulating with every vertex used. -/
theorem triangulates_iff_triangulatesAll {P : Polygon} (hP : P.Simple)
    {T : List Polygon.Triangle} : P.Triangulates T ↔ P.TriangulatesAll T :=
  ⟨fun h => ⟨h, usesAllVertices_of_triangulates hP h⟩, fun h => h.1⟩

end Hardening

end

end Chazelle
