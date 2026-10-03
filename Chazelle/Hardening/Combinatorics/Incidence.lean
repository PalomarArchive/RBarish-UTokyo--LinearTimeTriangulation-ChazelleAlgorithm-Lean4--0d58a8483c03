module

public import Chazelle.Hardening.Combinatorics.Sides
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Edge incidences, the dual tree and the triangulated disk

For a simple polygon `P` and `P.Triangulates T` (sides counted as unordered index pairs with
multiplicity across triangle occurrences, `sideList T`):

* `count_cycleEdge`: every polygon edge `{i, (i + 1) mod n}` occurs exactly once;
* `count_of_not_mem_cycleEdges`: every other occurring side occurs exactly twice;
* `card_interiorSides`: exactly `n − 3` distinct internal diagonals;
* `card_sides`: exactly `2n − 3` distinct sides;
* `card_usedVertices`: the corner indices are exactly `0, …, n − 1` (`n` vertices);
* `euler_characteristic`: `V − E + F = 1` with `V = n`, `E = 2n − 3`, `F = n − 2`;
* `boundary_sides_eq`: the sides of multiplicity one (the boundary of the triangle complex) are
  exactly the `n` edges of the input cycle, and `union_boundary_sides`: their segments make up
  exactly `P.boundary`;
* `dualGraph_isTree`: the triangle-adjacency graph on `Fin T.length` (two triangles adjacent when
  they share a side) is a tree (`SimpleGraph.IsTree`): it is connected
  (`dualGraph_connected`, from the connectedness of the open interior region) and has
  `n − 3 = |T| − 1` edges (`card_edgeSet_dualGraph`, one per internal diagonal);
* `triangulates_disk`: all of the above bundled — the output is a triangulated disk whose
  underlying set is `P.filled` and whose boundary complex is the input cycle.
-/

namespace Chazelle

@[expose] public section

namespace Hardening.Combinatorics

open Set Topology
open Chazelle.Geometry
open Chazelle.Jordan (interior_filled filled_sdiff_boundary_connected simple_vtx_inj succIdx_ne
  simple_vtx_ne)
open Chazelle.Existence (vtx_mem_boundary)

variable {P : Polygon} {T : List Polygon.Triangle}

/-! ### List helpers -/

theorem length_eq_one_of {α : Type*} {l : List α} (hl : l.Nodup) (hne : ∃ a, a ∈ l)
    (h : ∀ a ∈ l, ∀ b ∈ l, a = b) : l.length = 1 := by
  match l, hl, hne, h with
  | [], _, ⟨a, ha⟩, _ => simp at ha
  | [a], _, _, _ => rfl
  | a :: b :: l, hl, _, h =>
    exfalso
    have hab := h a (by simp) b (by simp)
    have := (List.nodup_cons.1 hl).1
    exact this (by rw [hab]; simp)

theorem length_eq_two_of {α : Type*} {l : List α} (hl : l.Nodup) {a b : α} (ha : a ∈ l)
    (hb : b ∈ l) (hab : a ≠ b)
    (h : ∀ x ∈ l, ∀ y ∈ l, ∀ z ∈ l, x ≠ y → x ≠ z → y ≠ z → False) : l.length = 2 := by
  match l, hl, ha, hb, h with
  | [], _, ha, _, _ => simp at ha
  | [c], _, ha, hb, _ =>
    simp only [List.mem_singleton] at ha hb
    exact absurd (ha.trans hb.symm) hab
  | [c, d], _, _, _, _ => rfl
  | c :: d :: e :: l, hl, _, _, h =>
    exfalso
    have h1 := (List.nodup_cons.1 hl).1
    have h2 := (List.nodup_cons.1 (List.nodup_cons.1 hl).2).1
    exact h c (by simp) d (by simp) e (by simp) (fun h' => h1 (by rw [h']; simp))
      (fun h' => h1 (by rw [h']; simp)) (fun h' => h2 (by rw [h']; simp))

theorem getElem_ne_of_ne (hnd : T.Nodup) {i j : Fin T.length} (h : i ≠ j) : T[i.1] ≠ T[j.1] :=
  fun e => h (Fin.ext ((hnd.getElem_inj_iff).1 e))

/-! ### Side multiplicities -/

/-- **Every polygon edge is a side of exactly one triangle.** -/
theorem count_cycleEdge (hP : P.Simple) (hT : P.Triangulates T) {k : ℕ} (hk : k < P.n) :
    (sideList T).count (P.cycleEdge k) = 1 := by
  rw [count_sideList hT.1, List.countP_eq_length_filter]
  have hnd := (nodup_of_triangulates hT).filter (fun t => decide (P.cycleEdge k ∈ triSides t))
  have hk1 : k ≠ (k + 1) % P.n := (succIdx_ne P hP.1 hk).symm
  apply length_eq_one_of hnd
  · obtain ⟨t, ht, h1, h2⟩ := exists_cycleEdge_side hP hT hk
    exact ⟨t, List.mem_filter.2 ⟨ht, decide_eq_true (sym2_mem_triSides h1 h2 hk1)⟩⟩
  · intro t ht u hu
    rw [List.mem_filter] at ht hu
    have hte : s(k, (k + 1) % P.n) ∈ triSides t := of_decide_eq_true ht.2
    have hue : s(k, (k + 1) % P.n) ∈ triSides u := of_decide_eq_true hu.2
    obtain ⟨c1, c2⟩ := corners_of_mem_triSides hte
    obtain ⟨d1, d2⟩ := corners_of_mem_triSides hue
    by_contra htu
    exact not_two_cycleEdge hP hT hk ht.1 hu.1 htu c1 c2 d1 d2

/-- **Every side that is not a polygon edge is a side of exactly two triangles.** -/
theorem count_of_not_mem_cycleEdges (hP : P.Simple) (hT : P.Triangulates T) {e : Sym2 ℕ}
    (he : e ∈ sideList T) (hnb : e ∉ P.cycleEdges) : (sideList T).count e = 2 := by
  obtain ⟨x, y, rfl⟩ := exists_eq_mk e
  obtain ⟨t, ht, het⟩ := mem_sideList.1 he
  have hxy := ne_of_mem_triSides (hT.1 t ht) het
  obtain ⟨hx, hy⟩ := corners_of_mem_triSides het
  have hmid : lerp (P.vtx x) (P.vtx y) (1 / 2) ∉ P.boundary := by
    intro hb
    obtain ⟨k, hk, hk'⟩ := side_eq_cycleEdge_of_mem_boundary hP hT ht hx hy hxy (by norm_num)
      (by norm_num) hb
    exact hnb (Finset.mem_image.2 ⟨k, Finset.mem_range.2 hk, hk'.symm⟩)
  obtain ⟨u, hu, hut, hxu, hyu⟩ := exists_other_of_not_mem_boundary hP hT ht hx hy hxy hmid
  rw [count_sideList hT.1, List.countP_eq_length_filter]
  refine length_eq_two_of ((nodup_of_triangulates hT).filter _) (a := t) (b := u)
    (List.mem_filter.2 ⟨ht, decide_eq_true het⟩)
    (List.mem_filter.2 ⟨hu, decide_eq_true (sym2_mem_triSides hxu hyu hxy)⟩) (Ne.symm hut) ?_
  intro a ha b hb c hc hab hac hbc
  rw [List.mem_filter] at ha hb hc
  obtain ⟨xa, ya⟩ := corners_of_mem_triSides (of_decide_eq_true ha.2)
  obtain ⟨xb, yb⟩ := corners_of_mem_triSides (of_decide_eq_true hb.2)
  obtain ⟨xc, yc⟩ := corners_of_mem_triSides (of_decide_eq_true hc.2)
  exact not_three hP hT ha.1 hb.1 hc.1 hab hac hbc hxy xa ya xb yb xc yc

/-! ### Counting distinct sides -/

theorem cycleEdge_injOn (hn : 3 ≤ P.n) {i j : ℕ} (hi : i < P.n) (hj : j < P.n)
    (h : P.cycleEdge i = P.cycleEdge j) : i = j := by
  unfold Polygon.cycleEdge at h
  rcases Sym2.eq_iff.1 h with ⟨h1, -⟩ | ⟨h1, h2⟩
  · exact h1
  · exfalso
    rcases Nat.lt_or_ge (j + 1) P.n with hj1 | hj1
    · rw [Nat.mod_eq_of_lt hj1] at h1
      subst h1
      rcases Nat.lt_or_ge (j + 1 + 1) P.n with hj2 | hj2
      · rw [Nat.mod_eq_of_lt hj2] at h2; omega
      · rw [show j + 1 + 1 = P.n by omega, Nat.mod_self] at h2; omega
    · rw [show j + 1 = P.n by omega, Nat.mod_self] at h1
      subst h1
      rw [Nat.mod_eq_of_lt (by omega : 0 + 1 < P.n)] at h2
      omega

theorem card_cycleEdges (hP : P.Simple) : P.cycleEdges.card = P.n := by
  rw [Polygon.cycleEdges, Finset.card_image_of_injOn, Finset.card_range]
  intro i hi j hj h
  exact cycleEdge_injOn hP.1 (Finset.mem_range.1 hi) (Finset.mem_range.1 hj) h

theorem cycleEdges_subset (hP : P.Simple) (hT : P.Triangulates T) :
    P.cycleEdges ⊆ (sideList T).toFinset := by
  intro e he
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 he
  refine List.mem_toFinset.2 (List.count_pos_iff.1 ?_)
  rw [count_cycleEdge hP hT (Finset.mem_range.1 hk)]
  norm_num

/-- The distinct sides that are not polygon edges: the internal diagonals. -/
theorem card_aux (hP : P.Simple) (hT : P.Triangulates T) :
    ((sideList T).toFinset.filter (· ∉ P.cycleEdges)).card = P.n - 3 ∧
      (sideList T).toFinset.card = 2 * P.n - 3 := by
  set S := sideList T with hS
  set I := S.toFinset.filter (· ∉ P.cycleEdges) with hI
  have hsplit : S.toFinset = P.cycleEdges ∪ I := by
    ext e
    constructor
    · intro he
      by_cases h : e ∈ P.cycleEdges
      · exact Finset.mem_union_left _ h
      · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨he, h⟩)
    · intro he
      rcases Finset.mem_union.1 he with h | h
      · exact cycleEdges_subset hP hT h
      · exact (Finset.mem_filter.1 h).1
  have hdisj : Disjoint P.cycleEdges I :=
    Finset.disjoint_left.2 fun e h1 h2 => (Finset.mem_filter.1 h2).2 h1
  have hsum := List.sum_toFinset_count_eq_length S
  rw [hsplit, Finset.sum_union hdisj] at hsum
  have h1 : ∑ e ∈ P.cycleEdges, S.count e = P.n := by
    rw [Finset.sum_congr rfl (g := fun _ => 1), Finset.sum_const, smul_eq_mul, mul_one,
      card_cycleEdges hP]
    intro e he
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 he
    exact count_cycleEdge hP hT (Finset.mem_range.1 hk)
  have h2 : ∑ e ∈ I, S.count e = 2 * I.card := by
    rw [Finset.sum_congr rfl (g := fun _ => 2), Finset.sum_const, smul_eq_mul, mul_comm]
    intro e he
    obtain ⟨he1, he2⟩ := Finset.mem_filter.1 he
    exact count_of_not_mem_cycleEdges hP hT (List.mem_toFinset.1 he1) he2
  rw [h1, h2, hS, length_sideList] at hsum
  have hlen := hT.2.1
  have h3 := hP.1
  have hI' : I.card = P.n - 3 := by omega
  refine ⟨hI', ?_⟩
  rw [hsplit, Finset.card_union_of_disjoint hdisj, card_cycleEdges hP, hI']
  omega

/-- **Exactly `n − 3` distinct internal diagonals.** -/
theorem card_interiorSides (hP : P.Simple) (hT : P.Triangulates T) :
    ((sideList T).toFinset.filter (· ∉ P.cycleEdges)).card = P.n - 3 :=
  (card_aux hP hT).1

/-- **Exactly `2n − 3` distinct sides.** -/
theorem card_sides (hP : P.Simple) (hT : P.Triangulates T) :
    (sideList T).toFinset.card = 2 * P.n - 3 :=
  (card_aux hP hT).2

/-! ### Vertices -/

/-- All corner indices of the triangles of `T`, with multiplicity. -/
def cornerList (T : List Polygon.Triangle) : List ℕ := T.flatMap fun t => [t.1, t.2.1, t.2.2]

/-- **The corner indices are exactly `0, …, n − 1`.** -/
theorem usedVertices_eq (hP : P.Simple) (hT : P.Triangulates T) :
    (cornerList T).toFinset = Finset.range P.n := by
  ext i
  simp only [List.mem_toFinset, cornerList, List.mem_flatMap, List.mem_cons, List.mem_nil_iff,
    or_false, Finset.mem_range]
  constructor
  · rintro ⟨t, ht, hi⟩
    exact corner_lt (hT.1 t ht) hi
  · intro hi
    exact usesAllVertices_of_triangulates hP hT i hi

theorem card_usedVertices (hP : P.Simple) (hT : P.Triangulates T) :
    (cornerList T).toFinset.card = P.n := by
  rw [usedVertices_eq hP hT, Finset.card_range]

/-- **Euler characteristic of the triangulated disk**: `V − E + F = 1`. -/
theorem euler_characteristic (hP : P.Simple) (hT : P.Triangulates T) :
    ((cornerList T).toFinset.card : ℤ) - ((sideList T).toFinset.card : ℤ) + (T.length : ℤ) = 1 := by
  rw [card_usedVertices hP hT, card_sides hP hT]
  have hlen := hT.2.1
  have h3 := hP.1
  have e1 : ((2 * P.n - 3 : ℕ) : ℤ) = 2 * (P.n : ℤ) - 3 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have e2 : (T.length : ℤ) = (P.n : ℤ) - 2 := by omega
  rw [e1, e2]
  ring

/-! ### The boundary complex is the input cycle -/

/-- **The sides of multiplicity one are exactly the edges of the input cycle.** -/
theorem boundary_sides_eq (hP : P.Simple) (hT : P.Triangulates T) :
    (sideList T).toFinset.filter (fun e => (sideList T).count e = 1) = P.cycleEdges := by
  ext e
  rw [Finset.mem_filter]
  constructor
  · rintro ⟨he, h1⟩
    by_contra hnb
    rw [count_of_not_mem_cycleEdges hP hT (List.mem_toFinset.1 he) hnb] at h1
    exact absurd h1 (by norm_num)
  · intro he
    refine ⟨cycleEdges_subset hP hT he, ?_⟩
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 he
    exact count_cycleEdge hP hT (Finset.mem_range.1 hk)

/-- The closed segment of an unordered index pair. -/
noncomputable def sideSeg (P : Polygon) (e : Sym2 ℕ) : Set Point :=
  Sym2.lift ⟨fun a b => Chazelle.segment (P.vtx a) (P.vtx b),
    fun a b => Chazelle.Geometry.segment_comm _ _⟩ e

theorem sideSeg_cycleEdge (P : Polygon) (k : ℕ) : sideSeg P (P.cycleEdge k) = P.edge k := by
  simp [sideSeg, Polygon.cycleEdge, Sym2.lift_mk, Polygon.edge]

/-- **The boundary of the triangle complex, as a point set, is the polygon boundary.** -/
theorem union_boundary_sides (hP : P.Simple) (hT : P.Triangulates T) :
    {p | ∃ e ∈ sideList T, (sideList T).count e = 1 ∧ p ∈ sideSeg P e} = P.boundary := by
  ext p
  simp only [Set.mem_setOf_eq]
  constructor
  · rintro ⟨e, he, h1, hp⟩
    have hmem : e ∈ (sideList T).toFinset.filter (fun e => (sideList T).count e = 1) :=
      Finset.mem_filter.2 ⟨List.mem_toFinset.2 he, h1⟩
    rw [boundary_sides_eq hP hT] at hmem
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hmem
    rw [sideSeg_cycleEdge] at hp
    exact ⟨k, Finset.mem_range.1 hk, hp⟩
  · rintro ⟨k, hk, hp⟩
    have hmem : P.cycleEdge k ∈ P.cycleEdges := Finset.mem_image.2 ⟨k, Finset.mem_range.2 hk, rfl⟩
    rw [← boundary_sides_eq hP hT, Finset.mem_filter] at hmem
    exact ⟨_, List.mem_toFinset.1 hmem.1, hmem.2, by rw [sideSeg_cycleEdge]; exact hp⟩

/-! ### The dual graph -/

/-- The triangle-adjacency graph: positions in `T`, adjacent when the triangles share a side. -/
def dualGraph (T : List Polygon.Triangle) : SimpleGraph (Fin T.length) where
  Adj i j := i ≠ j ∧ ∃ e, e ∈ triSides T[i.1] ∧ e ∈ triSides T[j.1]
  symm := ⟨by rintro i j ⟨h, e, h1, h2⟩; exact ⟨Ne.symm h, e, h2, h1⟩⟩
  loopless := ⟨by rintro i ⟨h, -⟩; exact h rfl⟩

/-- A vertex point of a triangle is the vertex of one of its corner indices. -/
theorem exists_corner_of_mem_triVertices {t : Polygon.Triangle} {a : Point}
    (h : a ∈ P.triVertices t) : ∃ x, IsCorner t x ∧ a = P.vtx x := by
  simp only [Polygon.triVertices, Set.mem_insert_iff, Set.mem_singleton_iff] at h
  rcases h with h | h | h
  · exact ⟨_, Or.inl rfl, h⟩
  · exact ⟨_, Or.inr (Or.inl rfl), h⟩
  · exact ⟨_, Or.inr (Or.inr rfl), h⟩

/-- Two triangles that do not share a side meet in at most one vertex. -/
theorem triVertices_inter_subsingleton (hP : P.Simple) (hT : P.Triangulates T)
    {t u : Polygon.Triangle} (ht : t ∈ T) (hu : u ∈ T)
    (hns : ¬ ∃ e, e ∈ triSides t ∧ e ∈ triSides u) :
    (P.triVertices t ∩ P.triVertices u).Subsingleton := by
  intro a ⟨hat, hau⟩ b ⟨hbt, hbu⟩
  by_contra hab
  obtain ⟨x, hx, rfl⟩ := exists_corner_of_mem_triVertices hat
  obtain ⟨y, hy, rfl⟩ := exists_corner_of_mem_triVertices hbt
  have hxy : x ≠ y := fun h => hab (by rw [h])
  have hv := hT.1 t ht
  have hxu := corner_of_vtx_mem hP (hT.1 u hu) (corner_lt hv hx) hau
  have hyu := corner_of_vtx_mem hP (hT.1 u hu) (corner_lt hv hy) hbu
  exact hns ⟨_, sym2_mem_triSides hx hy hxy, sym2_mem_triSides hxu hyu hxy⟩

/-- **The dual graph is connected**: otherwise the open interior region would split into the
interiors of two unions of triangles meeting only at polygon vertices. -/
theorem dualGraph_connected (hP : P.Simple) (hT : P.Triangulates T) : (dualGraph T).Connected := by
  have hlen : 0 < T.length := by have := hT.2.1; have := hP.1; omega
  have hnd := nodup_of_triangulates hT
  rw [SimpleGraph.connected_iff]
  refine ⟨?_, ⟨⟨0, hlen⟩⟩⟩
  intro i j
  by_contra hij
  set A : Set (Fin T.length) := {k | (dualGraph T).Reachable i k} with hA
  have hiA : i ∈ A := SimpleGraph.Reachable.refl i
  have hjA : j ∉ A := hij
  set UA : Set Point := ⋃ k ∈ A, P.triSet T[k.1] with hUA
  set UB : Set Point := ⋃ k ∈ Aᶜ, P.triSet T[k.1] with hUB
  have hcA : IsClosed UA :=
    (Set.toFinite A).isClosed_biUnion fun k _ => isClosed_triangle _ _ _
  have hcB : IsClosed UB :=
    (Set.toFinite Aᶜ).isClosed_biUnion fun k _ => isClosed_triangle _ _ _
  have hcov : P.filled \ P.boundary ⊆ UA ∪ UB := by
    rintro x ⟨hx, -⟩
    rw [← hT.2.2.1] at hx
    obtain ⟨t, ht, hxt⟩ := hx
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 ht
    by_cases hkA : (⟨k, hk⟩ : Fin T.length) ∈ A
    · exact Or.inl (mem_iUnion₂.2 ⟨⟨k, hk⟩, hkA, hxt⟩)
    · exact Or.inr (mem_iUnion₂.2 ⟨⟨k, hk⟩, hkA, hxt⟩)
  have hempty : (P.filled \ P.boundary) ∩ (UA ∩ UB) = ∅ := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_diff, Set.mem_empty_iff_false, iff_false]
    rintro ⟨⟨-, hxb⟩, hxA, hxB⟩
    obtain ⟨k₁, hk₁, hx₁⟩ := mem_iUnion₂.1 hxA
    obtain ⟨k₂, hk₂, hx₂⟩ := mem_iUnion₂.1 hxB
    have hne : k₁ ≠ k₂ := fun h => hk₂ (h ▸ hk₁)
    have hns : ¬ ∃ e, e ∈ triSides T[k₁.1] ∧ e ∈ triSides T[k₂.1] := by
      rintro ⟨e, h1, h2⟩
      exact hk₂ (SimpleGraph.Reachable.trans hk₁ (SimpleGraph.Adj.reachable ⟨hne, e, h1, h2⟩))
    have hsub := triVertices_inter_subsingleton hP hT (List.getElem_mem _) (List.getElem_mem _)
      hns
    have hx : x ∈ P.triSet T[k₁.1] ∩ P.triSet T[k₂.1] := ⟨hx₁, hx₂⟩
    rw [conforming_of_ne hT (List.getElem_mem _) (List.getElem_mem _)
      (getElem_ne_of_ne hnd hne), convexHull_subsingleton hsub] at hx
    obtain ⟨y, hy, rfl⟩ := exists_corner_of_mem_triVertices hx.1
    exact hxb (vtx_mem_boundary P (corner_lt (hT.1 _ (List.getElem_mem _)) hy))
  rcases (isPreconnected_iff_subset_of_disjoint_closed.1 (filled_sdiff_boundary_connected hP))
      UA UB hcA hcB hcov hempty with hS | hS
  · obtain ⟨c, hc⟩ := interior_triSet_nonempty (hT.1 _ (List.getElem_mem j.2))
    obtain ⟨k, hkA, hck⟩ :=
      mem_iUnion₂.1 (hS (interior_triSet_subset hP hT (List.getElem_mem _) hc))
    have hne : j ≠ k := fun h => hjA (h ▸ hkA)
    have hdis := disjoint_interior_triangle (hT.1 _ (List.getElem_mem k.2)).2.2.2
      (disjoint_interior_of_ne hT (List.getElem_mem _) (List.getElem_mem _)
        (getElem_ne_of_ne hnd hne))
    exact Set.disjoint_left.1 hdis hc hck
  · obtain ⟨c, hc⟩ := interior_triSet_nonempty (hT.1 _ (List.getElem_mem i.2))
    obtain ⟨k, hkA, hck⟩ :=
      mem_iUnion₂.1 (hS (interior_triSet_subset hP hT (List.getElem_mem _) hc))
    have hne : i ≠ k := fun h => hkA (h ▸ hiA)
    have hdis := disjoint_interior_triangle (hT.1 _ (List.getElem_mem k.2)).2.2.2
      (disjoint_interior_of_ne hT (List.getElem_mem _) (List.getElem_mem _)
        (getElem_ne_of_ne hnd hne))
    exact Set.disjoint_left.1 hdis hc hck

/-! ### The number of edges of the dual graph -/

/-- A side that is not a polygon edge is a side of two triangles at distinct positions. -/
theorem exists_two_positions (hP : P.Simple) (hT : P.Triangulates T) {e : Sym2 ℕ}
    (he : e ∈ sideList T) (hnb : e ∉ P.cycleEdges) :
    ∃ q : Fin T.length × Fin T.length,
      q.1 ≠ q.2 ∧ e ∈ triSides T[q.1.1] ∧ e ∈ triSides T[q.2.1] := by
  obtain ⟨x, y, rfl⟩ := exists_eq_mk e
  obtain ⟨t, ht, het⟩ := mem_sideList.1 he
  have hxy := ne_of_mem_triSides (hT.1 t ht) het
  obtain ⟨hx, hy⟩ := corners_of_mem_triSides het
  have hmid : lerp (P.vtx x) (P.vtx y) (1 / 2) ∉ P.boundary := by
    intro hb
    obtain ⟨k, hk, hk'⟩ := side_eq_cycleEdge_of_mem_boundary hP hT ht hx hy hxy (by norm_num)
      (by norm_num) hb
    exact hnb (Finset.mem_image.2 ⟨k, Finset.mem_range.2 hk, hk'.symm⟩)
  obtain ⟨u, hu, hut, hxu, hyu⟩ := exists_other_of_not_mem_boundary hP hT ht hx hy hxy hmid
  obtain ⟨k₁, hk₁, rfl⟩ := List.mem_iff_getElem.1 ht
  obtain ⟨k₂, hk₂, rfl⟩ := List.mem_iff_getElem.1 hu
  refine ⟨(⟨k₁, hk₁⟩, ⟨k₂, hk₂⟩), fun h => hut ?_, het, sym2_mem_triSides hxu hyu hxy⟩
  have h' : k₁ = k₂ := congrArg Fin.val h
  subst h'
  rfl

/-- No three distinct positions share a side. -/
theorem not_three_pos (hP : P.Simple) (hT : P.Triangulates T) {e : Sym2 ℕ}
    {a b c : Fin T.length} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : e ∈ triSides T[a.1]) (hb : e ∈ triSides T[b.1]) (hc : e ∈ triSides T[c.1]) : False := by
  have hnd := nodup_of_triangulates hT
  obtain ⟨x, y, rfl⟩ := exists_eq_mk e
  have hxy := ne_of_mem_triSides (hT.1 _ (List.getElem_mem a.2)) ha
  obtain ⟨xa, ya⟩ := corners_of_mem_triSides ha
  obtain ⟨xb, yb⟩ := corners_of_mem_triSides hb
  obtain ⟨xc, yc⟩ := corners_of_mem_triSides hc
  exact not_three hP hT (List.getElem_mem a.2) (List.getElem_mem b.2) (List.getElem_mem c.2)
    (getElem_ne_of_ne hnd hab) (getElem_ne_of_ne hnd hac) (getElem_ne_of_ne hnd hbc) hxy
    xa ya xb yb xc yc

/-- Two triangles at distinct positions share at most one side. -/
theorem not_two_shared_sides (hP : P.Simple) (hT : P.Triangulates T) {p q : Fin T.length}
    (hpq : p ≠ q) {e₁ e₂ : Sym2 ℕ} (h₁p : e₁ ∈ triSides T[p.1]) (h₁q : e₁ ∈ triSides T[q.1])
    (h₂p : e₂ ∈ triSides T[p.1]) (h₂q : e₂ ∈ triSides T[q.1]) (hne : e₁ ≠ e₂) : False := by
  have hnd := nodup_of_triangulates hT
  have hvp := hT.1 _ (List.getElem_mem p.2)
  obtain ⟨x₁, y₁, rfl⟩ := exists_eq_mk e₁
  obtain ⟨x₂, y₂, rfl⟩ := exists_eq_mk e₂
  have h1 := ne_of_mem_triSides hvp h₁p
  have h2 := ne_of_mem_triSides hvp h₂p
  obtain ⟨a1, b1⟩ := corners_of_mem_triSides h₁p
  obtain ⟨c1, d1⟩ := corners_of_mem_triSides h₁q
  obtain ⟨a2, b2⟩ := corners_of_mem_triSides h₂p
  obtain ⟨c2, d2⟩ := corners_of_mem_triSides h₂q
  have key : ∀ z, IsCorner T[p.1] z → IsCorner T[q.1] z → z ≠ x₁ → z ≠ y₁ → False :=
    fun z hzp hzq hz1 hz2 => not_three_corners hP hT (List.getElem_mem p.2)
      (List.getElem_mem q.2) (getElem_ne_of_ne hnd hpq) h1 (Ne.symm hz1) (Ne.symm hz2) a1 b1 hzp
      c1 d1 hzq
  by_cases hx : x₂ ≠ x₁ ∧ x₂ ≠ y₁
  · exact key x₂ a2 c2 hx.1 hx.2
  by_cases hy : y₂ ≠ x₁ ∧ y₂ ≠ y₁
  · exact key y₂ b2 d2 hy.1 hy.2
  apply hne
  rw [not_and_or, not_ne_iff, not_ne_iff] at hx hy
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · exact absurd (hx.trans hy.symm) h2
  · rw [hx, hy]
  · rw [hx, hy]; exact Sym2.eq_swap
  · exact absurd (hx.trans hy.symm) h2

theorem mem_triSides_congr {a b : Fin T.length} (h : a = b) {e : Sym2 ℕ}
    (he : e ∈ triSides T[b.1]) : e ∈ triSides T[a.1] := by
  subst h; exact he

/-- **The dual graph has exactly `n − 3` edges**, one for each internal diagonal. -/
theorem card_edgeSet_dualGraph (hP : P.Simple) (hT : P.Triangulates T) :
    Nat.card (dualGraph T).edgeSet = P.n - 3 := by
  classical
  rw [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card, ← card_interiorSides hP hT]
  set I := (sideList T).toFinset.filter (· ∉ P.cycleEdges) with hI
  have hex : ∀ e ∈ I, ∃ q : Fin T.length × Fin T.length,
      q.1 ≠ q.2 ∧ e ∈ triSides T[q.1.1] ∧ e ∈ triSides T[q.2.1] := by
    intro e he
    obtain ⟨he1, he2⟩ := Finset.mem_filter.1 he
    exact exists_two_positions hP hT (List.mem_toFinset.1 he1) he2
  choose f hf using hex
  symm
  refine Finset.card_bij (fun e he => s((f e he).1, (f e he).2)) ?_ ?_ ?_
  · intro e he
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
    exact ⟨(hf e he).1, e, (hf e he).2⟩
  · intro e₁ he₁ e₂ he₂ heq
    obtain ⟨hne1, h11, h12⟩ := hf e₁ he₁
    obtain ⟨-, h21, h22⟩ := hf e₂ he₂
    have h2' : e₂ ∈ triSides T[(f e₁ he₁).1.1] ∧ e₂ ∈ triSides T[(f e₁ he₁).2.1] := by
      rcases Sym2.eq_iff.1 heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact ⟨mem_triSides_congr ha h21, mem_triSides_congr hb h22⟩
      · exact ⟨mem_triSides_congr ha h22, mem_triSides_congr hb h21⟩
    by_contra hne
    exact not_two_shared_sides hP hT hne1 h11 h12 h2'.1 h2'.2 hne
  · intro b hb
    rw [SimpleGraph.mem_edgeFinset] at hb
    induction b using Sym2.ind with
    | h j₁ j₂ =>
    rw [SimpleGraph.mem_edgeSet] at hb
    obtain ⟨hne, e, h1, h2⟩ := hb
    have heS : e ∈ sideList T := mem_sideList.2 ⟨_, List.getElem_mem _, h1⟩
    have hnb : e ∉ P.cycleEdges := by
      intro hc
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hc
      have h1' : s(k, (k + 1) % P.n) ∈ triSides T[j₁.1] := h1
      have h2' : s(k, (k + 1) % P.n) ∈ triSides T[j₂.1] := h2
      obtain ⟨c1, c2⟩ := corners_of_mem_triSides h1'
      obtain ⟨d1, d2⟩ := corners_of_mem_triSides h2'
      exact not_two_cycleEdge hP hT (Finset.mem_range.1 hk) (List.getElem_mem j₁.2)
        (List.getElem_mem j₂.2) (getElem_ne_of_ne (nodup_of_triangulates hT) hne) c1 c2 d1 d2
    have heI : e ∈ I := Finset.mem_filter.2 ⟨List.mem_toFinset.2 heS, hnb⟩
    refine ⟨e, heI, ?_⟩
    obtain ⟨hq, hq1, hq2⟩ := hf e heI
    have hj1 : j₁ = (f e heI).1 ∨ j₁ = (f e heI).2 := by
      by_contra hc
      push_neg at hc
      exact not_three_pos hP hT hq (Ne.symm hc.1) (Ne.symm hc.2) hq1 hq2 h1
    have hj2 : j₂ = (f e heI).1 ∨ j₂ = (f e heI).2 := by
      by_contra hc
      push_neg at hc
      exact not_three_pos hP hT hq (Ne.symm hc.1) (Ne.symm hc.2) hq1 hq2 h2
    rcases hj1 with h | h <;> rcases hj2 with h' | h'
    · exact absurd (h.trans h'.symm) hne
    · rw [h, h']
    · rw [h, h']; exact Sym2.eq_swap
    · exact absurd (h.trans h'.symm) hne

/-- **The dual graph is a tree.** -/
theorem dualGraph_isTree (hP : P.Simple) (hT : P.Triangulates T) : (dualGraph T).IsTree := by
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨dualGraph_connected hP hT, ?_⟩
  rw [card_edgeSet_dualGraph hP hT, Nat.card_eq_fintype_card, Fintype.card_fin]
  have := hT.2.1
  have := hP.1
  omega

/-! ### The triangulated disk -/

/-- **Bundled: the output is a triangulated disk with boundary the input cycle.**  For a
simple polygon `P` and `P.Triangulates T`:

* the triangles cover exactly `P.filled`;
* every polygon edge `{i, (i + 1) mod n}` is a side of exactly one triangle, every other side of
  exactly two;
* the sides of multiplicity one (the boundary complex) are exactly the `n` edges of the input
  cycle, and their segments make up exactly `P.boundary`;
* `V = n` vertices (every index is used), `E = 2n − 3` distinct sides of which `n − 3` are
  internal diagonals, `F = n − 2` triangles, and `V − E + F = 1`;
* the triangle-adjacency graph is a tree. -/
theorem triangulates_disk (hP : P.Simple) (hT : P.Triangulates T) :
    {p | ∃ t ∈ T, p ∈ P.triSet t} = P.filled ∧
    (∀ k < P.n, (sideList T).count (P.cycleEdge k) = 1) ∧
    (∀ e ∈ sideList T, e ∉ P.cycleEdges → (sideList T).count e = 2) ∧
    (sideList T).toFinset.filter (fun e => (sideList T).count e = 1) = P.cycleEdges ∧
    {p | ∃ e ∈ sideList T, (sideList T).count e = 1 ∧ p ∈ sideSeg P e} = P.boundary ∧
    (cornerList T).toFinset = Finset.range P.n ∧
    (cornerList T).toFinset.card = P.n ∧
    (sideList T).toFinset.card = 2 * P.n - 3 ∧
    ((sideList T).toFinset.filter (· ∉ P.cycleEdges)).card = P.n - 3 ∧
    T.length = P.n - 2 ∧
    ((cornerList T).toFinset.card : ℤ) - ((sideList T).toFinset.card : ℤ) + (T.length : ℤ) = 1 ∧
    (dualGraph T).IsTree :=
  ⟨hT.2.2.1, fun _ hk => count_cycleEdge hP hT hk,
    fun _ he hnb => count_of_not_mem_cycleEdges hP hT he hnb, boundary_sides_eq hP hT,
    union_boundary_sides hP hT, usedVertices_eq hP hT, card_usedVertices hP hT,
    card_sides hP hT, card_interiorSides hP hT, by have := hT.2.1; omega,
    euler_characteristic hP hT, dualGraph_isTree hP hT⟩

end Hardening.Combinatorics

end

end Chazelle
