module

public import Chazelle.Hardening.Combinatorics.UsesAll
public import Chazelle.Existence.Diagonal

/-!
# Side incidences of a triangulation

Sides of output triangles are counted as *unordered index pairs* (`Sym2 ℕ`), with multiplicity
across triangle occurrences: `sideList T` lists the three sides of every triangle of `T`.

For a simple polygon `P` and `P.Triangulates T`:

* `count_cycleEdge`: every polygon edge `s(i, (i + 1) % n)` (`P.cycleEdge i`, `i < n`) occurs
  exactly once in `sideList T`;
* `count_of_not_mem_cycleEdges`: every other side occurring at all occurs exactly twice;
* `card_interiorSides`: there are exactly `n − 3` distinct sides that are not polygon edges
  (internal diagonals);
* `card_sides`: there are exactly `2n − 3` distinct sides.

## The local geometry

* `vertex_condition`: a polygon vertex lying in an output triangle is one of its corners (from
  `usesAllVertices_of_triangulates`, every vertex is a corner of some triangle, and conformity);
* `side_eq_cycleEdge_of_mem_boundary`: if a point of the open side `x y` of an output triangle
  lies on the polygon boundary, then `x y` is a polygon edge.  (An edge through such a point
  is either collinear with the side — then, as no vertex lies on the open side, the side is the
  edge — or crosses the line of the side, and then enters the open triangle, which avoids the
  boundary.)
* `exists_other_of_not_mem_boundary`: if the midpoint of a side is off the boundary, a second
  triangle has that side (points just across the side are filled, hence covered by other
  triangles, and conformity at the midpoint forces both endpoints to be corners);
* `not_three`: no three triangles share a side (two of them would lie on the same side of it);
* `not_two_cycleEdge`: no two triangles share a polygon edge (its midpoint would be interior);
* `exists_cycleEdge_side`: every polygon edge is a side of some triangle (its midpoint lies on a
  side of a triangle containing it, which is then that edge).
-/

namespace Chazelle

@[expose] public section

namespace Polygon

/-- Edge `i` of the polygon as an unordered index pair `{i, (i + 1) mod n}`. -/
def cycleEdge (P : Polygon) (i : ℕ) : Sym2 ℕ := s(i, (i + 1) % P.n)

/-- The `n` edges of the boundary cycle, as unordered index pairs. -/
def cycleEdges (P : Polygon) : Finset (Sym2 ℕ) := (Finset.range P.n).image P.cycleEdge

end Polygon

namespace Hardening.Combinatorics

open Set Filter Topology
open Chazelle.Geometry
open Chazelle.Jordan (interior_filled isOpen_filled_sdiff_boundary lerp_ne_left lerp_ne_right
  simple_vtx_succ_ne simple_vtx_inj simple_vtx_ne succIdx_lt simple_openEdge_ne_vtx
  simple_openEdge_not_mem_other)
open Chazelle.Existence (vtx_mem_boundary edge_subset_boundary eq_endpoint_of_vtx_mem_edge
  lerp_mem_segment_lerp lerp_lerp)

/-! ### Sides -/

/-- The three sides of an index triangle, as unordered index pairs. -/
def triSides (t : Polygon.Triangle) : List (Sym2 ℕ) :=
  [s(t.1, t.2.1), s(t.2.1, t.2.2), s(t.2.2, t.1)]

/-- All sides of the triangles of `T`, with multiplicity. -/
def sideList (T : List Polygon.Triangle) : List (Sym2 ℕ) := T.flatMap triSides

/-- `i` is a corner index of the triangle `t`. -/
def IsCorner (t : Polygon.Triangle) (i : ℕ) : Prop := i = t.1 ∨ i = t.2.1 ∨ i = t.2.2

theorem exists_eq_mk (e : Sym2 ℕ) : ∃ x y, e = s(x, y) := by
  induction e using Sym2.ind with
  | h x y => exact ⟨x, y, rfl⟩

theorem corners_of_mem_triSides {t : Polygon.Triangle} {x y : ℕ} (h : s(x, y) ∈ triSides t) :
    IsCorner t x ∧ IsCorner t y := by
  simp only [triSides, List.mem_cons, List.mem_nil_iff, or_false, Sym2.eq_iff] at h
  unfold IsCorner
  tauto

theorem sym2_mem_triSides {t : Polygon.Triangle} {x y : ℕ} (hx : IsCorner t x)
    (hy : IsCorner t y) (hxy : x ≠ y) : s(x, y) ∈ triSides t := by
  unfold IsCorner at hx hy
  simp only [triSides, List.mem_cons, List.mem_nil_iff, or_false, Sym2.eq_iff]
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> simp_all

theorem ne_of_mem_triSides {P : Polygon} {t : Polygon.Triangle} (hv : P.validTriangle t)
    {x y : ℕ} (h : s(x, y) ∈ triSides t) : x ≠ y := by
  obtain ⟨h1, h2, h3⟩ := index_ne_of_validTriangle hv
  simp only [triSides, List.mem_cons, List.mem_nil_iff, or_false, Sym2.eq_iff] at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    omega

theorem nodup_triSides {P : Polygon} {t : Polygon.Triangle} (hv : P.validTriangle t) :
    (triSides t).Nodup := by
  obtain ⟨h1, h2, h3⟩ := index_ne_of_validTriangle hv
  simp only [triSides, List.nodup_cons, List.mem_cons, List.mem_nil_iff, or_false,
    Sym2.eq_iff, not_or, not_and, List.not_mem_nil, not_false_eq_true, List.nodup_nil, and_true]
  omega

theorem count_triSides {P : Polygon} {t : Polygon.Triangle} (hv : P.validTriangle t)
    (e : Sym2 ℕ) : (triSides t).count e = if e ∈ triSides t then 1 else 0 := by
  split_ifs with h
  · exact le_antisymm (List.nodup_iff_count_le_one.1 (nodup_triSides hv) e)
      (List.count_pos_iff.2 h)
  · exact List.count_eq_zero.2 h

/-- The multiplicity of a side is the number of triangles having it. -/
theorem count_sideList {P : Polygon} {T : List Polygon.Triangle}
    (hv : ∀ t ∈ T, P.validTriangle t) (e : Sym2 ℕ) :
    (sideList T).count e = T.countP (fun t => decide (e ∈ triSides t)) := by
  induction T with
  | nil => simp [sideList]
  | cons t T ih =>
    have hsl : sideList (t :: T) = triSides t ++ sideList T := by simp [sideList]
    rw [hsl, List.count_append, ih (fun u hu => hv u (List.mem_cons_of_mem _ hu)),
      List.countP_cons, count_triSides (hv t (List.mem_cons_self ..)) e]
    split_ifs <;> simp_all <;> omega

theorem length_sideList (T : List Polygon.Triangle) : (sideList T).length = 3 * T.length := by
  induction T with
  | nil => simp [sideList]
  | cons t T ih =>
    have hsl : sideList (t :: T) = triSides t ++ sideList T := by simp [sideList]
    rw [hsl, List.length_append, ih]
    simp [triSides]
    ring

theorem mem_sideList {T : List Polygon.Triangle} {e : Sym2 ℕ} :
    e ∈ sideList T ↔ ∃ t ∈ T, e ∈ triSides t := by
  simp [sideList, List.mem_flatMap]

/-! ### Corners -/

variable {P : Polygon} {T : List Polygon.Triangle}

theorem corner_lt {t : Polygon.Triangle} (hv : P.validTriangle t) {x : ℕ} (hx : IsCorner t x) :
    x < P.n := by
  rcases hx with rfl | rfl | rfl
  · exact hv.1
  · exact hv.2.1
  · exact hv.2.2.1

theorem vtx_mem_triVertices {t : Polygon.Triangle} {x : ℕ} (hx : IsCorner t x) :
    P.vtx x ∈ P.triVertices t := by
  rcases hx with rfl | rfl | rfl <;> simp [Polygon.triVertices]

theorem corner_of_vtx_mem (hP : P.Simple) {t : Polygon.Triangle} (hv : P.validTriangle t)
    {x : ℕ} (hx : x < P.n) (h : P.vtx x ∈ P.triVertices t) : IsCorner t x := by
  simp only [Polygon.triVertices, Set.mem_insert_iff, Set.mem_singleton_iff] at h
  rcases h with h | h | h
  · exact Or.inl (simple_vtx_inj hP hx hv.1 h)
  · exact Or.inr (Or.inl (simple_vtx_inj hP hx hv.2.1 h))
  · exact Or.inr (Or.inr (simple_vtx_inj hP hx hv.2.2.1 h))

/-- Two distinct corners of a valid triangle can be listed first. -/
theorem exists_third (hP : P.Simple) {t : Polygon.Triangle} (hv : P.validTriangle t) {x y : ℕ}
    (hx : IsCorner t x) (hy : IsCorner t y) (hxy : x ≠ y) :
    ∃ c, P.triVertices t = {P.vtx x, P.vtx y, c} ∧ det (P.vtx x) (P.vtx y) c ≠ 0 := by
  obtain ⟨c, hc, hdc⟩ := exists_third_vertex (vtx_mem_triVertices (P := P) hx)
    (vtx_mem_triVertices (P := P) hy)
    (simple_vtx_ne hP (corner_lt hv hx) (corner_lt hv hy) hxy)
  exact ⟨c, hc, hdc hv.2.2.2⟩

theorem triSet_eq_of_triVertices {t : Polygon.Triangle} {a b c : Point}
    (h : P.triVertices t = {a, b, c}) : P.triSet t = convexHull ℝ ({a, b, c} : Set Point) := by
  show convexHull ℝ (P.triVertices t) = _
  rw [h]

theorem ptOf_inj {t u : Polygon.Triangle} (hP : P.Simple) (ht : P.validTriangle t)
    (hu : P.validTriangle u) (h : ptOf P t = ptOf P u) : t = u := by
  simp only [ptOf, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3⟩ := h
  exact Prod.ext (simple_vtx_inj hP ht.1 hu.1 h1)
    (Prod.ext (simple_vtx_inj hP ht.2.1 hu.2.1 h2) (simple_vtx_inj hP ht.2.2.1 hu.2.2.1 h3))

/-! ### Elementary consequences of `Triangulates` -/

theorem nodup_of_triangulates (hT : P.Triangulates T) : T.Nodup :=
  (ptTriangulates_of_triangulates hT).nodup.of_map _

theorem interior_triSet_subset (hP : P.Simple) (hT : P.Triangulates T) {t : Polygon.Triangle}
    (ht : t ∈ T) : interior (P.triSet t) ⊆ P.filled \ P.boundary := by
  have := (ptTriangulates_of_triangulates hT).interior_subset hP (List.mem_map.2 ⟨t, ht, rfl⟩)
  rwa [ptSet_ptOf] at this

theorem triSet_subset_filled (hT : P.Triangulates T) {t : Polygon.Triangle} (ht : t ∈ T) :
    P.triSet t ⊆ P.filled :=
  fun x hx => hT.2.2.1 ▸ ⟨t, ht, hx⟩

theorem disjoint_interior_of_ne (hT : P.Triangulates T) {t u : Polygon.Triangle} (ht : t ∈ T)
    (hu : u ∈ T) (htu : t ≠ u) : Disjoint (interior (P.triSet t)) (interior (P.triSet u)) :=
  pairwise_rel_of_ne (fun _ _ h => h.symm) hT.2.2.2.1 ht hu htu

theorem conforming_of_ne (hT : P.Triangulates T) {t u : Polygon.Triangle} (ht : t ∈ T)
    (hu : u ∈ T) (htu : t ≠ u) :
    P.triSet t ∩ P.triSet u = convexHull ℝ (P.triVertices t ∩ P.triVertices u) :=
  pairwise_rel_of_ne (fun _ _ h => by rw [Set.inter_comm, h, Set.inter_comm]) hT.2.2.2.2 ht hu
    htu

/-- **Vertex condition.**  A polygon vertex lying in an output triangle is a corner of it. -/
theorem vertex_condition (hP : P.Simple) (hT : P.Triangulates T) {k : ℕ} (hk : k < P.n)
    {t : Polygon.Triangle} (ht : t ∈ T) (h : P.vtx k ∈ P.triSet t) :
    P.vtx k ∈ P.triVertices t := by
  obtain ⟨w, hw, hkw⟩ := usesAllVertices_of_triangulates hP hT k hk
  exact (ptTriangulates_of_triangulates hT).mem_ptVerts_of_mem (List.mem_map.2 ⟨w, hw, rfl⟩)
    (List.mem_map.2 ⟨t, ht, rfl⟩) (vtx_mem_triVertices (P := P) hkw) h

/-! ### A side through the boundary is a polygon edge -/

/-- **A side meeting the boundary in its relative interior is a polygon edge.** -/
theorem side_eq_cycleEdge_of_mem_boundary (hP : P.Simple) (hT : P.Triangulates T)
    {t : Polygon.Triangle} (ht : t ∈ T) {x y : ℕ} (hx : IsCorner t x) (hy : IsCorner t y)
    (hxy : x ≠ y) {τ : ℝ} (h0 : 0 < τ) (h1 : τ < 1)
    (hm : lerp (P.vtx x) (P.vtx y) τ ∈ P.boundary) :
    ∃ k < P.n, s(x, y) = P.cycleEdge k := by
  have hv := hT.1 t ht
  have hxn := corner_lt hv hx
  have hyn := corner_lt hv hy
  have hAB : P.vtx x ≠ P.vtx y := simple_vtx_ne hP hxn hyn hxy
  obtain ⟨c, hc, hdet⟩ := exists_third hP hv hx hy hxy
  have htri := triSet_eq_of_triVertices hc
  -- the open triangle misses the boundary
  have hint : ∀ z ∈ interior (convexHull ℝ ({P.vtx x, P.vtx y, c} : Set Point)),
      z ∉ P.boundary := by
    intro z hz hzb
    rw [← htri] at hz
    exact (interior_triSet_subset hP hT ht hz).2 hzb
  -- no vertex lies on the open side
  have hvert : ∀ w < P.n, ∀ σ : ℝ, 0 < σ → σ < 1 →
      P.vtx w ≠ lerp (P.vtx x) (P.vtx y) σ := by
    intro w hw σ hσ0 hσ1 heq
    have hmem : P.vtx w ∈ P.triSet t := by
      rw [htri, heq]
      exact segment_subset_triangle_left _ _ _ (lerp_mem_segment _ _ hσ0.le hσ1.le)
    have hV := vertex_condition hP hT hw ht hmem
    rw [hc] at hV
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hV
    rcases hV with h | h | h
    · exact lerp_ne_left hAB hσ0 (heq.symm.trans h)
    · exact lerp_ne_right hAB hσ1 (heq.symm.trans h)
    · apply hdet; rw [← h, heq]; exact det_lerp_self _ _ _
  obtain ⟨k, hk, hmk⟩ := hm
  have hk1 := succIdx_lt P hk
  obtain ⟨l, hl0, hl1, hml⟩ := mem_segment_iff_lerp.1 hmk
  have hdm : (1 - l) * det (P.vtx x) (P.vtx y) (P.vtx k) +
      l * det (P.vtx x) (P.vtx y) (P.vtx ((k + 1) % P.n)) = 0 := by
    rw [← det_lerp, ← hml, det_lerp_self]
  by_cases hcol : det (P.vtx x) (P.vtx y) (P.vtx k) = 0 ∧
      det (P.vtx x) (P.vtx y) (P.vtx ((k + 1) % P.n)) = 0
  · -- collinear: the side is the edge
    obtain ⟨σ, hσ⟩ := exists_lerp_of_det_eq_zero hAB hcol.1
    obtain ⟨ρ, hρ⟩ := exists_lerp_of_det_eq_zero hAB hcol.2
    have hσ' : σ ≤ 0 ∨ 1 ≤ σ := by
      by_contra hcon; push_neg at hcon; exact hvert k hk σ hcon.1 hcon.2 hσ
    have hρ' : ρ ≤ 0 ∨ 1 ≤ ρ := by
      by_contra hcon; push_neg at hcon; exact hvert _ hk1 ρ hcon.1 hcon.2 hρ
    have hτ : τ = (1 - l) * σ + l * ρ := by
      apply lerp_injective hAB
      rw [← lerp_lerp, ← hσ, ← hρ]
      exact hml
    have hcases : (σ ≤ 0 ∧ 1 ≤ ρ) ∨ (ρ ≤ 0 ∧ 1 ≤ σ) := by
      rcases hσ' with hσ' | hσ' <;> rcases hρ' with hρ' | hρ'
      · exfalso; nlinarith
      · exact Or.inl ⟨hσ', hρ'⟩
      · exact Or.inr ⟨hρ', hσ'⟩
      · exfalso; nlinarith
    have hAe : P.vtx x ∈ P.edge k := by
      show P.vtx x ∈ Chazelle.segment (P.vtx k) (P.vtx ((k + 1) % P.n))
      rw [hσ, hρ]
      rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have := lerp_mem_segment_lerp (P.vtx x) (P.vtx y) h1 (by linarith : (0 : ℝ) ≤ ρ)
        rwa [lerp_zero] at this
      · have := lerp_mem_segment_lerp (P.vtx x) (P.vtx y) h1 (by linarith : (0 : ℝ) ≤ σ)
        rw [lerp_zero] at this
        rwa [Chazelle.Geometry.segment_comm]
    have hBe : P.vtx y ∈ P.edge k := by
      show P.vtx y ∈ Chazelle.segment (P.vtx k) (P.vtx ((k + 1) % P.n))
      rw [hσ, hρ]
      rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have := lerp_mem_segment_lerp (P.vtx x) (P.vtx y) (by linarith : σ ≤ 1) h2
        rwa [lerp_one] at this
      · have := lerp_mem_segment_lerp (P.vtx x) (P.vtx y) (by linarith : ρ ≤ 1) h2
        rw [lerp_one] at this
        rwa [Chazelle.Geometry.segment_comm]
    have hA := eq_endpoint_of_vtx_mem_edge hP hxn hk hAe
    have hB := eq_endpoint_of_vtx_mem_edge hP hyn hk hBe
    refine ⟨k, hk, ?_⟩
    unfold Polygon.cycleEdge
    rcases hA with hA | hA <;> rcases hB with hB | hB
    · exact absurd (hA.trans hB.symm) hAB
    · rw [simple_vtx_inj hP hxn hk hA, simple_vtx_inj hP hyn hk1 hB]
    · rw [simple_vtx_inj hP hxn hk1 hA, simple_vtx_inj hP hyn hk hB]; exact Sym2.eq_swap
    · exact absurd (hA.trans hB.symm) hAB
  · exfalso
    -- an endpoint of the edge strictly on the side of `c` gives an edge point in the open triangle
    have hside : ∀ e ∈ Chazelle.segment (P.vtx k) (P.vtx ((k + 1) % P.n)),
        0 < det (P.vtx x) (P.vtx y) e * det (P.vtx x) (P.vtx y) c → False := by
      intro e he hpos
      have hb3 : 0 < bary₃ (P.vtx x) (P.vtx y) c e := div_pos_iff.2 (mul_pos_iff.1 hpos)
      obtain ⟨b1, b2, b3⟩ := bary_lerp_side hdet τ
      have ev := eventually_lerp_mem_interior hdet (by rw [b1]; linarith) (by rw [b2]; exact h0)
        b3 hb3
      obtain ⟨ε, hε, hε01⟩ := (ev.and (Ioo_mem_nhdsGT one_pos)).exists
      have hmem : lerp (lerp (P.vtx x) (P.vtx y) τ) e ε ∈ P.edge k :=
        segment_subset_of_convex (segment_convex _ _) hmk he
          (lerp_mem_segment _ _ hε01.1.le hε01.2.le)
      exact hint _ hε ⟨k, hk, hmem⟩
    have hdc : det (P.vtx x) (P.vtx y) c ≠ 0 := hdet
    by_cases hdp : det (P.vtx x) (P.vtx y) (P.vtx k) = 0
    · have hdq : det (P.vtx x) (P.vtx y) (P.vtx ((k + 1) % P.n)) ≠ 0 :=
        fun h => hcol ⟨hdp, h⟩
      rw [hdp, mul_zero, zero_add] at hdm
      have hl : l = 0 := (mul_eq_zero.1 hdm).resolve_right hdq
      rw [hl, lerp_zero] at hml
      exact hvert k hk τ h0 h1 hml.symm
    by_cases hdq : det (P.vtx x) (P.vtx y) (P.vtx ((k + 1) % P.n)) = 0
    · rw [hdq, mul_zero, add_zero] at hdm
      have hl : l = 1 := by
        have := (mul_eq_zero.1 hdm).resolve_right hdp
        linarith
      rw [hl, lerp_one] at hml
      exact hvert _ hk1 τ h0 h1 hml.symm
    have hl0' : 0 < l := by
      rcases hl0.lt_or_eq with h | h
      · exact h
      · rw [← h] at hdm; simp at hdm; exact absurd hdm hdp
    have hneg : det (P.vtx x) (P.vtx y) (P.vtx k) *
        det (P.vtx x) (P.vtx y) (P.vtx ((k + 1) % P.n)) < 0 := by
      have e : (1 - l) * (det (P.vtx x) (P.vtx y) (P.vtx k) *
          det (P.vtx x) (P.vtx y) (P.vtx ((k + 1) % P.n))) =
          -(l * det (P.vtx x) (P.vtx y) (P.vtx ((k + 1) % P.n)) ^ 2) := by
        linear_combination det (P.vtx x) (P.vtx y) (P.vtx ((k + 1) % P.n)) * hdm
      have hsq : 0 < l * det (P.vtx x) (P.vtx y) (P.vtx ((k + 1) % P.n)) ^ 2 :=
        mul_pos hl0' (lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hdq)))
      by_contra hc'
      push_neg at hc'
      have := mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - l) hc'
      linarith
    by_cases hpc : 0 < det (P.vtx x) (P.vtx y) (P.vtx k) * det (P.vtx x) (P.vtx y) c
    · exact hside _ (Chazelle.Geometry.left_mem_segment _ _) hpc
    · apply hside _ (Chazelle.Geometry.right_mem_segment _ _)
      have hpc' : det (P.vtx x) (P.vtx y) (P.vtx k) * det (P.vtx x) (P.vtx y) c < 0 :=
        lt_of_le_of_ne (not_lt.1 hpc) (mul_ne_zero hdp hdc)
      have hprod := mul_pos_of_neg_of_neg hneg hpc'
      by_contra hh
      push_neg at hh
      have e2 : det (P.vtx x) (P.vtx y) (P.vtx k) *
          det (P.vtx x) (P.vtx y) (P.vtx ((k + 1) % P.n)) *
          (det (P.vtx x) (P.vtx y) (P.vtx k) * det (P.vtx x) (P.vtx y) c) =
          det (P.vtx x) (P.vtx y) (P.vtx k) ^ 2 *
          (det (P.vtx x) (P.vtx y) (P.vtx ((k + 1) % P.n)) * det (P.vtx x) (P.vtx y) c) := by
        ring
      have := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (det (P.vtx x) (P.vtx y) (P.vtx k))) hh
      linarith

/-! ### A side off the boundary is shared -/

/-- **A side whose midpoint is off the boundary is a side of a second triangle.** -/
theorem exists_other_of_not_mem_boundary (hP : P.Simple) (hT : P.Triangulates T)
    {t : Polygon.Triangle} (ht : t ∈ T) {x y : ℕ} (hx : IsCorner t x) (hy : IsCorner t y)
    (hxy : x ≠ y) (hm : lerp (P.vtx x) (P.vtx y) (1 / 2) ∉ P.boundary) :
    ∃ u ∈ T, u ≠ t ∧ IsCorner u x ∧ IsCorner u y := by
  have hv := hT.1 t ht
  obtain ⟨c, hc, hdet⟩ := exists_third hP hv hx hy hxy
  have htri := triSet_eq_of_triVertices hc
  obtain ⟨b1, b2, b3⟩ := bary_lerp_side hdet (1 / 2)
  have hmt : lerp (P.vtx x) (P.vtx y) (1 / 2) ∈ P.triSet t := by
    rw [htri]
    exact segment_subset_triangle_left _ _ _ (lerp_mem_segment _ _ (by norm_num) (by norm_num))
  have hmF : lerp (P.vtx x) (P.vtx y) (1 / 2) ∈ P.filled := triSet_subset_filled hT ht hmt
  have hO : IsOpen (P.filled \ P.boundary) := isOpen_filled_sdiff_boundary hP
  -- points just across the side
  have hzt : Tendsto (fun ε : ℝ => lerp (lerp (P.vtx x) (P.vtx y) (1 / 2)) c (-ε)) (𝓝[>] 0)
      (𝓝 (lerp (P.vtx x) (P.vtx y) (1 / 2))) := by
    have hcz : Continuous (fun ε : ℝ => lerp (lerp (P.vtx x) (P.vtx y) (1 / 2)) c (-ε)) :=
      (continuous_lerp _ c).comp continuous_neg
    have := hcz.tendsto 0
    simp only [neg_zero, lerp_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  set V : Set Point := ⋃ u ∈ {u | u ∈ T ∧ u ≠ t}, P.triSet u with hV
  have hVc : IsClosed V :=
    (T.finite_toSet.subset fun u hu => hu.1).isClosed_biUnion fun u _ => isClosed_triangle _ _ _
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), lerp (lerp (P.vtx x) (P.vtx y) (1 / 2)) c (-ε) ∈ V := by
    have h1 := hzt.eventually (hO.mem_nhds ⟨hmF, hm⟩)
    filter_upwards [h1, self_mem_nhdsWithin] with ε hε hεpos
    have hzF := hε.1
    rw [← hT.2.2.1] at hzF
    obtain ⟨u, hu, hzu⟩ := hzF
    have hut : u ≠ t := by
      rintro rfl
      rw [htri, mem_triangle_iff_bary hdet] at hzu
      have h3 := hzu.2.2
      rw [bary₃_lerp, b3, bary₃_vertex_right hdet] at h3
      have : (0 : ℝ) < ε := hεpos
      linarith
    exact mem_iUnion₂.2 ⟨u, ⟨hu, hut⟩, hzu⟩
  have hmV := hVc.closure_subset (mem_closure_of_tendsto hzt hev)
  obtain ⟨u, ⟨hu, hut⟩, hmu⟩ := mem_iUnion₂.1 hmV
  have hmI : lerp (P.vtx x) (P.vtx y) (1 / 2) ∈
      convexHull ℝ (P.triVertices t ∩ P.triVertices u) := by
    rw [← conforming_of_ne hT ht hu hut.symm]; exact ⟨hmt, hmu⟩
  rw [hc] at hmI
  have hA := mem_of_bary₁_pos hdet Set.inter_subset_left hmI (by rw [b1]; norm_num)
  have hB := mem_of_bary₂_pos hdet Set.inter_subset_left hmI (by rw [b2]; norm_num)
  exact ⟨u, hu, hut, corner_of_vtx_mem hP (hT.1 u hu) (corner_lt hv hx) hA.2,
    corner_of_vtx_mem hP (hT.1 u hu) (corner_lt hv hy) hB.2⟩

/-! ### No three triangles share a side, no two share a polygon edge -/

/-- **No three triangles share a side.** -/
theorem not_three (hP : P.Simple) (hT : P.Triangulates T) {t u w : Polygon.Triangle}
    (ht : t ∈ T) (hu : u ∈ T) (hw : w ∈ T) (htu : t ≠ u) (htw : t ≠ w) (huw : u ≠ w)
    {x y : ℕ} (hxy : x ≠ y) (hxt : IsCorner t x) (hyt : IsCorner t y) (hxu : IsCorner u x)
    (hyu : IsCorner u y) (hxw : IsCorner w x) (hyw : IsCorner w y) : False := by
  obtain ⟨c, hc, hdc⟩ := exists_third hP (hT.1 t ht) hxt hyt hxy
  obtain ⟨d, hd, hdd⟩ := exists_third hP (hT.1 u hu) hxu hyu hxy
  obtain ⟨g, hg, hdg⟩ := exists_third hP (hT.1 w hw) hxw hyw hxy
  have h1 := disjoint_interior_of_ne hT ht hu htu
  have h2 := disjoint_interior_of_ne hT ht hw htw
  have h3 := disjoint_interior_of_ne hT hu hw huw
  rw [triSet_eq_of_triVertices hc, triSet_eq_of_triVertices hd] at h1
  rw [triSet_eq_of_triVertices hc, triSet_eq_of_triVertices hg] at h2
  rw [triSet_eq_of_triVertices hd, triSet_eq_of_triVertices hg] at h3
  have e1 := det_mul_det_neg_of_disjoint hdc hdd h1
  have e2 := det_mul_det_neg_of_disjoint hdc hdg h2
  have e3 := det_mul_det_neg_of_disjoint hdd hdg h3
  have hp := mul_pos_of_neg_of_neg e1 e2
  have hsq : 0 ≤ det (P.vtx x) (P.vtx y) c ^ 2 := sq_nonneg _
  have := mul_nonpos_of_nonneg_of_nonpos hsq e3.le
  nlinarith

/-- **Two triangles do not share three corners.** -/
theorem not_three_corners (hP : P.Simple) (hT : P.Triangulates T) {t u : Polygon.Triangle}
    (ht : t ∈ T) (hu : u ∈ T) (htu : t ≠ u) {x y z : ℕ} (hxy : x ≠ y) (hxz : x ≠ z)
    (hyz : y ≠ z) (hxt : IsCorner t x) (hyt : IsCorner t y) (hzt : IsCorner t z)
    (hxu : IsCorner u x) (hyu : IsCorner u y) (hzu : IsCorner u z) : False := by
  have hv := hT.1 t ht
  obtain ⟨c, hc, -⟩ := exists_third hP hv hxt hyt hxy
  have hz := vtx_mem_triVertices (P := P) hzt
  rw [hc] at hz
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
  have hzc : P.vtx z = c := by
    rcases hz with h | h | h
    · exact absurd (simple_vtx_inj hP (corner_lt hv hzt) (corner_lt hv hxt) h) (Ne.symm hxz)
    · exact absurd (simple_vtx_inj hP (corner_lt hv hzt) (corner_lt hv hyt) h) (Ne.symm hyz)
    · exact h
  have hsub : P.triVertices t ⊆ P.triVertices u := by
    rw [hc, ← hzc]
    intro p hp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl
    · exact vtx_mem_triVertices hxu
    · exact vtx_mem_triVertices hyu
    · exact vtx_mem_triVertices hzu
  obtain ⟨p, hp⟩ := interior_triSet_nonempty hv
  have hdis := disjoint_interior_triangle (hT.1 u hu).2.2.2 (disjoint_interior_of_ne hT ht hu htu)
  exact Set.disjoint_left.1 hdis hp (convexHull_mono hsub (interior_subset hp))

/-- **No two triangles share a polygon edge.** -/
theorem not_two_cycleEdge (hP : P.Simple) (hT : P.Triangulates T) {k : ℕ} (hk : k < P.n)
    {t u : Polygon.Triangle} (ht : t ∈ T) (hu : u ∈ T) (htu : t ≠ u)
    (h1t : IsCorner t k) (h2t : IsCorner t ((k + 1) % P.n))
    (h1u : IsCorner u k) (h2u : IsCorner u ((k + 1) % P.n)) : False := by
  have hpt := ptTriangulates_of_triangulates hT
  have hne : ptOf P t ≠ ptOf P u := fun h => htu (ptOf_inj hP (hT.1 t ht) (hT.1 u hu) h)
  have hab := simple_vtx_succ_ne hP hk
  have hI := chord_mem_interior hpt (List.mem_map.2 ⟨t, ht, rfl⟩) (List.mem_map.2 ⟨u, hu, rfl⟩)
    hne hab (vtx_mem_triVertices h1t) (vtx_mem_triVertices h2t) (vtx_mem_triVertices h1u)
    (vtx_mem_triVertices h2u) (p := lerp (P.vtx k) (P.vtx ((k + 1) % P.n)) (1 / 2))
    (lerp_mem_segment _ _ (by norm_num) (by norm_num)) (lerp_ne_left hab (by norm_num))
    (lerp_ne_right hab (by norm_num))
  rw [interior_filled hP] at hI
  exact hI.2 (edge_subset_boundary P hk (lerp_mem_segment _ _ (by norm_num) (by norm_num)))

/-- **Every polygon edge is a side of some triangle.** -/
theorem exists_cycleEdge_side (hP : P.Simple) (hT : P.Triangulates T) {k : ℕ} (hk : k < P.n) :
    ∃ t ∈ T, IsCorner t k ∧ IsCorner t ((k + 1) % P.n) := by
  have hmo : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hmb : lerp (P.vtx k) (P.vtx ((k + 1) % P.n)) (1 / 2) ∈ P.boundary :=
    edge_subset_boundary P hk (lerp_mem_segment _ _ (by norm_num) (by norm_num))
  obtain ⟨t, ht, hmt⟩ : lerp (P.vtx k) (P.vtx ((k + 1) % P.n)) (1 / 2) ∈
      {p | ∃ t ∈ T, p ∈ P.triSet t} := by
    rw [hT.2.2.1]; exact Or.inl hmb
  have hnint : lerp (P.vtx k) (P.vtx ((k + 1) % P.n)) (1 / 2) ∉ interior (P.triSet t) :=
    fun h => (interior_triSet_subset hP hT ht h).2 hmb
  have hv := hT.1 t ht
  obtain ⟨i1, i2, i3⟩ := index_ne_of_validTriangle hv
  have key : ∀ a b, IsCorner t a → IsCorner t b → a ≠ b →
      lerp (P.vtx k) (P.vtx ((k + 1) % P.n)) (1 / 2) ∈ Chazelle.segment (P.vtx a) (P.vtx b) →
      IsCorner t k ∧ IsCorner t ((k + 1) % P.n) := by
    intro a b ha hb hab hs
    obtain ⟨τ, h0, h1, hτ⟩ := exists_lerp_of_mem_segment hs
      (simple_openEdge_ne_vtx hP hk hmo (corner_lt hv ha))
      (simple_openEdge_ne_vtx hP hk hmo (corner_lt hv hb))
    obtain ⟨k', hk', he⟩ := side_eq_cycleEdge_of_mem_boundary hP hT ht ha hb hab h0 h1
      (hτ ▸ hmb)
    have hmk' : lerp (P.vtx k) (P.vtx ((k + 1) % P.n)) (1 / 2) ∈ P.edge k' := by
      unfold Polygon.cycleEdge at he
      rcases Sym2.eq_iff.1 he with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
      · show _ ∈ Chazelle.segment _ _
        rw [← h2', ← h1']; exact hs
      · show _ ∈ Chazelle.segment _ _
        rw [← h1', ← h2', Chazelle.Geometry.segment_comm]; exact hs
    have hkk : k' = k := by
      by_contra hne
      exact simple_openEdge_not_mem_other hP hk hmo hk' hne hmk'
    rw [hkk] at he
    unfold Polygon.cycleEdge at he
    rcases Sym2.eq_iff.1 he with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
    · exact ⟨h1' ▸ ha, h2' ▸ hb⟩
    · exact ⟨h2' ▸ hb, h1' ▸ ha⟩
  have c1 : IsCorner t t.1 := Or.inl rfl
  have c2 : IsCorner t t.2.1 := Or.inr (Or.inl rfl)
  have c3 : IsCorner t t.2.2 := Or.inr (Or.inr rfl)
  refine ⟨t, ht, ?_⟩
  rcases mem_edge_of_not_mem_interior hv.2.2.2 hmt hnint with hs | hs | hs
  · exact key _ _ c1 c2 i1 hs
  · exact key _ _ c2 c3 i2 hs
  · exact key _ _ c1 c3 i3 hs

end Hardening.Combinatorics

end

end Chazelle
