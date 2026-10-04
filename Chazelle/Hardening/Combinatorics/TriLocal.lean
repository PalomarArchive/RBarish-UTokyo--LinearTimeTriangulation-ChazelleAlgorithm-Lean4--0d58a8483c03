module

public import Chazelle.Geometry.Triangle

/-!
# Two triangles sharing a side

Elementary convex geometry of nondegenerate triangles `convexHull ℝ {a, b, c}`, used by the
combinatorial analysis of `Polygon.Triangulates`:

* `eventually_lerp_mem_interior`: from a point `m` of the open side `a b`, a short step towards a
  point on the side of `c` enters the open triangle;
* `det_mul_det_neg_of_disjoint`: two nondegenerate triangles `a b c` and `a b d` with a common
  side and disjoint interiors lie on opposite sides of the line `a b`;
* `lerp_mem_interior_union`: then every point of the open common side is an interior point of the
  union of the two triangles;
* `mem_of_mem_convexHull_of_subset`: a vertex of a nondegenerate triangle lying in the convex
  hull of some of its vertices is one of them (vertices are extreme points);
* `exists_third_vertex`: two distinct vertices of a triangle can be put first;
* `disjoint_interior_triangle`: a triangle with interior disjoint from that of another meets the
  other closed triangle in no interior point;
* `convexHull_subsingleton`: the convex hull of a subsingleton is itself.
-/

namespace Chazelle.Hardening.Combinatorics

@[expose] public section

open Set Filter Topology
open Chazelle.Geometry

/-- The convex hull of a subsingleton is the set itself. -/
theorem convexHull_subsingleton {S : Set Point} (hS : S.Subsingleton) : convexHull ℝ S = S := by
  rcases hS.eq_empty_or_singleton with rfl | ⟨x, rfl⟩
  · exact convexHull_empty
  · exact convexHull_singleton x

/-- **Stepping into a triangle from the open side `a b`.**  If `m` lies on the open side `a b` of
the nondegenerate triangle `a b c` and `x` lies strictly on the side of `c`, then for all small
`ε > 0` the point `lerp m x ε` is interior to the triangle. -/
theorem eventually_lerp_mem_interior {a b c m x : Point} (h : det a b c ≠ 0)
    (hm₁ : 0 < bary₁ a b c m) (hm₂ : 0 < bary₂ a b c m) (hm₃ : bary₃ a b c m = 0)
    (hx : 0 < bary₃ a b c x) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), lerp m x ε ∈ interior (convexHull ℝ ({a, b, c} : Set Point)) := by
  have hcont : ∀ u v : ℝ, Tendsto (fun ε : ℝ => (1 - ε) * u + ε * v) (𝓝[>] 0) (𝓝 u) := by
    intro u v
    have hc : Continuous (fun ε : ℝ => (1 - ε) * u + ε * v) := by fun_prop
    have h0 := hc.tendsto 0
    simp only [sub_zero, one_mul, zero_mul, add_zero] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  have h1 := (hcont _ (bary₁ a b c x)).eventually (lt_mem_nhds hm₁)
  have h2 := (hcont _ (bary₂ a b c x)).eventually (lt_mem_nhds hm₂)
  filter_upwards [h1, h2, self_mem_nhdsWithin] with ε e1 e2 e3
  rw [mem_interior_triangle_iff h, bary₁_lerp, bary₂_lerp, bary₃_lerp, hm₃]
  refine ⟨e1, e2, ?_⟩
  rw [mul_zero, zero_add]
  exact mul_pos e3 hx

/-- The barycentric coordinates of a point of the line `a b` with respect to `a b e`. -/
theorem bary_lerp_side {a b e : Point} (he : det a b e ≠ 0) (τ : ℝ) :
    bary₁ a b e (lerp a b τ) = 1 - τ ∧ bary₂ a b e (lerp a b τ) = τ ∧
      bary₃ a b e (lerp a b τ) = 0 := by
  simp only [bary₁_lerp, bary₂_lerp, bary₃_lerp, bary₁_vertex_left he, bary₁_vertex_mid,
    bary₂_vertex_left, bary₂_vertex_mid he, bary₃_vertex_left, bary₃_vertex_mid]
  refine ⟨by ring, by ring, by ring⟩

/-- `x / d` rewritten through a third nonzero quantity `c`. -/
theorem div_eq_div_mul_div_sq {x c d : ℝ} (hc : c ≠ 0) (hd : d ≠ 0) :
    x / d = x / c * (c * d) / d ^ 2 := by
  field_simp

/-- **Opposite sides.**  Two nondegenerate triangles `a b c` and `a b d` sharing the side `a b`
with disjoint interiors lie on opposite sides of the line `a b`. -/
theorem det_mul_det_neg_of_disjoint {a b c d : Point} (hc : det a b c ≠ 0) (hd : det a b d ≠ 0)
    (hdisj : Disjoint (interior (convexHull ℝ ({a, b, c} : Set Point)))
      (interior (convexHull ℝ ({a, b, d} : Set Point)))) :
    det a b c * det a b d < 0 := by
  by_contra hneg
  have hpos : 0 < det a b c * det a b d :=
    lt_of_le_of_ne (not_lt.1 hneg) (mul_ne_zero hc hd).symm
  obtain ⟨hm1, hm2, hm3⟩ := bary_lerp_side hc (1 / 2)
  obtain ⟨hn1, hn2, hn3⟩ := bary_lerp_side hd (1 / 2)
  have hcc : 0 < bary₃ a b c c := by rw [bary₃_vertex_right hc]; norm_num
  have hcd : 0 < bary₃ a b d c := by
    unfold bary₃
    rw [div_eq_div_mul_div_sq hc hd, div_self hc, one_mul]
    exact div_pos hpos (lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hd)))
  have e1 := eventually_lerp_mem_interior hc (by rw [hm1]; norm_num) (by rw [hm2]; norm_num) hm3
    hcc
  have e2 := eventually_lerp_mem_interior hd (by rw [hn1]; norm_num) (by rw [hn2]; norm_num) hn3
    hcd
  obtain ⟨ε, h1, h2⟩ := (e1.and e2).exists
  exact Set.disjoint_left.1 hdisj h1 h2

/-- **The open common side is interior to the union.**  If the nondegenerate triangles `a b c` and
`a b d` lie on opposite sides of the line `a b`, every point of the open segment `a b` is an
interior point of their union. -/
theorem lerp_mem_interior_union {a b c d : Point} (hc : det a b c ≠ 0) (hd : det a b d ≠ 0)
    (hneg : det a b c * det a b d < 0) {τ : ℝ} (h0 : 0 < τ) (h1 : τ < 1) :
    lerp a b τ ∈ interior (convexHull ℝ ({a, b, c} : Set Point) ∪
      convexHull ℝ ({a, b, d} : Set Point)) := by
  rw [mem_interior]
  refine ⟨{y | 0 < bary₁ a b c y ∧ 0 < bary₂ a b c y ∧ 0 < bary₁ a b d y ∧
    0 < bary₂ a b d y}, ?_, ?_, ?_⟩
  · rintro y ⟨y1, y2, y3, y4⟩
    by_cases h3 : 0 ≤ bary₃ a b c y
    · exact Or.inl ((mem_triangle_iff_bary hc).2 ⟨y1.le, y2.le, h3⟩)
    · right
      refine (mem_triangle_iff_bary hd).2 ⟨y3.le, y4.le, ?_⟩
      push Not at h3
      unfold bary₃ at h3 ⊢
      rw [div_eq_div_mul_div_sq hc hd]
      exact (div_pos (mul_pos_of_neg_of_neg h3 hneg)
        (lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hd)))).le
  · exact (isOpen_lt continuous_const (continuous_bary₁ a b c)).inter
      ((isOpen_lt continuous_const (continuous_bary₂ a b c)).inter
        ((isOpen_lt continuous_const (continuous_bary₁ a b d)).inter
          (isOpen_lt continuous_const (continuous_bary₂ a b d))))
  · obtain ⟨c1, c2, -⟩ := bary_lerp_side hc τ
    obtain ⟨d1, d2, -⟩ := bary_lerp_side hd τ
    refine ⟨?_, ?_, ?_, ?_⟩
    · show 0 < bary₁ a b c (lerp a b τ); rw [c1]; linarith
    · show 0 < bary₂ a b c (lerp a b τ); rw [c2]; exact h0
    · show 0 < bary₁ a b d (lerp a b τ); rw [d1]; linarith
    · show 0 < bary₂ a b d (lerp a b τ); rw [d2]; exact h0

/-- **Vertices are extreme points.**  A vertex `x` of the nondegenerate triangle `a b c` lying in
the convex hull of a set `S` of vertices of the triangle belongs to `S`. -/
theorem mem_of_mem_convexHull_of_subset {a b c x : Point} (h : det a b c ≠ 0) {S : Set Point}
    (hS : S ⊆ {a, b, c}) (hx : x ∈ ({a, b, c} : Set Point)) (hxS : x ∈ convexHull ℝ S) :
    x ∈ S := by
  by_contra hxn
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with hx | hx | hx <;> rw [hx] at hxS hxn
  · have hsub : S ⊆ {b, c} := by
      intro y hy
      rcases hS hy with h' | h' | h'
      · rw [h'] at hy; exact absurd hy hxn
      · rw [h']; exact Or.inl rfl
      · rw [h']; exact Or.inr rfl
    have hseg : a ∈ Chazelle.segment b c := by
      rw [segment_eq_convexHull_pair]; exact convexHull_mono hsub hxS
    have := bary₁_eq_zero_of_mem_segment (a := a) hseg
    rw [bary₁_vertex_left h] at this
    exact one_ne_zero this
  · have hsub : S ⊆ {a, c} := by
      intro y hy
      rcases hS hy with h' | h' | h'
      · rw [h']; exact Or.inl rfl
      · rw [h'] at hy; exact absurd hy hxn
      · rw [h']; exact Or.inr rfl
    have hseg : b ∈ Chazelle.segment a c := by
      rw [segment_eq_convexHull_pair]; exact convexHull_mono hsub hxS
    have := bary₂_eq_zero_of_mem_segment (b := b) hseg
    rw [bary₂_vertex_mid h] at this
    exact one_ne_zero this
  · have hsub : S ⊆ {a, b} := by
      intro y hy
      rcases hS hy with h' | h' | h'
      · rw [h']; exact Or.inl rfl
      · rw [h']; exact Or.inr rfl
      · rw [h'] at hy; exact absurd hy hxn
    have hseg : c ∈ Chazelle.segment a b := by
      rw [segment_eq_convexHull_pair]; exact convexHull_mono hsub hxS
    have := bary₃_eq_zero_of_mem_segment (c := c) hseg
    rw [bary₃_vertex_right h] at this
    exact one_ne_zero this

/-- A point of the convex hull of a set `S` of vertices of the nondegenerate triangle `a b c`
with positive first barycentric coordinate forces `a ∈ S`. -/
theorem mem_of_bary₁_pos {a b c x : Point} (_h : det a b c ≠ 0) {S : Set Point}
    (hS : S ⊆ {a, b, c}) (hx : x ∈ convexHull ℝ S) (hpos : 0 < bary₁ a b c x) : a ∈ S := by
  by_contra ha
  have hsub : S ⊆ {b, c} := by
    intro y hy
    rcases hS hy with h' | h' | h'
    · rw [h'] at hy; exact absurd hy ha
    · rw [h']; exact Or.inl rfl
    · rw [h']; exact Or.inr rfl
  have hseg : x ∈ Chazelle.segment b c := by
    rw [segment_eq_convexHull_pair]; exact convexHull_mono hsub hx
  have := bary₁_eq_zero_of_mem_segment (a := a) hseg
  linarith

/-- A point of the convex hull of a set `S` of vertices of the nondegenerate triangle `a b c`
with positive second barycentric coordinate forces `b ∈ S`. -/
theorem mem_of_bary₂_pos {a b c x : Point} (_h : det a b c ≠ 0) {S : Set Point}
    (hS : S ⊆ {a, b, c}) (hx : x ∈ convexHull ℝ S) (hpos : 0 < bary₂ a b c x) : b ∈ S := by
  by_contra hb
  have hsub : S ⊆ {a, c} := by
    intro y hy
    rcases hS hy with h' | h' | h'
    · rw [h']; exact Or.inl rfl
    · rw [h'] at hy; exact absurd hy hb
    · rw [h']; exact Or.inr rfl
  have hseg : x ∈ Chazelle.segment a c := by
    rw [segment_eq_convexHull_pair]; exact convexHull_mono hsub hx
  have := bary₂_eq_zero_of_mem_segment (b := b) hseg
  linarith

/-- **Two distinct vertices of a triangle can be listed first.** -/
theorem exists_third_vertex {x y z a b : Point} (ha : a ∈ ({x, y, z} : Set Point))
    (hb : b ∈ ({x, y, z} : Set Point)) (hab : a ≠ b) :
    ∃ c, ({x, y, z} : Set Point) = {a, b, c} ∧ (det x y z ≠ 0 → det a b c ≠ 0) := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
  rcases ha with ha | ha | ha <;> rcases hb with hb | hb | hb <;> rw [ha, hb] at hab ⊢
  · exact absurd rfl hab
  · exact ⟨z, rfl, id⟩
  · exact ⟨y, by rw [Set.pair_comm y z], fun h => by rw [det_swap23]; exact neg_ne_zero.2 h⟩
  · exact ⟨z, by rw [Set.insert_comm], fun h => by rw [det_swap12]; exact neg_ne_zero.2 h⟩
  · exact absurd rfl hab
  · exact ⟨x, by rw [Set.insert_comm, Set.pair_comm x z],
      fun h => by rw [det_cyclic]; exact h⟩
  · exact ⟨y, by rw [Set.pair_comm y z, Set.insert_comm],
      fun h => by rw [det_cyclic_right]; exact h⟩
  · exact ⟨x, by rw [Set.pair_comm y z, Set.insert_comm, Set.pair_comm x y],
      fun h => by rw [det_swap13]; exact neg_ne_zero.2 h⟩
  · exact absurd rfl hab

/-- A triangle whose interior is disjoint from the interior of a nondegenerate triangle has
interior disjoint from that closed triangle. -/
theorem disjoint_interior_triangle {S : Set Point} {d e f : Point} (h : det d e f ≠ 0)
    (hdisj : Disjoint (interior S) (interior (convexHull ℝ ({d, e, f} : Set Point)))) :
    Disjoint (interior S) (convexHull ℝ ({d, e, f} : Set Point)) := by
  rw [← closure_interior_triangle h]
  exact hdisj.closure_right isOpen_interior

end

end Chazelle.Hardening.Combinatorics
