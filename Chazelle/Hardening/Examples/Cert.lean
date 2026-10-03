module

public import Chazelle.Existence.Main
public import Chazelle.Jordan.Filled

/-!
# Certificates for concrete polygons

Tools for proving, with elementary real arithmetic only (`norm_num`, `linarith`, `nlinarith`),
that a concrete polygon is simple and that a concrete list of triangles triangulates it.

* `SepBy α β a b c d` : the linear functional `ℓ(x) = α x.1 + β x.2` weakly separates the segment
  `[a, b]` from the segment `[c, d]`, touching at most at `a = c`
  (`ℓ a ≤ ℓ c`, and the other three comparisons between endpoints are strict).
  `eq_of_sepBy` : then any common point of the two segments is `a` and `c`.
* `SegCert a b c d` : such a functional exists for one of the four orientations of the two
  segments; `segCert_subset` : then the two segments meet only in common endpoints.
* `simple_of_cert` : a polygon is simple as soon as it has at least three vertices, pairwise
  distinct, and every pair of distinct edges carries a `SegCert`.
* `isDiagonal_of_cert` : a chord between two vertices is a diagonal (its open part misses the
  boundary) as soon as it carries a `SegCert` against every edge.
* `segment_subset_filled_of_parity` : a diagonal lies in the filled region as soon as one of
  its interior points has odd crossing parity (a finite computation for concrete coordinates).

The tactic `hgeo_cert` tries a fixed list of twenty-four directions `(α, β)` and closes a `SegCert`
goal with concrete coordinates by `norm_num`.
-/

@[expose] public section

namespace Chazelle.Hardening.Examples

open Chazelle Chazelle.Existence

/-! ### Separating functionals -/

/-- The functional `ℓ(x) = α x.1 + β x.2` separates `[a, b]` (below) from `[c, d]` (above),
allowing contact only at `ℓ a = ℓ c`. -/
def SepBy (α β : ℝ) (a b c d : Point) : Prop :=
  α * a.1 + β * a.2 ≤ α * c.1 + β * c.2 ∧ α * b.1 + β * b.2 < α * c.1 + β * c.2 ∧
  α * a.1 + β * a.2 < α * d.1 + β * d.2 ∧ α * b.1 + β * b.2 < α * d.1 + β * d.2

/-- **A separating functional pins common points**: a point common to `[a, b]` and `[c, d]`
under `SepBy α β a b c d` equals both `a` and `c`. -/
theorem eq_of_sepBy {α β : ℝ} {a b c d p : Point} (h : SepBy α β a b c d)
    (hp1 : p ∈ segment a b) (hp2 : p ∈ segment c d) : p = a ∧ p = c := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  obtain ⟨s, hs0, hs1, rfl⟩ := hp1
  obtain ⟨t, ht0, ht1, ht⟩ := hp2
  have e1 := congrArg Prod.fst ht
  have e2 := congrArg Prod.snd ht
  simp only at e1 e2
  set A := α * a.1 + β * a.2
  set B := α * b.1 + β * b.2
  set C := α * c.1 + β * c.2
  set D := α * d.1 + β * d.2
  have key : A + s * (B - A) = C + t * (D - C) := by
    simp only [A, B, C, D]; linear_combination α * e1 + β * e2
  have hs : s = 0 := by
    by_contra hne
    have hs' : 0 < s := lt_of_le_of_ne hs0 (Ne.symm hne)
    have : 0 < s * ((1 - t) * (C - B) + t * (D - B)) := by
      apply mul_pos hs'
      rcases eq_or_lt_of_le ht0 with h | h
      · subst h; nlinarith
      · nlinarith
    nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 hs1) (sub_nonneg.2 ht1)) (sub_nonneg.2 h1),
      mul_nonneg (mul_nonneg (sub_nonneg.2 hs1) ht0) (sub_nonneg.2 h3.le)]
  subst hs
  have ht' : t = 0 := by
    by_contra hne
    have ht' : 0 < t := lt_of_le_of_ne ht0 (Ne.symm hne)
    nlinarith [mul_pos ht' (sub_pos.2 h3), mul_nonneg (sub_nonneg.2 ht1) (sub_nonneg.2 h1)]
  subst ht'
  constructor
  · ext <;> simp
  · rw [ht]; ext <;> simp

/-- A certificate that the segments `[a, b]` and `[c, d]` meet only in common endpoints: a
separating functional for one of the four orientations. -/
def SegCert (a b c d : Point) : Prop :=
  ∃ α β : ℝ, SepBy α β a b c d ∨ SepBy α β b a c d ∨ SepBy α β a b d c ∨ SepBy α β b a d c

/-- **Two certified segments meet only in common endpoints.** -/
theorem segCert_subset {a b c d : Point} (h : SegCert a b c d) :
    segment a b ∩ segment c d ⊆ {p | (p = a ∨ p = b) ∧ (p = c ∨ p = d)} := by
  rintro p ⟨h1, h2⟩
  have h1' : p ∈ segment b a := by rwa [Geometry.segment_comm]
  have h2' : p ∈ segment d c := by rwa [Geometry.segment_comm]
  obtain ⟨α, β, h | h | h | h⟩ := h
  · obtain ⟨e1, e2⟩ := eq_of_sepBy h h1 h2; exact ⟨Or.inl e1, Or.inl e2⟩
  · obtain ⟨e1, e2⟩ := eq_of_sepBy h h1' h2; exact ⟨Or.inr e1, Or.inl e2⟩
  · obtain ⟨e1, e2⟩ := eq_of_sepBy h h1 h2'; exact ⟨Or.inl e1, Or.inr e2⟩
  · obtain ⟨e1, e2⟩ := eq_of_sepBy h h1' h2'; exact ⟨Or.inr e1, Or.inr e2⟩

/-- Try twenty-four directions for a `SegCert` goal with concrete coordinates. -/
macro "hgeo_cert" : tactic => `(tactic| first
  | (refine ⟨1, 0, ?_⟩; norm_num [SepBy]; done)
  | (refine ⟨0, 1, ?_⟩; norm_num [SepBy]; done)
  | (refine ⟨-1, 0, ?_⟩; norm_num [SepBy]; done)
  | (refine ⟨0, -1, ?_⟩; norm_num [SepBy]; done)
  | (refine ⟨1, 1, ?_⟩; norm_num [SepBy]; done)
  | (refine ⟨1, -1, ?_⟩; norm_num [SepBy]; done)
  | (refine ⟨-1, 1, ?_⟩; norm_num [SepBy]; done)
  | (refine ⟨-1, -1, ?_⟩; norm_num [SepBy]; done)
  | (refine ⟨1, 2, ?_⟩; norm_num [SepBy]; done)
  | (refine ⟨2, 1, ?_⟩; norm_num [SepBy]; done)
  | (refine ⟨1, -2, ?_⟩; norm_num [SepBy]; done)
  | (refine ⟨2, -1, ?_⟩; norm_num [SepBy]; done)
  | (refine ⟨-1, 2, ?_⟩; norm_num [SepBy]; done)
  | (refine ⟨-2, 1, ?_⟩; norm_num [SepBy]; done)
  | (refine ⟨-1, -2, ?_⟩; norm_num [SepBy]; done)
  | (refine ⟨-2, -1, ?_⟩; norm_num [SepBy]; done)
  | (refine ⟨3, 1, ?_⟩; norm_num [SepBy]; done)
  | (refine ⟨1, 3, ?_⟩; norm_num [SepBy]; done)
  | (refine ⟨3, -1, ?_⟩; norm_num [SepBy]; done)
  | (refine ⟨1, -3, ?_⟩; norm_num [SepBy]; done)
  | (refine ⟨-3, 1, ?_⟩; norm_num [SepBy]; done)
  | (refine ⟨-1, 3, ?_⟩; norm_num [SepBy]; done)
  | (refine ⟨-3, -1, ?_⟩; norm_num [SepBy]; done)
  | (refine ⟨-1, -3, ?_⟩; norm_num [SepBy]; done))

/-- Twenty-four further directions, tried when `hgeo_cert` fails. -/
macro "hgeo_cert2" : tactic => `(tactic| first
  | (refine ⟨3, 2, ?_⟩; norm_num [SepBy]; done)
  | (refine ⟨3, -2, ?_⟩; norm_num [SepBy]; done)
  | (refine ⟨-3, 2, ?_⟩; norm_num [SepBy]; done)
  | (refine ⟨-3, -2, ?_⟩; norm_num [SepBy]; done)
  | (refine ⟨2, 3, ?_⟩; norm_num [SepBy]; done)
  | (refine ⟨2, -3, ?_⟩; norm_num [SepBy]; done)
  | (refine ⟨-2, 3, ?_⟩; norm_num [SepBy]; done)
  | (refine ⟨-2, -3, ?_⟩; norm_num [SepBy]; done)
  | (refine ⟨4, 3, ?_⟩; norm_num [SepBy]; done)
  | (refine ⟨4, -3, ?_⟩; norm_num [SepBy]; done)
  | (refine ⟨-4, 3, ?_⟩; norm_num [SepBy]; done)
  | (refine ⟨-4, -3, ?_⟩; norm_num [SepBy]; done)
  | (refine ⟨3, 4, ?_⟩; norm_num [SepBy]; done)
  | (refine ⟨3, -4, ?_⟩; norm_num [SepBy]; done)
  | (refine ⟨-3, 4, ?_⟩; norm_num [SepBy]; done)
  | (refine ⟨-3, -4, ?_⟩; norm_num [SepBy]; done)
  | (refine ⟨5, 4, ?_⟩; norm_num [SepBy]; done)
  | (refine ⟨5, -4, ?_⟩; norm_num [SepBy]; done)
  | (refine ⟨-5, 4, ?_⟩; norm_num [SepBy]; done)
  | (refine ⟨-5, -4, ?_⟩; norm_num [SepBy]; done)
  | (refine ⟨4, 5, ?_⟩; norm_num [SepBy]; done)
  | (refine ⟨4, -5, ?_⟩; norm_num [SepBy]; done)
  | (refine ⟨-4, 5, ?_⟩; norm_num [SepBy]; done)
  | (refine ⟨-4, -5, ?_⟩; norm_num [SepBy]; done))

/-! ### Simplicity from certificates -/

/-- **Simplicity from certificates**: at least three vertices, pairwise distinct, and a
`SegCert` for every pair of distinct edges `i < j`. -/
theorem simple_of_cert (P : Polygon) (h3 : 3 ≤ P.n)
    (hinj : ∀ i j, i < j → j < P.n → P.vtx i ≠ P.vtx j)
    (hcert : ∀ i j, i < j → j < P.n →
      SegCert (P.vtx i) (P.vtx ((i + 1) % P.n)) (P.vtx j) (P.vtx ((j + 1) % P.n))) :
    P.Simple := by
  refine ⟨h3, fun i j hi hj h => ?_, fun i j hi hj hij => ?_⟩
  · by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact hinj i j hlt hj h
    · exact hinj j i hlt hi h.symm
  · apply Set.Subset.antisymm
    · rcases lt_or_gt_of_ne hij with hlt | hlt
      · exact segCert_subset (hcert i j hlt hj)
      · intro p hp
        have := segCert_subset (hcert j i hlt hi) ⟨hp.2, hp.1⟩
        exact ⟨this.2, this.1⟩
    · rintro p ⟨h1, h2⟩
      refine ⟨?_, ?_⟩
      · rcases h1 with rfl | rfl
        · exact Geometry.left_mem_segment _ _
        · exact Geometry.right_mem_segment _ _
      · rcases h2 with rfl | rfl
        · exact Geometry.left_mem_segment _ _
        · exact Geometry.right_mem_segment _ _

/-! ### Diagonals from certificates -/

/-- **A certified chord is a diagonal**: if the chord from vertex `s % n` to vertex
`(s + L) % n` carries a `SegCert` against every edge, its open part misses the boundary. -/
theorem isDiagonal_of_cert (P : Polygon) (s L : ℕ) (h2 : 2 ≤ L) (hL : L + 2 ≤ P.n)
    (hcert : ∀ i, i < P.n →
      SegCert (P.vtx (s % P.n)) (P.vtx ((s + L) % P.n)) (P.vtx i) (P.vtx ((i + 1) % P.n))) :
    IsDiagonal P s L := by
  refine ⟨h2, hL, fun p hp ha hb ⟨i, hi, hpi⟩ => ?_⟩
  have := segCert_subset (hcert i hi) ⟨hp, hpi⟩
  rcases this.1 with h | h
  · exact ha h
  · exact hb h

/-- **A diagonal with one odd point lies in the filled region.** -/
theorem segment_subset_filled_of_parity {P : Polygon} (hP : P.Simple) {s L : ℕ}
    (hd : IsDiagonal P s L) {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Ioo (0 : ℝ) 1)
    (hpar : Jordan.parity P
      (Geometry.lerp (P.vtx (s % P.n)) (P.vtx ((s + L) % P.n)) t₀) = true) :
    segment (P.vtx (s % P.n)) (P.vtx ((s + L) % P.n)) ⊆ P.filled := by
  obtain ⟨hL2, hLn, hch⟩ := hd
  have hn : 0 < P.n := by omega
  have hne : P.vtx (s % P.n) ≠ P.vtx ((s + L) % P.n) := by
    intro h
    have h1 := hP.2.1 _ _ (Nat.mod_lt _ hn) (Nat.mod_lt _ hn) h
    rw [← Nat.mod_add_mod s P.n L] at h1
    have hr : s % P.n < P.n := Nat.mod_lt _ hn
    generalize s % P.n = r at h1 hr
    rcases Nat.lt_or_ge (r + L) P.n with h' | h'
    · rw [Nat.mod_eq_of_lt h'] at h1; omega
    · rw [Nat.mod_eq_sub_mod h', Nat.mod_eq_of_lt (by omega)] at h1; omega
  have hoff : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      Geometry.lerp (P.vtx (s % P.n)) (P.vtx ((s + L) % P.n)) t ∉ P.boundary := by
    intro t ht
    apply hch _ (Geometry.lerp_mem_segment _ _ ht.1.le ht.2.le)
    · intro h
      have : Geometry.lerp (P.vtx (s % P.n)) (P.vtx ((s + L) % P.n)) t =
          Geometry.lerp (P.vtx (s % P.n)) (P.vtx ((s + L) % P.n)) 0 := by
        rw [h]; ext <;> simp [Geometry.lerp]
      have := Geometry.lerp_injective hne this
      linarith [ht.1]
    · intro h
      have : Geometry.lerp (P.vtx (s % P.n)) (P.vtx ((s + L) % P.n)) t =
          Geometry.lerp (P.vtx (s % P.n)) (P.vtx ((s + L) % P.n)) 1 := by
        rw [h]; ext <;> simp [Geometry.lerp]
      have := Geometry.lerp_injective hne this
      linarith [ht.2]
  exact segment_subset_filled_of_open hP
    (boundary_subset_filled P (vtx_mem_boundary P (Nat.mod_lt _ hn)))
    (boundary_subset_filled P (vtx_mem_boundary P (Nat.mod_lt _ hn)))
    hoff ht₀ (Jordan.odd_mem_filled P hpar)

/-! ### Splitting along a certified diagonal -/

/-- **Splitting along a diagonal, in the form used for concrete polygons.**  If `(s, L)` is a
diagonal of the simple polygon `P` with one point of odd parity, and the two arcs it cuts off are
the polygons `Q₁`, `Q₂` (typically given by literal vertex lists, `h₁`/`h₂` proved by `rfl`),
weak triangulations of `Q₁` and `Q₂` (which may use their simplicity, inherited from `P`)
combine into a weak triangulation of `P`. -/
theorem weakTriangulates_split {P : Polygon} (hP : P.Simple) {s L : ℕ} (hd : IsDiagonal P s L)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Ioo (0 : ℝ) 1)
    (hpar : Jordan.parity P
      (Geometry.lerp (P.vtx (s % P.n)) (P.vtx ((s + L) % P.n)) t₀) = true)
    {Q₁ Q₂ : Polygon} (h₁ : P.arc s L = Q₁) (h₂ : P.arc ((s + L) % P.n) (P.n - L) = Q₂)
    {T₁ T₂ : List Polygon.Triangle} (hT₁ : Q₁.Simple → WeakTriangulates Q₁ T₁)
    (hT₂ : Q₂.Simple → WeakTriangulates Q₂ T₂) :
    WeakTriangulates P (T₁.map (relabel s P.n) ++ T₂.map (relabel ((s + L) % P.n) P.n)) := by
  have hin := segment_subset_filled_of_parity hP hd ht₀ hpar
  have hs₁ : Q₁.Simple := h₁ ▸ simple_arc P s L hP hd
  have hs₂ : Q₂.Simple := h₂ ▸ simple_arc_compl P s L hP hd
  have w₁ := hT₁ hs₁
  have w₂ := hT₂ hs₂
  rw [← h₁] at w₁
  rw [← h₂] at w₂
  exact weakTriangulates_of_diagonal hP hd hin w₁ w₂

/-- A simple polygon with three vertices is weakly triangulated by `[(0, 1, 2)]`. -/
theorem weakTriangulates_three {Q : Polygon} (h3 : Q.n = 3) (hQ : Q.Simple) :
    WeakTriangulates Q [(0, 1, 2)] :=
  weakTriangulates_triangle Q hQ h3

/-! ### Tactics for literal polygons -/

/-- Close `P.Simple` for a polygon given by a literal vertex list (`P = ⟨[...]⟩`, unfolded) via
`simple_of_cert`. -/
macro "hgeo_simple" : tactic => `(tactic| (
  apply Chazelle.Hardening.Examples.simple_of_cert
  · norm_num [Polygon.n]
  · intro i j hij hj
    norm_num [Polygon.n] at hj
    interval_cases j <;> interval_cases i <;> norm_num [Polygon.vtx, Prod.ext_iff]
  · intro i j hij hj
    norm_num [Polygon.n] at hj
    interval_cases j <;> interval_cases i <;> norm_num [Polygon.vtx, Polygon.n] <;>
      first | hgeo_cert | hgeo_cert2))

/-- Close `IsDiagonal P s L` for a literal polygon via `isDiagonal_of_cert`. -/
macro "hgeo_diag" : tactic => `(tactic| (
  apply Chazelle.Hardening.Examples.isDiagonal_of_cert _ _ _ (by norm_num) (by norm_num [Polygon.n])
  intro i hi
  norm_num [Polygon.n] at hi
  interval_cases i <;> norm_num [Polygon.vtx, Polygon.n] <;> first | hgeo_cert | hgeo_cert2))

/-- Compute the crossing parity of a concrete point for a literal polygon. -/
macro "hgeo_parity" : tactic => `(tactic| (
  simp only [Jordan.parity, Jordan.crossSum, Polygon.n, List.length_cons, List.length_nil,
    Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num [Jordan.crossInd, Jordan.crosses, Polygon.vtx, Polygon.n, Geometry.lerp]))

end Chazelle.Hardening.Examples
