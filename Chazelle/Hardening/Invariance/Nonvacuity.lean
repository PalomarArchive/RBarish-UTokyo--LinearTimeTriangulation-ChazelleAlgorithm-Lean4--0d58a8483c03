module

public import Chazelle.Hardening.Examples.Cert

/-!
# Nonvacuity of the specification

For every `n ≥ 3` there is a simple polygon with exactly `n` vertices, given by an explicit
family with integer coordinates: the points `(i, i²)`, `i = 0, …, n - 1`, on the parabola
`y = x²` (a convex polygon; the closing edge is the chord from `(n - 1, (n - 1)²)` back to the
origin).

* `parabolaPoly n` : the polygon `[(0, 0), (1, 1), (2, 4), …, (n - 1, (n - 1)²)]`;
* `parabolaPoly_integer` : all its vertices have integer coordinates;
* `parabolaPoly_simple : 3 ≤ n → (parabolaPoly n).Simple`, by a direct argument with separating
  linear functionals (`Chazelle.Hardening.Examples.simple_of_cert`):
  - two edges of the parabolic chain are separated by the abscissa `x`;
  - the closing chord (`y = (n - 1) x`) lies strictly above the chain except at its endpoints,
    separated by `ℓ = y - (n - 1) x`; at its two endpoints the functionals `2y - 3x` and
    `2y - (3n - 4) x` separate the chord from the incident chain edge;
* `exists_simple_polygon : ∀ n ≥ 3, ∃ P : Polygon, P.n = n ∧ P.Simple`;
* `exists_simple_polygon_triangulates` : moreover such a polygon has a triangulation (by the
  existence theorem `Chazelle.Existence.exists_triangulation`), so `Triangulates` is not vacuous
  either.
-/

@[expose] public section

namespace Chazelle.Hardening.Invariance

open Chazelle Chazelle.Hardening.Examples

/-- The convex polygon with vertices `(i, i²)`, `i = 0, …, n - 1`. -/
noncomputable def parabolaPoly (n : ℕ) : Polygon :=
  ⟨(List.range n).map fun i : ℕ => ((i : ℝ), (i : ℝ) ^ 2)⟩

@[simp] theorem n_parabolaPoly (n : ℕ) : (parabolaPoly n).n = n := by
  simp [parabolaPoly, Polygon.n]

theorem vtx_parabolaPoly {n i : ℕ} (hi : i < n) :
    (parabolaPoly n).vtx i = ((i : ℝ), (i : ℝ) ^ 2) := by
  unfold Polygon.vtx parabolaPoly
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]
  rfl

/-- All vertices of `parabolaPoly n` have integer coordinates. -/
theorem parabolaPoly_integer (n : ℕ) :
    ∀ i < (parabolaPoly n).n, ∃ a b : ℤ, (parabolaPoly n).vtx i = ((a : ℝ), (b : ℝ)) := by
  intro i hi
  rw [n_parabolaPoly] at hi
  exact ⟨i, (i : ℤ) ^ 2, by rw [vtx_parabolaPoly hi]; push_cast; rfl⟩

/-- **The parabola polygon is simple.** -/
theorem parabolaPoly_simple {n : ℕ} (hn : 3 ≤ n) : (parabolaPoly n).Simple := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  apply simple_of_cert
  · rw [n_parabolaPoly]; omega
  · intro i j hij hj
    rw [n_parabolaPoly] at hj
    rw [vtx_parabolaPoly (by omega), vtx_parabolaPoly hj]
    intro h
    have : (i : ℝ) = j := congrArg Prod.fst h
    have : i = j := by exact_mod_cast this
    omega
  · intro i j hij hj
    rw [n_parabolaPoly] at hj ⊢
    have hi1 : (i + 1) % (m + 3) = i + 1 := Nat.mod_eq_of_lt (by omega)
    rw [hi1, vtx_parabolaPoly (by omega), vtx_parabolaPoly (by omega), vtx_parabolaPoly hj]
    have hij' : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij
    have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    rcases Nat.lt_or_ge (j + 1) (m + 3) with hj1 | hj1
    · -- two edges of the parabolic chain: separated by the abscissa
      rw [Nat.mod_eq_of_lt hj1, vtx_parabolaPoly hj1]
      refine ⟨1, 0, Or.inr (Or.inl ⟨?_, ?_, ?_, ?_⟩)⟩ <;> push_cast <;> linarith
    · -- edge `j` is the closing chord from `(m + 2, (m + 2)²)` to the origin
      have hjm : j = m + 2 := by omega
      subst hjm
      rw [show (m + 2 + 1) % (m + 3) = 0 by rw [show m + 2 + 1 = m + 3 by omega, Nat.mod_self],
        vtx_parabolaPoly (show 0 < m + 3 by omega)]
      have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      push_cast
      rcases Nat.eq_zero_or_pos i with hi | hi
      · -- the first chain edge meets the chord at the origin
        subst hi
        refine ⟨-3, 2, Or.inr (Or.inr (Or.inl ⟨?_, ?_, ?_, ?_⟩))⟩ <;> push_cast <;> nlinarith
      rcases Nat.lt_or_ge i (m + 1) with him | him
      · -- a middle chain edge: strictly below the chord
        have hi' : (1 : ℝ) ≤ i := by exact_mod_cast hi
        have him' : (i : ℝ) + 1 ≤ m + 1 := by exact_mod_cast him
        refine ⟨-((m : ℝ) + 2), 1, Or.inl ⟨?_, ?_, ?_, ?_⟩⟩ <;> push_cast <;>
          nlinarith [mul_pos (show (0 : ℝ) < i by linarith) (show (0 : ℝ) < m + 2 - i by linarith),
            mul_pos (show (0 : ℝ) < i + 1 by linarith) (show (0 : ℝ) < m + 1 - i by linarith)]
      · -- the last chain edge meets the chord at `(m + 2, (m + 2)²)`
        have him : i = m + 1 := by omega
        subst him
        refine ⟨-(3 * (m : ℝ) + 5), 2, Or.inr (Or.inl ⟨?_, ?_, ?_, ?_⟩)⟩ <;> push_cast <;>
          nlinarith

/-- **Nonvacuity: for every `n ≥ 3` there is a simple polygon with `n` vertices** (namely
`parabolaPoly n`, with integer coordinates). -/
theorem exists_simple_polygon : ∀ n ≥ 3, ∃ P : Polygon, P.n = n ∧ P.Simple :=
  fun n hn => ⟨parabolaPoly n, n_parabolaPoly n, parabolaPoly_simple hn⟩

/-- **Nonvacuity of `Triangulates`**: for every `n ≥ 3` there are a simple polygon with `n`
vertices and a triangulation of it. -/
theorem exists_simple_polygon_triangulates :
    ∀ n ≥ 3, ∃ (P : Polygon) (T : List Polygon.Triangle), P.n = n ∧ P.Simple ∧ P.Triangulates T :=
  fun n hn => by
    obtain ⟨T, hT⟩ := Existence.exists_triangulation (parabolaPoly_simple hn)
    exact ⟨parabolaPoly n, T, n_parabolaPoly n, parabolaPoly_simple hn, hT⟩

end Chazelle.Hardening.Invariance
