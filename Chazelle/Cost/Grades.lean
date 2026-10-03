module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith

/-!
# Grades and dyadic chains (Chazelle §4, p. 516 and the first line of the proof of Lemma 4.1)

Let `P = v_1, …, v_n` with `n = 2^p + 1`.  A *chain in grade `g`* is a subcurve `v_a, …, v_b`
with `a - 1` a multiple of `2^g` and `b - a = 2^g` (`IsGradeChain p g a b`).  The paper notes
(p. 516): (i) a grade-`g` chain has `2^g + 1` vertices, (ii) there are `2^(p-g)` chains in grade
`g`, (iii) there are `p + 1` grades `0, …, p`.

The proof of Lemma 4.1 (p. 517) starts: "In `O(λ)` time we can partition `D` into `j ≤ 2λ` chains
`D_1, …, D_j`, in grades less than `λ`, with at most two chains per grade", for any portion
`D = v_a, …, v_b` with `2^(λ-1) < b - a ≤ 2^λ`.  `dyadic_cover` proves this (the lower bound on
`b - a` is not needed; `λ ≥ 1` is).

A partition into consecutive chains is encoded by `DyadicCover p a L b`: starting at vertex `a`,
the chains of grades `L = [g_1, …, g_j]` (left to right) are consecutive grade chains
`[a, a + 2^g_1]`, `[a + 2^g_1, a + 2^g_1 + 2^g_2]`, …, ending at vertex `b`.

## Main results
* `mem_gradeChainStarts`, `card_gradeChainStarts`: exactly `2^(p-g)` chains in grade `g ≤ p`.
* `gradeChain_numVertices`: a grade-`g` chain has `2^g + 1` vertices.
* `no_gradeChain_of_lt`: no chains in grade `g > p`.
* `DyadicCover.end_eq`: `b = a + Σ_{g ∈ L} 2^g`.
* `dyadic_cover`: the dyadic interval cover of Lemma 4.1.
-/

namespace Chazelle.Cost

public section

/-! ### Chains in grade `g` -/

/-- A *chain in grade `g`* of the curve `v_1, …, v_n`, `n = 2^p + 1` (Chazelle p. 516): the
subcurve `v_a, …, v_b` with `a - 1` a multiple of `2^g`, `b - a = 2^g`, inside `[1, 2^p + 1]`. -/
def IsGradeChain (p g a b : ℕ) : Prop :=
  1 ≤ a ∧ 2 ^ g ∣ a - 1 ∧ b = a + 2 ^ g ∧ b ≤ 2 ^ p + 1

/-- The starting vertices `a = k · 2^g + 1`, `k < 2^(p-g)`, of the grade-`g` chains. -/
def gradeChainStarts (p g : ℕ) : Finset ℕ :=
  (Finset.range (2 ^ (p - g))).image (fun k => k * 2 ^ g + 1)

/-- (i) A grade-`g` chain `v_a, …, v_b` has `b - a + 1 = 2^g + 1` vertices. -/
theorem gradeChain_numVertices {p g a b : ℕ} (h : IsGradeChain p g a b) :
    b - a + 1 = 2 ^ g + 1 := by
  obtain ⟨-, -, rfl, -⟩ := h
  rw [Nat.add_sub_cancel_left]

/-- Membership in `gradeChainStarts` characterises the grade-`g` chains (for `g ≤ p`). -/
theorem mem_gradeChainStarts {p g a : ℕ} (hg : g ≤ p) :
    a ∈ gradeChainStarts p g ↔ IsGradeChain p g a (a + 2 ^ g) := by
  have hpow : 2 ^ p = 2 ^ (p - g) * 2 ^ g := by
    rw [← pow_add, Nat.sub_add_cancel hg]
  have hpos : 0 < 2 ^ g := Nat.two_pow_pos g
  unfold gradeChainStarts IsGradeChain
  rw [Finset.mem_image]
  constructor
  · rintro ⟨k, hk, rfl⟩
    rw [Finset.mem_range] at hk
    refine ⟨by omega, ⟨k, by rw [Nat.add_sub_cancel, Nat.mul_comm]⟩, rfl, ?_⟩
    have : (k + 1) * 2 ^ g ≤ 2 ^ (p - g) * 2 ^ g := Nat.mul_le_mul_right _ hk
    rw [hpow]
    nlinarith
  · rintro ⟨ha, ⟨k, hk⟩, -, hb⟩
    refine ⟨k, ?_, by rw [Nat.mul_comm, ← hk]; omega⟩
    rw [Finset.mem_range]
    have h0 : 2 ^ g * k + 2 ^ g ≤ 2 ^ p := by omega
    have h1 : (k + 1) * 2 ^ g ≤ 2 ^ (p - g) * 2 ^ g := by
      rw [← hpow]; linarith
    exact Nat.lt_of_succ_le (Nat.le_of_mul_le_mul_right h1 hpos)

/-- (ii) There are exactly `2^(p-g)` chains in grade `g` (for `g ≤ p`). -/
theorem card_gradeChainStarts (p g : ℕ) : (gradeChainStarts p g).card = 2 ^ (p - g) := by
  unfold gradeChainStarts
  rw [Finset.card_image_of_injective _ ?_, Finset.card_range]
  intro k₁ k₂ h
  have hpos : 0 < 2 ^ g := Nat.two_pow_pos g
  simp only at h
  exact Nat.eq_of_mul_eq_mul_right hpos (by omega)

/-- (iii) There are no chains in grade `g > p`; so the grades are `0, …, p`. -/
theorem no_gradeChain_of_lt {p g a b : ℕ} (hg : p < g) : ¬ IsGradeChain p g a b := by
  rintro ⟨ha, -, rfl, hb⟩
  have : 2 ^ p < 2 ^ g := Nat.pow_lt_pow_right (by norm_num) hg
  have := Nat.two_pow_pos p
  omega

/-! ### Consecutive chain covers -/

/-- `DyadicCover p a L b`: the vertex interval `[a, b]` is the concatenation of consecutive
chains of the grades listed (left to right) in `L`, each a grade chain of `P`
(`n = 2^p + 1`). -/
inductive DyadicCover (p : ℕ) : ℕ → List ℕ → ℕ → Prop
  | nil (a : ℕ) : DyadicCover p a [] a
  | cons {a g : ℕ} {L : List ℕ} {b : ℕ} :
      IsGradeChain p g a (a + 2 ^ g) → DyadicCover p (a + 2 ^ g) L b → DyadicCover p a (g :: L) b

/-- The end vertex of a chain cover: `b = a + Σ_{g ∈ L} 2^g`. -/
theorem DyadicCover.end_eq {p a b : ℕ} {L : List ℕ} (h : DyadicCover p a L b) :
    b = a + (L.map (fun g => 2 ^ g)).sum := by
  induction h with
  | nil a => simp
  | cons _ _ ih =>
    rw [ih, List.map_cons, List.sum_cons]
    omega

/-- Offset version of `DyadicCover` (offset `x = a - 1`), without the upper bound `2^p + 1`. -/
inductive AlignedPath : ℕ → List ℕ → ℕ → Prop
  | nil (x : ℕ) : AlignedPath x [] x
  | cons {x g : ℕ} {L : List ℕ} {y : ℕ} :
      2 ^ g ∣ x → AlignedPath (x + 2 ^ g) L y → AlignedPath x (g :: L) y

theorem AlignedPath.le {x y : ℕ} {L : List ℕ} (h : AlignedPath x L y) : x ≤ y := by
  induction h with
  | nil => exact le_rfl
  | cons _ _ ih => omega

theorem AlignedPath.append {x y z : ℕ} {L L' : List ℕ} (h : AlignedPath x L y)
    (h' : AlignedPath y L' z) : AlignedPath x (L ++ L') z := by
  induction h with
  | nil => simpa using h'
  | cons hd _ ih => exact AlignedPath.cons hd (ih h')

theorem AlignedPath.single {x g : ℕ} (hd : 2 ^ g ∣ x) : AlignedPath x [g] (x + 2 ^ g) :=
  AlignedPath.cons hd (AlignedPath.nil _)

/-- Transfer from offsets to vertex indices. -/
theorem AlignedPath.toDyadicCover {p x y : ℕ} {L : List ℕ} (h : AlignedPath x L y)
    (hy : y + 1 ≤ 2 ^ p + 1) : DyadicCover p (x + 1) L (y + 1) := by
  induction h with
  | nil x => exact DyadicCover.nil _
  | @cons x g L y hd hpath ih =>
    have hle := hpath.le
    have e : x + 2 ^ g + 1 = x + 1 + 2 ^ g := by omega
    refine DyadicCover.cons ⟨by omega, by simpa using hd, rfl, by omega⟩ ?_
    rw [← e]
    exact ih hy

/-- Right cover: if `2^g ∣ m` and `y - m < 2^(g+1)`, then `[m, y]` is a concatenation of aligned
dyadic pieces of grades `≤ g`, at most one per grade (the binary expansion of `y - m`). -/
theorem right_cover (g : ℕ) : ∀ m y : ℕ, 2 ^ g ∣ m → m ≤ y → y - m < 2 ^ (g + 1) →
    ∃ L : List ℕ, AlignedPath m L y ∧ (∀ h ∈ L, h ≤ g) ∧ (∀ h, L.count h ≤ 1) ∧
      L.length ≤ g + 1 := by
  induction g with
  | zero =>
    intro m y _ hmy hlt
    rcases Nat.lt_or_ge (y - m) 1 with h1 | h1
    · have : y = m := by omega
      subst this
      exact ⟨[], AlignedPath.nil _, by simp, by simp, by simp⟩
    · have : y = m + 2 ^ 0 := by simp at hlt ⊢; omega
      subst this
      refine ⟨[0], AlignedPath.single (by simp), by simp, ?_, by simp⟩
      intro h
      simp only [List.count_singleton]
      split_ifs <;> omega
  | succ g ih =>
    intro m y hdvd hmy hlt
    have hP0 := Nat.two_pow_pos g
    have hP1 := Nat.two_pow_pos (g + 1)
    have hdvd' : 2 ^ g ∣ m := (pow_dvd_pow 2 (Nat.le_succ g)).trans hdvd
    rcases Nat.lt_or_ge (y - m) (2 ^ (g + 1)) with h1 | h1
    · obtain ⟨L, hL, hle, hc, hlen⟩ := ih m y hdvd' hmy h1
      exact ⟨L, hL, fun h hh => Nat.le_succ_of_le (hle h hh), hc, by omega⟩
    · have hp : 2 ^ (g + 1 + 1) = 2 ^ (g + 1) + 2 ^ (g + 1) := by rw [Nat.pow_succ]; omega
      have hd2 : 2 ^ g ∣ m + 2 ^ (g + 1) :=
        Nat.dvd_add hdvd' (pow_dvd_pow 2 (Nat.le_succ g))
      obtain ⟨L, hL, hle, hc, hlen⟩ :=
        ih (m + 2 ^ (g + 1)) y hd2 (by omega) (by omega)
      refine ⟨(g + 1) :: L, AlignedPath.cons hdvd hL, ?_, ?_, by simp; omega⟩
      · intro h hh
        rcases List.mem_cons.mp hh with rfl | hh
        · exact le_rfl
        · exact Nat.le_succ_of_le (hle h hh)
      · intro h
        have hnot : (g + 1) ∉ L := fun hm => by have := hle _ hm; omega
        rw [List.count_cons]
        by_cases hh : h = g + 1
        · subst hh
          rw [List.count_eq_zero.mpr hnot]
          simp
        · have := hc h
          simp only [beq_iff_eq]
          split_ifs with h' <;> omega

/-- Left cover: if `2^g ∣ m` and `m - x < 2^(g+1)`, then `[x, m]` is a concatenation of aligned
dyadic pieces of grades `≤ g`, at most one per grade. -/
theorem left_cover (g : ℕ) : ∀ x m : ℕ, 2 ^ g ∣ m → x ≤ m → m - x < 2 ^ (g + 1) →
    ∃ L : List ℕ, AlignedPath x L m ∧ (∀ h ∈ L, h ≤ g) ∧ (∀ h, L.count h ≤ 1) ∧
      L.length ≤ g + 1 := by
  induction g with
  | zero =>
    intro x m _ hxm hlt
    rcases Nat.lt_or_ge (m - x) 1 with h1 | h1
    · have : m = x := by omega
      subst this
      exact ⟨[], AlignedPath.nil _, by simp, by simp, by simp⟩
    · have : m = x + 2 ^ 0 := by simp at hlt ⊢; omega
      subst this
      refine ⟨[0], AlignedPath.single (by simp), by simp, ?_, by simp⟩
      intro h
      simp only [List.count_singleton]
      split_ifs <;> omega
  | succ g ih =>
    intro x m hdvd hxm hlt
    have hP0 := Nat.two_pow_pos g
    have hP1 := Nat.two_pow_pos (g + 1)
    have hdvd' : 2 ^ g ∣ m := (pow_dvd_pow 2 (Nat.le_succ g)).trans hdvd
    rcases Nat.lt_or_ge (m - x) (2 ^ (g + 1)) with h1 | h1
    · obtain ⟨L, hL, hle, hc, hlen⟩ := ih x m hdvd' hxm h1
      exact ⟨L, hL, fun h hh => Nat.le_succ_of_le (hle h hh), hc, by omega⟩
    · have hp : 2 ^ (g + 1 + 1) = 2 ^ (g + 1) + 2 ^ (g + 1) := by rw [Nat.pow_succ]; omega
      set m' := m - 2 ^ (g + 1) with hm'
      have hmm : m = m' + 2 ^ (g + 1) := by omega
      have hd1 : 2 ^ (g + 1) ∣ m' := by
        rw [hm']
        exact Nat.dvd_sub hdvd dvd_rfl
      have hd2 : 2 ^ g ∣ m' := (pow_dvd_pow 2 (Nat.le_succ g)).trans hd1
      obtain ⟨L, hL, hle, hc, hlen⟩ := ih x m' hd2 (by omega) (by omega)
      refine ⟨L ++ [g + 1], ?_, ?_, ?_, by simp; omega⟩
      · rw [hmm]
        exact hL.append (AlignedPath.single hd1)
      · intro h hh
        rcases List.mem_append.mp hh with hh | hh
        · exact Nat.le_succ_of_le (hle h hh)
        · rw [List.mem_singleton] at hh
          omega
      · intro h
        have hnot : (g + 1) ∉ L := fun hm => by have := hle _ hm; omega
        by_cases hh : h = g + 1
        · subst hh
          simp [List.count_append, List.count_eq_zero.mpr hnot]
        · rw [List.count_append, List.count_eq_zero.mpr (show h ∉ [g + 1] by simp [hh])]
          simpa using hc h

/-- Splitting `[x, y]` at the first multiple `m` of `2^t` beyond `x`, when `m ≤ y`. -/
theorem split_cover (t x y : ℕ) (hy : y - x ≤ 2 ^ (t + 1))
    (hm : 2 ^ t * (x / 2 ^ t) + 2 ^ t ≤ y) :
    ∃ L : List ℕ, AlignedPath x L y ∧ (∀ h ∈ L, h < t + 1) ∧ (∀ h, L.count h ≤ 2) ∧
      L.length ≤ 2 * (t + 1) := by
  have hdm := Nat.div_add_mod x (2 ^ t)
  have hmod := Nat.mod_lt x (Nat.two_pow_pos t)
  set A := 2 ^ t * (x / 2 ^ t) with hA
  set m := A + 2 ^ t with hm_def
  have hdvd : 2 ^ t ∣ m := Nat.dvd_add (dvd_mul_right _ _) dvd_rfl
  have hp : 2 ^ (t + 1) = 2 ^ t + 2 ^ t := by rw [Nat.pow_succ]; omega
  have hP0 := Nat.two_pow_pos t
  have hP1 := Nat.two_pow_pos (t + 1)
  obtain ⟨L₁, h₁, hle₁, hc₁, hlen₁⟩ := left_cover t x m hdvd (by omega) (by omega)
  obtain ⟨L₂, h₂, hle₂, hc₂, hlen₂⟩ := right_cover t m y hdvd hm (by omega)
  refine ⟨L₁ ++ L₂, h₁.append h₂, ?_, ?_, by simp; omega⟩
  · intro h hh
    rcases List.mem_append.mp hh with hh | hh
    · exact Nat.lt_succ_of_le (hle₁ h hh)
    · exact Nat.lt_succ_of_le (hle₂ h hh)
  · intro h
    rw [List.count_append]
    have := hc₁ h
    have := hc₂ h
    omega

/-- Dyadic cover in offsets: for every `t`, an interval `[x, y]` with `y - x ≤ 2^(t+1)` is a
concatenation of aligned dyadic pieces of grades `< t + 1`, at most two per grade, at most
`2(t+1)` pieces. -/
theorem offset_cover (t : ℕ) : ∀ x y : ℕ, x ≤ y → y - x ≤ 2 ^ (t + 1) →
    ∃ L : List ℕ, AlignedPath x L y ∧ (∀ h ∈ L, h < t + 1) ∧ (∀ h, L.count h ≤ 2) ∧
      L.length ≤ 2 * (t + 1) := by
  induction t with
  | zero =>
    intro x y hxy hy
    by_cases hm : 2 ^ 0 * (x / 2 ^ 0) + 2 ^ 0 ≤ y
    · exact split_cover 0 x y hy hm
    · have : y = x := by simp at hm; omega
      subst this
      exact ⟨[], AlignedPath.nil _, by simp, by simp, by simp⟩
  | succ t ih =>
    intro x y hxy hy
    have hP0 := Nat.two_pow_pos (t + 1)
    have hP1 := Nat.two_pow_pos (t + 1 + 1)
    have hp : 2 ^ (t + 1 + 1) = 2 ^ (t + 1) + 2 ^ (t + 1) := by rw [Nat.pow_succ]; omega
    by_cases hm : 2 ^ (t + 1) * (x / 2 ^ (t + 1)) + 2 ^ (t + 1) ≤ y
    · exact split_cover (t + 1) x y hy hm
    · have hdm := Nat.div_add_mod x (2 ^ (t + 1))
      have hmod := Nat.mod_lt x (Nat.two_pow_pos (t + 1))
      obtain ⟨L, hL, hle, hc, hlen⟩ := ih x y hxy (by omega)
      exact ⟨L, hL, fun h hh => Nat.lt_succ_of_lt (hle h hh), hc, by omega⟩

/-- **Dyadic interval cover (Chazelle, proof of Lemma 4.1, p. 517).**  Let `n = 2^p + 1` and
`λ ≥ 1`.  Every portion `D = v_a, …, v_b` of `P` with `1 ≤ a ≤ b ≤ 2^p + 1` and `b - a ≤ 2^λ`
(in the paper `2^(λ-1) < b - a ≤ 2^λ`) is the concatenation of `j ≤ 2λ` consecutive chains
`D_1, …, D_j` in grades less than `λ`, with at most two chains per grade. -/
theorem dyadic_cover (p lam a b : ℕ) (hlam : 1 ≤ lam) (ha : 1 ≤ a) (hab : a ≤ b)
    (hb : b ≤ 2 ^ p + 1) (hlen : b - a ≤ 2 ^ lam) :
    ∃ L : List ℕ, DyadicCover p a L b ∧ (∀ g ∈ L, g < lam) ∧ (∀ g, L.count g ≤ 2) ∧
      L.length ≤ 2 * lam := by
  obtain ⟨t, rfl⟩ : ∃ t, lam = t + 1 := ⟨lam - 1, by omega⟩
  have := Nat.two_pow_pos p
  have := Nat.two_pow_pos (t + 1)
  obtain ⟨L, hL, hle, hc, hlen'⟩ := offset_cover t (a - 1) (b - 1) (by omega) (by omega)
  refine ⟨L, ?_, hle, hc, hlen'⟩
  have h := hL.toDyadicCover (p := p) (by omega)
  rwa [Nat.sub_add_cancel ha, Nat.sub_add_cancel (by omega)] at h

end

end Chazelle.Cost
