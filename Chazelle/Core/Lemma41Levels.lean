module

public import Mathlib.Data.Nat.Log
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

/-!
# WP-J, part 2: the levels of the balanced merge tree of Lemma 4.1

The `j` pieces of the cover are merged pairwise, level by level: level `t + 1` has
`lvlCount j (t + 1) = ⌈lvlCount j t / 2⌉` nodes; node `k` of level `t` covers the pieces
`[k 2^t, min ((k + 1) 2^t) j)` (`lvlLo`, `lvlHi`). After `⌈log₂ j⌉` levels one node is left
(`lvlCount_clog`), and `⌈log₂ j⌉ ≤ ⌈log₂ λ⌉ + 1` for `j ≤ 2λ` (`clog_le_of_le_two_mul`).
-/

namespace Chazelle.Core.L41

@[expose] public section

/-- The number of nodes of level `t`. -/
def lvlCount (j : ℕ) : ℕ → ℕ
  | 0 => j
  | t + 1 => (lvlCount j t + 1) / 2

/-- `lvlCount j t` is `⌈j / 2^t⌉`: `j ≤ c 2^t < j + 2^t`. -/
theorem lvlCount_bounds (j t : ℕ) :
    j ≤ lvlCount j t * 2 ^ t ∧ lvlCount j t * 2 ^ t < j + 2 ^ t := by
  induction t with
  | zero => simp [lvlCount]
  | succ t ih =>
    obtain ⟨h1, h2⟩ := ih
    set c := lvlCount j t with hc
    have e : lvlCount j (t + 1) = (c + 1) / 2 := rfl
    rw [e, pow_succ]
    have hd : c ≤ 2 * ((c + 1) / 2) ∧ 2 * ((c + 1) / 2) ≤ c + 1 := by omega
    constructor
    · calc j ≤ c * 2 ^ t := h1
        _ ≤ (2 * ((c + 1) / 2)) * 2 ^ t := Nat.mul_le_mul_right _ hd.1
        _ = (c + 1) / 2 * (2 ^ t * 2) := by ring
    · calc (c + 1) / 2 * (2 ^ t * 2) = (2 * ((c + 1) / 2)) * 2 ^ t := by ring
        _ ≤ (c + 1) * 2 ^ t := Nat.mul_le_mul_right _ hd.2
        _ = c * 2 ^ t + 2 ^ t := by ring
        _ < j + 2 ^ t + 2 ^ t := by omega
        _ = j + 2 ^ t * 2 := by ring

theorem one_le_lvlCount {j : ℕ} (hj : 1 ≤ j) (t : ℕ) : 1 ≤ lvlCount j t := by
  have h1 := (lvlCount_bounds j t).1
  rcases Nat.eq_zero_or_pos (lvlCount j t) with h | h
  · rw [h, zero_mul] at h1; omega
  · exact h

theorem lvlCount_le_one {j t : ℕ} (h : j ≤ 2 ^ t) : lvlCount j t ≤ 1 := by
  have h2 := (lvlCount_bounds j t).2
  by_contra hc
  have : 2 * 2 ^ t ≤ lvlCount j t * 2 ^ t := Nat.mul_le_mul_right _ (by omega)
  omega

/-- **After `⌈log₂ j⌉` levels one node is left.** -/
theorem lvlCount_clog {j : ℕ} (hj : 1 ≤ j) : lvlCount j (Nat.clog 2 j) = 1 := by
  have := lvlCount_le_one (Nat.le_pow_clog (by norm_num) j)
  have := one_le_lvlCount hj (Nat.clog 2 j)
  omega

/-- Before the last level there are at least two nodes. -/
theorem two_le_lvlCount {j t : ℕ} (ht : t < Nat.clog 2 j) : 2 ≤ lvlCount j t := by
  have h1 := (lvlCount_bounds j t).1
  have : 2 ^ t < j := by
    by_contra hc
    have := Nat.clog_le_of_le_pow (b := 2) (not_lt.mp hc)
    omega
  by_contra hc
  have : lvlCount j t * 2 ^ t ≤ 1 * 2 ^ t := Nat.mul_le_mul_right _ (by omega)
  omega

/-- **The merge depth**: `⌈log₂ j⌉ ≤ ⌈log₂ λ⌉ + 1` for `j ≤ 2λ`. -/
theorem clog_le_of_le_two_mul {j lam : ℕ} (hj : j ≤ 2 * lam) :
    Nat.clog 2 j ≤ Nat.clog 2 lam + 1 := by
  apply Nat.clog_le_of_le_pow
  have := Nat.le_pow_clog (b := 2) (by norm_num) lam
  rw [pow_succ]; omega

end

end Chazelle.Core.L41
