module

public import Chazelle.Hardening.Constants.Shape

/-!
# Size of the constants, part 5: the numerals `591361^4005` and `591362^4005`

The final bounds compare `c · 591361^4005` (about 77 000 bits) with powers of two.  We never
evaluate these numbers: `591361^4005 = (591361^89)^45`, and `591361^89` (1707 bits) is bounded
by `2^1646 · R` with a 61-bit `R`; then `R^45` (2745 bits) is compared with a power of two.  The
largest numeral `norm_num` sees has about 2800 bits.  The truncation of `R` costs less than
`2^-55` in relative precision.
-/

namespace Chazelle.Hardening.Program

public section

theorem cb_chunk_lo {a e R : ℕ} (h : 2 ^ e * R ≤ a) (n : ℕ) : 2 ^ (e * n) * R ^ n ≤ a ^ n := by
  rewrite [pow_mul, ← mul_pow]
  exact cb_pow_le_pow_left h n

theorem cb_chunk_hi {a e R : ℕ} (h : a ≤ 2 ^ e * R) (n : ℕ) : a ^ n ≤ 2 ^ (e * n) * R ^ n := by
  rewrite [pow_mul, ← mul_pow]
  exact cb_pow_le_pow_left h n

theorem cb_lo_final {c1 c2 x y Q A : ℕ} (h2 : y ≤ c1 * c2 * Q) (h1 : x * Q ≤ A) :
    x * y ≤ c1 * (c2 * A) :=
  calc x * y ≤ x * (c1 * c2 * Q) := Nat.mul_le_mul_left _ h2
    _ = c1 * (c2 * (x * Q)) := by ring
    _ ≤ c1 * (c2 * A) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h1)

theorem cb_hi_final {c1 c2 x y Q A : ℕ} (h2 : c1 * c2 * Q < y) (h1 : A ≤ x * Q) (hx : 0 < x) :
    c1 * (c2 * A) < x * y :=
  calc c1 * (c2 * A) ≤ c1 * (c2 * (x * Q)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h1)
    _ = x * (c1 * c2 * Q) := by ring
    _ < x * y := Nat.mul_lt_mul_of_pos_left h2 hx

set_option exponentiation.threshold 3000 in
theorem cb_L1 : 2 ^ 1646 * 1583126511359535712 ≤ 591361 ^ 89 := by norm_num

set_option exponentiation.threshold 3000 in
theorem cb_U1 : 591362 ^ 89 ≤ 2 ^ 1646 * 1583364790081853967 := by norm_num

theorem cb_lo4005 : 2 ^ (1646 * 45) * 1583126511359535712 ^ 45 ≤ 591361 ^ 4005 := by
  have h := cb_chunk_lo cb_L1 45
  rewrite [← pow_mul, show 89 * 45 = 4005 by norm_num] at h
  exact h

theorem cb_hi4005 : 591362 ^ 4005 ≤ 2 ^ (1646 * 45) * 1583364790081853967 ^ 45 := by
  have h := cb_chunk_hi cb_U1 45
  rewrite [← pow_mul, show 89 * 45 = 4005 by norm_num] at h
  exact h

set_option exponentiation.threshold 3000 in
theorem cb_L2 : 2 ^ 2764 ≤ 60 * 242590 * 1182721 * 1583126511359535712 ^ 45 := by norm_num

set_option exponentiation.threshold 3000 in
theorem cb_L2K : 2 ^ 2763 ≤ 30 * 242590 * 1182721 * 1583126511359535712 ^ 45 := by norm_num

set_option exponentiation.threshold 3000 in
theorem cb_U2 : 130 * 242590 * 1182722 * 1583364790081853967 ^ 45 < 2 ^ 2766 := by norm_num

set_option exponentiation.threshold 3000 in
theorem cb_U2K : 66 * 242590 * 1182722 * 1583364790081853967 ^ 45 < 2 ^ 2765 := by norm_num

theorem cb_num1 : 2 ^ 76834 ≤ 60 * 242590 * (1182721 * 591361 ^ 4005) := by
  rewrite [show (76834 : ℕ) = 1646 * 45 + 2764 by norm_num, pow_add]
  exact cb_lo_final cb_L2 cb_lo4005

theorem cb_num3 : 2 ^ 76833 ≤ 30 * 242590 * (1182721 * 591361 ^ 4005) := by
  rewrite [show (76833 : ℕ) = 1646 * 45 + 2763 by norm_num, pow_add]
  exact cb_lo_final cb_L2K cb_lo4005

theorem cb_num2 : 130 * 242590 * (1182722 * 591362 ^ 4005) < 2 ^ 76836 := by
  rewrite [show (76836 : ℕ) = 1646 * 45 + 2766 by norm_num, pow_add]
  exact cb_hi_final cb_U2 cb_hi4005 (cb_two_pow_pos _)

theorem cb_num4 : 66 * 242590 * (1182722 * 591362 ^ 4005) < 2 ^ 76835 := by
  rewrite [show (76835 : ℕ) = 1646 * 45 + 2765 by norm_num, pow_add]
  exact cb_hi_final cb_U2K cb_hi4005 (cb_two_pow_pos _)

end

end Chazelle.Hardening.Program
