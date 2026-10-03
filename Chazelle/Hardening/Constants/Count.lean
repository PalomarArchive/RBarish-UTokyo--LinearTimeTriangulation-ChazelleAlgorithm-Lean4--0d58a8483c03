module

public import Chazelle.Hardening.Constants.Shape

/-!
# Size of the constants, part 2: the chord-count constants of the down phase

The chord-count bound of level `λ` is `cnt A B λ` (`DownPhaseMathCount.lean`) with
`A = 2^(regCap+4) = 2^134` and `B = 1120 (regCap + 2) = 147840`.  Here
`cntL A B = ⌈log₂ (2^137 · 591361)⌉ = 157`, so the threshold is `cntLam A B = 4005`, and
`cntMax A B = G^[4005] base` with `G x = c₁ x + A (1 + 2B)`, `c₁ = 2A + 8AB = 2^135 · 591361`,
`base = 8AB + A + 2520`.  We show

* `c₁^n · x ≤ G^[n] x ≤ (c₁ + 1)^n · x` (`cb_iter_ge`, `cb_iter_le`);
* `cntMax ≤ ∑ λ < N, cnt λ ≤ 2 cntMax` for `1 ≤ N ≤ 2A` (`cb_sum_cnt_bounds`): the level `0` term
  is `cntMax`, every other term is at most `G^[4004] base ≤ cntMax / c₁`;
* `2^540809 · 1182721 · 591361^4005 ≤ cbM ≤ 2^540809 · 1182722 · 591362^4005`
  (`cbM_bounds`), i.e. `log₂ cbM ≈ 617 619.8`;
* `cbM ≤ cbCc ≤ 2 cbM` (`cbCc_bounds`).

Nothing here evaluates a large power: the iterate is bounded by induction, and the powers
`(2^135)^4005` are rewritten by `pow_mul` only.
-/

namespace Chazelle.Hardening.Program

open Chazelle Chazelle.Core Chazelle.Core.DownMath

public section

/-! ## One step and its iterates -/

theorem cb_cntG_ge (A B x : ℕ) : (2 * A + 8 * A * B) * x ≤ cntG A B x := by
  unfold cntG
  have : (2 * A + 8 * A * B) * x = 2 * A * x + 8 * A * B * x := by ring
  omega

theorem cb_cntG_le (A B x : ℕ) (hx : A + 2 * A * B ≤ x) :
    cntG A B x ≤ (2 * A + 8 * A * B + 1) * x := by
  unfold cntG
  have : (2 * A + 8 * A * B + 1) * x = 2 * A * x + 8 * A * B * x + x := by ring
  omega

theorem cb_two_mul_le_cntG (A B x : ℕ) : 2 * A * x ≤ cntG A B x := by
  unfold cntG
  omega

theorem cb_iter_ge (A B n x : ℕ) : (2 * A + 8 * A * B) ^ n * x ≤ (cntG A B)^[n] x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', pow_succ]
    calc (2 * A + 8 * A * B) ^ n * (2 * A + 8 * A * B) * x
        = (2 * A + 8 * A * B) * ((2 * A + 8 * A * B) ^ n * x) := by ring
      _ ≤ (2 * A + 8 * A * B) * ((cntG A B)^[n] x) := Nat.mul_le_mul_left _ ih
      _ ≤ cntG A B ((cntG A B)^[n] x) := cb_cntG_ge A B _

theorem cb_iter_le {A : ℕ} (hA : 1 ≤ A) (B n x : ℕ) (hx : A + 2 * A * B ≤ x) :
    (cntG A B)^[n] x ≤ (2 * A + 8 * A * B + 1) ^ n * x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', pow_succ]
    have hy : A + 2 * A * B ≤ (cntG A B)^[n] x :=
      hx.trans (iterate_le_iterate hA B x (Nat.zero_le n))
    calc cntG A B ((cntG A B)^[n] x)
        ≤ (2 * A + 8 * A * B + 1) * ((cntG A B)^[n] x) := cb_cntG_le A B _ hy
      _ ≤ (2 * A + 8 * A * B + 1) * ((2 * A + 8 * A * B + 1) ^ n * x) :=
          Nat.mul_le_mul_left _ ih
      _ = (2 * A + 8 * A * B + 1) ^ n * (2 * A + 8 * A * B + 1) * x := by ring

/-! ## The sum over the levels -/

/-- **The sum of the count constants is between `cntMax` and `2 cntMax`.** -/
theorem cb_sum_cnt_bounds {A B N : ℕ} (hA : 1 ≤ A) (hL : 1 ≤ cntLam A B) (hN : 1 ≤ N)
    (hN2 : N ≤ 2 * A) :
    cntMax A B ≤ ∑ i ∈ Finset.range N, cnt A B i ∧
      ∑ i ∈ Finset.range N, cnt A B i ≤ 2 * cntMax A B := by
  have h0 : cnt A B 0 = cntMax A B := by
    unfold cnt cntMax
    split_ifs with h
    · omega
    · rw [Nat.sub_zero]
  obtain ⟨L, hLe⟩ : ∃ L, cntLam A B = L + 1 := ⟨cntLam A B - 1, by omega⟩
  have hi : ∀ i, cnt A B (i + 1) ≤ (cntG A B)^[L] (cntBase A B) := by
    intro i
    unfold cnt
    split_ifs with h
    · exact iterate_le_iterate hA B _ (Nat.zero_le L)
    · exact iterate_le_iterate hA B _ (by omega)
  have hM : cntMax A B = cntG A B ((cntG A B)^[L] (cntBase A B)) := by
    unfold cntMax
    rw [hLe, Function.iterate_succ_apply']
  have hG : 2 * A * (cntG A B)^[L] (cntBase A B) ≤ cntMax A B := by
    rw [hM]
    exact cb_two_mul_le_cntG A B _
  obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
  rw [Finset.sum_range_succ', h0]
  have hs : ∑ i ∈ Finset.range N', cnt A B (i + 1) ≤ N' * (cntG A B)^[L] (cntBase A B) := by
    calc ∑ i ∈ Finset.range N', cnt A B (i + 1)
        ≤ ∑ _i ∈ Finset.range N', (cntG A B)^[L] (cntBase A B) :=
          Finset.sum_le_sum fun i _ => hi i
      _ = N' * (cntG A B)^[L] (cntBase A B) := by
          rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
  have hN' : N' * (cntG A B)^[L] (cntBase A B) ≤ 2 * A * (cntG A B)^[L] (cntBase A B) :=
    Nat.mul_le_mul_right _ (by omega)
  constructor <;> omega

/-! ## The values at `A = 2^134`, `B = 147840` -/

theorem cb_regA : (2 : ℕ) ^ (DrvR.regCap + 4) = 2 ^ 134 := by
  norm_num [DrvR.regCap]

theorem cb_regB : 1120 * (DrvR.regCap + 2) = 147840 := by
  norm_num [DrvR.regCap]

/-- `cntL = 157`, so the threshold level is `4005`. -/
theorem cb_cntLam : cntLam (2 ^ 134) 147840 = 4005 := by
  have h : Nat.clog 2 (8 * 2 ^ 134 + 32 * 2 ^ 134 * 147840) = 157 := by
    apply le_antisymm
    · exact Nat.clog_le_of_le_pow (by norm_num)
    · exact (Nat.lt_clog_iff_pow_lt (by norm_num)).2 (by norm_num)
  unfold cntLam cntL
  simp only [h]

theorem cb_c1 : 2 * 2 ^ 134 + 8 * 2 ^ 134 * 147840 = 2 ^ 135 * 591361 := by norm_num

theorem cb_c1' : 2 * 2 ^ 134 + 8 * 2 ^ 134 * 147840 + 1 ≤ 2 ^ 135 * 591362 := by norm_num

theorem cb_base_ge : 2 ^ 134 * 1182721 ≤ cntBase (2 ^ 134) 147840 := by
  unfold cntBase; norm_num

theorem cb_base_le : cntBase (2 ^ 134) 147840 ≤ 2 ^ 134 * 1182722 := by
  unfold cntBase; norm_num

/-- `(2^135 · c)^4005 = 2^540675 · c^4005`, by rewriting only. -/
theorem cb_pow4005 (c : ℕ) : (2 ^ 135 * c) ^ 4005 = 2 ^ 540675 * c ^ 4005 := by
  rw [mul_pow, ← pow_mul, show 135 * 4005 = 540675 by norm_num]

theorem cb_aux_lo {P R b X : ℕ} (h : P * R * b ≤ X) (hb : 2 ^ 134 * 1182721 ≤ b) :
    P * 2 ^ 134 * (1182721 * R) ≤ X :=
  calc P * 2 ^ 134 * (1182721 * R) = P * R * (2 ^ 134 * 1182721) := by ring
    _ ≤ P * R * b := Nat.mul_le_mul_left _ hb
    _ ≤ X := h

theorem cb_aux_hi (P R : ℕ) : P * R * (2 ^ 134 * 1182722) = P * 2 ^ 134 * (1182722 * R) := by
  ring

/-- **The bound `cntMax` of the chord counts**: `log₂ cbM ≈ 617 619.8`. -/
theorem cbM_bounds :
    2 ^ 540809 * (1182721 * 591361 ^ 4005) ≤ cbM ∧
      cbM ≤ 2 ^ 540809 * (1182722 * 591362 ^ 4005) := by
  have e : cbM = (cntG (2 ^ 134) 147840)^[4005] (cntBase (2 ^ 134) 147840) := by
    unfold cbM cntMax
    rw [cb_regA, cb_regB, cb_cntLam]
  have hsplit : (2 : ℕ) ^ 540809 = 2 ^ 540675 * 2 ^ 134 :=
    (congrArg (fun n => (2 : ℕ) ^ n) (by norm_num : 540809 = 540675 + 134)).trans (pow_add _ _ _)
  rewrite [e]
  constructor
  · have h := cb_iter_ge (2 ^ 134) 147840 4005 (cntBase (2 ^ 134) 147840)
    rw [cb_c1, cb_pow4005] at h
    rewrite [hsplit]
    exact cb_aux_lo h cb_base_ge
  · have h := cb_iter_le (A := 2 ^ 134) (cb_one_le_two_pow _) 147840 4005
      (cntBase (2 ^ 134) 147840) (by unfold cntBase; norm_num)
    refine h.trans ?_
    calc (2 * 2 ^ 134 + 8 * 2 ^ 134 * 147840 + 1) ^ 4005 * cntBase (2 ^ 134) 147840
        ≤ (2 ^ 135 * 591362) ^ 4005 * (2 ^ 134 * 1182722) :=
          Nat.mul_le_mul (cb_pow_le_pow_left cb_c1' _) cb_base_le
      _ = 2 ^ 540809 * (1182722 * 591362 ^ 4005) := by rw [cb_pow4005, hsplit]; exact cb_aux_hi _ _

/-- **The sum of the count constants over the `2^30 + 3` levels** is between `cbM` and
`2 cbM`. -/
theorem cbCc_bounds : cbM ≤ cbCc ∧ cbCc ≤ 2 * cbM := by
  have hN : Max.max 16 (2 ^ 30 + 2 + 1) = 2 ^ 30 + 3 := by norm_num
  have e : cbCc = ∑ i ∈ Finset.range (2 ^ 30 + 3), cnt (2 ^ 134) 147840 i := by
    unfold cbCc
    rw [hN]
    refine Finset.sum_congr rfl fun i _ => ?_
    show cnt (2 ^ (DrvR.regCap + 4)) (1120 * (DrvR.regCap + 2)) i = _
    rw [cb_regA, cb_regB]
  have eM : cbM = cntMax (2 ^ 134) 147840 := by
    unfold cbM
    rw [cb_regA, cb_regB]
  rewrite [e, eM]
  exact cb_sum_cnt_bounds (cb_one_le_two_pow _) (by rw [cb_cntLam]; norm_num) (by norm_num)
    (by norm_num)

/-- `cbM` is at least the base count `2520`. -/
theorem cbM_ge : 2520 ≤ cbM := by
  have eM : cbM = cntMax (2 ^ 134) 147840 := by
    unfold cbM
    rw [cb_regA, cb_regB]
  rewrite [eM]
  have h := iterate_le_iterate (A := 2 ^ 134) (cb_one_le_two_pow _) 147840
    (cntBase (2 ^ 134) 147840) (Nat.zero_le (cntLam (2 ^ 134) 147840))
  have hb : 2520 ≤ cntBase (2 ^ 134) 147840 := by unfold cntBase; norm_num
  exact hb.trans h

end

end Chazelle.Hardening.Program
