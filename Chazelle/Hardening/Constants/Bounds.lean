module

public import Chazelle.Hardening.Constants.Parts
public import Chazelle.Hardening.Constants.Numerals

/-!
# Size of the constants: certified bounds on `chazelleC` and `chazelleK`

The step and word constants of the named program (`Chazelle/Hardening/Program/Defs.lean`) are

* `2^(2^31 + 617673) ≤ chazelleC < 2^(2^31 + 617675)` (`chazelleC_log_bounds`);
* `2^(2^31 + 617672) ≤ chazelleK < 2^(2^31 + 617674)` (`chazelleK_log_bounds`).

So `chazelleC` has about `log₁₀ 2 · (2^31 + 617674) ≈ 6.466 · 10^8` decimal digits (the bounds
give exactly 646 642 932, for `chazelleK` as well).  The dominant exponent is `2^31`, not `2^30`.  The top-level constant `topK κR κS κD κB Cc Γ` of the down phase
(Lemma 3.5) contains `κR (3 Cc + 1)(5Γ + 9)(Γ + 3)` with `Γ = 2^(2^30+15)`, so it has the factor
`Γ² = 2^(2^31+30)`.  The remaining `617 643` bits come from:

* `Cc = ∑ λ < 2^30+3, lvCnt λ ∈ [cntMax, 2 cntMax]`, where `cntMax = G^[4005] base ≈ 2^617620`.
  The count map `G` multiplies by `2^135 · 591361 ≈ 2^154.17` at each of the `4005` levels below
  the contraction threshold;
* `60 κR = 60 · 242590 ≈ 2^23.8` (`4 · 15`: the factor `4` of the read guards, `15` from
  `3 · 5`).

Everything else is negligible: the up phase is `≤ 10^102 · 2^4144`, and the potential constant
of the down phase is `≤ 10^136 · cntMax · 2^2230816`.

The bound `chazelleC < 2^(2^31)`, which the cap `Γ = 2^(2^30+15)` might suggest, is **false**.
We prove its negation,
`2^(2^31) < chazelleC`, and the true crude bounds `2^(2^30) ≤ chazelleC < 2^(2^32)`; the same
holds for `chazelleK`.

These are bounds on the **constants of the proof**, not on the program's real running time.  The
22-gon run takes about 5.6 · 10^6 steps (about 245 000 per vertex).

No proof here evaluates a tower, and no numeral above about 2800 bits is computed
(`Constants/Numerals.lean`).
-/

namespace Chazelle.Hardening.Program

open Chazelle Chazelle.Core

public section

/-! ## Assembly on variables -/

/-- The arithmetic of the final bounds, on variables: `C = 4 (T + S) + 1`,
`K = 2 (T + S) - 19896`, `15 Q ≤ T ≤ 16 Q`, `4 S + 1 ≤ Q`, `Q = 242590 · Cc · W`,
`M ≤ Cc ≤ 2 M`, `V E₁ ≤ M ≤ V E₂`. -/
theorem cb_assemble {C K T S Q Cc M V W E1 E2 : ℕ}
    (hC : C = 4 * (T + S) + 1) (hK : K + 19896 = 2 * (T + S)) (hS0 : 10000 ≤ S)
    (hQ : Q = 242590 * Cc * W) (hT1 : 15 * Q ≤ T) (hT2 : T ≤ 16 * Q) (hS : 4 * S + 1 ≤ Q)
    (hCc1 : M ≤ Cc) (hCc2 : Cc ≤ 2 * M) (hM1 : V * E1 ≤ M) (hM2 : M ≤ V * E2) :
    60 * 242590 * E1 * (V * W) ≤ C ∧ C ≤ 130 * 242590 * E2 * (V * W) ∧
      30 * 242590 * E1 * (V * W) ≤ K ∧ K ≤ 66 * 242590 * E2 * (V * W) := by
  have hlo : 242590 * E1 * (V * W) ≤ Q := by
    rw [hQ]
    calc 242590 * E1 * (V * W) = 242590 * (V * E1) * W := by ring
      _ ≤ 242590 * Cc * W :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (hM1.trans hCc1))
  have hhi : Q ≤ 2 * (242590 * E2 * (V * W)) := by
    rw [hQ]
    have h2 : Cc ≤ 2 * (V * E2) := hCc2.trans (by omega)
    calc 242590 * Cc * W ≤ 242590 * (2 * (V * E2)) * W :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h2)
      _ = 2 * (242590 * E2 * (V * W)) := by ring
  have e60 : 60 * 242590 * E1 * (V * W) = 60 * (242590 * E1 * (V * W)) := by ring
  have e130 : 130 * 242590 * E2 * (V * W) = 65 * (2 * (242590 * E2 * (V * W))) := by ring
  have e30 : 30 * 242590 * E1 * (V * W) = 30 * (242590 * E1 * (V * W)) := by ring
  have e66 : 66 * 242590 * E2 * (V * W) = 33 * (2 * (242590 * E2 * (V * W))) := by ring
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

/-- **The four bounds** with explicit factors: `V = 2^540809`, `W = Γ² = 2^(2^31+30)`. -/
theorem cb_main :
    60 * 242590 * (1182721 * 591361 ^ 4005) * (2 ^ 540809 * 2 ^ (2 ^ 31 + 30)) ≤ chazelleC ∧
      chazelleC ≤ 130 * 242590 * (1182722 * 591362 ^ 4005) * (2 ^ 540809 * 2 ^ (2 ^ 31 + 30)) ∧
      30 * 242590 * (1182721 * 591361 ^ 4005) * (2 ^ 540809 * 2 ^ (2 ^ 31 + 30)) ≤ chazelleK ∧
      chazelleK ≤ 66 * 242590 * (1182722 * 591362 ^ 4005) * (2 ^ 540809 * 2 ^ (2 ^ 31 + 30)) := by
  -- the `omega` calls come first: their context must not contain a tower
  have hS0 : 10000 ≤ cbUp + DrvT.κT + 2 * cbPot + 1073752890 := by omega
  have hC : chazelleC = 4 * (cbTop + (cbUp + DrvT.κT + 2 * cbPot + 1073752890)) + 1 := by
    rewrite [chazelleC_eq_core, show (2 : ℕ) ^ 30 = 1073741824 by norm_num]
    omega
  have hK : chazelleK + 19896 = 2 * (cbTop + (cbUp + DrvT.κT + 2 * cbPot + 1073752890)) := by
    clear hC hS0
    rewrite [chazelleK_eq_core, show (2 : ℕ) ^ 30 = 1073741824 by norm_num]
    generalize cbUp = U
    generalize cbTop = T
    generalize cbPot = P
    generalize DrvT.κT = k
    omega
  have hQ : 242590 * cbCc * (2 ^ (2 ^ 30 + 15)) ^ 2 = 242590 * cbCc * 2 ^ (2 ^ 31 + 30) := by
    rewrite [cbΓ_sq]
    cb_syn_rfl
  exact cb_assemble hC hK hS0 hQ cbTop_bounds.1 cbTop_bounds.2 cb_S_le cbCc_bounds.1
    cbCc_bounds.2 cbM_bounds.1 cbM_bounds.2

theorem cb_VW_pos : 0 < (2 : ℕ) ^ 540809 * 2 ^ (2 ^ 31 + 30) :=
  Nat.mul_pos (cb_two_pow_pos _) (cb_two_pow_pos _)

/-! ## The bounds -/

theorem cb_pow3 (a b c : ℕ) : (2 : ℕ) ^ (a + (b + c)) = 2 ^ a * (2 ^ b * 2 ^ c) := by
  rw [pow_add, pow_add]

/-- **The size of the step constant**: `2^(2^31 + 617673) ≤ chazelleC < 2^(2^31 + 617675)`. -/
theorem chazelleC_log_bounds :
    2 ^ (2 ^ 31 + 617673) ≤ chazelleC ∧ chazelleC < 2 ^ (2 ^ 31 + 617675) := by
  obtain ⟨h1, h2, -, -⟩ := cb_main
  have e1 : (2 : ℕ) ^ (2 ^ 31 + 617673) = 2 ^ (76834 + (540809 + (2 ^ 31 + 30))) :=
    congrArg (fun n => (2 : ℕ) ^ n) (by norm_num)
  have e2 : (2 : ℕ) ^ (2 ^ 31 + 617675) = 2 ^ (76836 + (540809 + (2 ^ 31 + 30))) :=
    congrArg (fun n => (2 : ℕ) ^ n) (by norm_num)
  constructor
  · calc (2 : ℕ) ^ (2 ^ 31 + 617673)
        = 2 ^ 76834 * (2 ^ 540809 * 2 ^ (2 ^ 31 + 30)) := e1.trans (cb_pow3 _ _ _)
      _ ≤ _ := Nat.mul_le_mul_right _ cb_num1
      _ ≤ chazelleC := h1
  · calc chazelleC ≤ _ := h2
      _ < 2 ^ 76836 * (2 ^ 540809 * 2 ^ (2 ^ 31 + 30)) :=
          Nat.mul_lt_mul_of_pos_right cb_num2 cb_VW_pos
      _ = 2 ^ (2 ^ 31 + 617675) := (e2.trans (cb_pow3 _ _ _)).symm

/-- **The size of the word constant**: `2^(2^31 + 617672) ≤ chazelleK < 2^(2^31 + 617674)`. -/
theorem chazelleK_log_bounds :
    2 ^ (2 ^ 31 + 617672) ≤ chazelleK ∧ chazelleK < 2 ^ (2 ^ 31 + 617674) := by
  obtain ⟨-, -, h1, h2⟩ := cb_main
  have e1 : (2 : ℕ) ^ (2 ^ 31 + 617672) = 2 ^ (76833 + (540809 + (2 ^ 31 + 30))) :=
    congrArg (fun n => (2 : ℕ) ^ n) (by norm_num)
  have e2 : (2 : ℕ) ^ (2 ^ 31 + 617674) = 2 ^ (76835 + (540809 + (2 ^ 31 + 30))) :=
    congrArg (fun n => (2 : ℕ) ^ n) (by norm_num)
  constructor
  · calc (2 : ℕ) ^ (2 ^ 31 + 617672)
        = 2 ^ 76833 * (2 ^ 540809 * 2 ^ (2 ^ 31 + 30)) := e1.trans (cb_pow3 _ _ _)
      _ ≤ _ := Nat.mul_le_mul_right _ cb_num3
      _ ≤ chazelleK := h1
  · calc chazelleK ≤ _ := h2
      _ < 2 ^ 76835 * (2 ^ 540809 * 2 ^ (2 ^ 31 + 30)) :=
          Nat.mul_lt_mul_of_pos_right cb_num4 cb_VW_pos
      _ = 2 ^ (2 ^ 31 + 617674) := (e2.trans (cb_pow3 _ _ _)).symm

/-! ## Crude corollaries -/

theorem two_pow_two_pow_30_le_chazelleC : 2 ^ (2 ^ 30) ≤ chazelleC :=
  (cb_two_pow_le (by norm_num)).trans chazelleC_log_bounds.1

/-- The bound `chazelleC < 2^(2^31)` is false: `chazelleC` exceeds `2^(2^31)`. -/
theorem two_pow_two_pow_31_lt_chazelleC : 2 ^ (2 ^ 31) < chazelleC :=
  lt_of_lt_of_le (cb_two_pow_lt (by norm_num)) chazelleC_log_bounds.1

theorem chazelleC_lt_two_pow_two_pow_32 : chazelleC < 2 ^ (2 ^ 32) :=
  lt_of_lt_of_le chazelleC_log_bounds.2 (cb_two_pow_le (by norm_num))

theorem two_pow_two_pow_30_le_chazelleK : 2 ^ (2 ^ 30) ≤ chazelleK :=
  (cb_two_pow_le (by norm_num)).trans chazelleK_log_bounds.1

/-- The bound `chazelleK < 2^(2^31)` is false: `chazelleK` exceeds `2^(2^31)`. -/
theorem two_pow_two_pow_31_lt_chazelleK : 2 ^ (2 ^ 31) < chazelleK :=
  lt_of_lt_of_le (cb_two_pow_lt (by norm_num)) chazelleK_log_bounds.1

theorem chazelleK_lt_two_pow_two_pow_32 : chazelleK < 2 ^ (2 ^ 32) :=
  lt_of_lt_of_le chazelleK_log_bounds.2 (cb_two_pow_le (by norm_num))

end

end Chazelle.Hardening.Program
