module

public import Chazelle.Cost.UpPhase

/-!
# The arithmetic of Lemma 3.6 (ray-shooting oracle via planar separators, §3.4)

Lemma 3.6 (p. 516): "Let `C` be a connected vertex-to-vertex piece of the input polygonal curve
`P` and let `m` be its number of vertices.  Let `S` be a normal-form `γ`-granular conformal
submap of `V(C)`.  Then it is possible to preprocess `S` in `O(m(log m)/γ + 1)` time so that
ray-shooting within `S` can be done in time `O(γ^(1/3) m^(2/3))`."

The derivation (pp. 513–516): `S*` has `μ ≤ K(m/γ + 1)` faces (Lemma 2.3), each with `O(γ)`
edges; a query scans naively the `O(μ^(2/3))` separator regions and one cluster of at most
`μ^(2/3)` regions (`O(γμ^(2/3))` each), plus an `O(log μ)` binary search; preprocessing is
`O(μ log m)`.  If `μ = 1` the query is naive, `O(m)`.

## Main results (explicit constants, real powers `Real.rpow`)
* `oracle_query_le`: `μ ≤ K(m/γ + 1)`, `0 < γ ≤ m` ⟹ `γ μ^(2/3) ≤ (2K)^(2/3) γ^(1/3) m^(2/3)`.
* `clog_le_eight_rpow`: `⌈log₂ μ⌉ ≤ 8 μ^(2/3)` (the binary search is dominated).
* `oracle_query_total_le`: `2γμ^(2/3) + ⌈log₂ μ⌉ ≤ 10 (2K)^(2/3) γ^(1/3) m^(2/3)` for `γ ≥ 1`.
* `oracle_naive_le`: if `m ≤ K γ` (the case `μ = 1`: one face with `O(γ)` edges) then
  `m ≤ K^(1/3) γ^(1/3) m^(2/3)`.
* `oracle_prep_le`: `μ L ≤ 2K · m L / γ` for `L ≥ 0` (preprocessing `O(μ log m) = O(m log m/γ)`).
* `oracle_chain_cost_le`: in Lemma 4.1, shooting toward a chain of grade `μ ≤ ⌈βλ⌉ + 11` (with
  the revised granularity `γ ≤ 1201 · 2^⌈βμ⌉`, `m = 2^μ + 1`) costs
  `γ^(1/3) m^(2/3) ≤ 11264 · 2^(β²λ/3 + 2βλ/3)` (consolidated revision, design doc §10).
-/

namespace Chazelle.Cost

public section

/-- **Lemma 3.6, query arithmetic (p. 516).**  If `0 < γ ≤ m`, `K ≥ 0` and
`0 ≤ μ ≤ K (m/γ + 1)`, then `γ μ^(2/3) ≤ (2K)^(2/3) γ^(1/3) m^(2/3)`. -/
theorem oracle_query_le {γ m μ K : ℝ} (hγ : 0 < γ) (hγm : γ ≤ m) (hμ0 : 0 ≤ μ) (hK : 0 ≤ K)
    (hμ : μ ≤ K * (m / γ + 1)) :
    γ * μ ^ ((2 : ℝ) / 3) ≤ (2 * K) ^ ((2 : ℝ) / 3) * γ ^ ((1 : ℝ) / 3) * m ^ ((2 : ℝ) / 3) := by
  have hm : 0 < m := lt_of_lt_of_le hγ hγm
  have h1 : 1 ≤ m / γ := by rw [le_div_iff₀ hγ]; linarith
  have hμ2 : μ ≤ 2 * K * (m / γ) := by nlinarith
  have hpow : μ ^ ((2 : ℝ) / 3) ≤ (2 * K * (m / γ)) ^ ((2 : ℝ) / 3) :=
    Real.rpow_le_rpow hμ0 hμ2 (by norm_num)
  have hsplit : (2 * K * (m / γ)) ^ ((2 : ℝ) / 3) =
      (2 * K) ^ ((2 : ℝ) / 3) * (m ^ ((2 : ℝ) / 3) / γ ^ ((2 : ℝ) / 3)) := by
    rw [Real.mul_rpow (by positivity) (by positivity), Real.div_rpow hm.le hγ.le]
  have hγ23 : 0 < γ ^ ((2 : ℝ) / 3) := Real.rpow_pos_of_pos hγ _
  have hγ13 : γ / γ ^ ((2 : ℝ) / 3) = γ ^ ((1 : ℝ) / 3) := by
    rw [div_eq_iff hγ23.ne', ← Real.rpow_add hγ]
    norm_num
  calc γ * μ ^ ((2 : ℝ) / 3) ≤ γ * (2 * K * (m / γ)) ^ ((2 : ℝ) / 3) :=
        mul_le_mul_of_nonneg_left hpow hγ.le
    _ = (2 * K) ^ ((2 : ℝ) / 3) * (γ / γ ^ ((2 : ℝ) / 3)) * m ^ ((2 : ℝ) / 3) := by
        rw [hsplit]
        ring
    _ = (2 * K) ^ ((2 : ℝ) / 3) * γ ^ ((1 : ℝ) / 3) * m ^ ((2 : ℝ) / 3) := by
        rw [hγ13]

/-- The binary search of the query is dominated: `⌈log₂ μ⌉ ≤ 8 μ^(2/3)` for every natural `μ`. -/
theorem clog_le_eight_rpow (μ : ℕ) : (Nat.clog 2 μ : ℝ) ≤ 8 * (μ : ℝ) ^ ((2 : ℝ) / 3) := by
  rcases Nat.lt_or_ge μ 2 with hμ | hμ
  · have : Nat.clog 2 μ = 0 := Nat.clog_of_right_le_one (by omega) 2
    rw [this, Nat.cast_zero]
    have : (0 : ℝ) ≤ (μ : ℝ) ^ ((2 : ℝ) / 3) := Real.rpow_nonneg (Nat.cast_nonneg μ) _
    linarith
  · set k := Nat.clog 2 μ with hk
    have hlt : 2 ^ k.pred < μ := Nat.pow_pred_clog_lt_self (by norm_num) (by omega)
    have hk1 : 1 ≤ k := by
      by_contra hcon
      have hk0 : k = 0 := by omega
      have := Nat.le_pow_clog (b := 2) (by norm_num) μ
      rw [← hk, hk0] at this
      omega
    -- k ≤ 4 · 2^(k/2)
    have h1 := nat_le_two_rpow 2 (by norm_num) k
    push_cast at h1
    -- 2^(k/2) ≤ 2 · 2^(2(k-1)/3)
    have h2 : (2 : ℝ) ^ ((k : ℝ) / 2) ≤ 2 * (2 : ℝ) ^ (2 * ((k : ℝ) - 1) / 3) := by
      have hk1R : (1 : ℝ) ≤ k := by exact_mod_cast hk1
      calc (2 : ℝ) ^ ((k : ℝ) / 2) ≤ (2 : ℝ) ^ (1 + 2 * ((k : ℝ) - 1) / 3) :=
            two_rpow_le_two_rpow (by linarith)
        _ = 2 * (2 : ℝ) ^ (2 * ((k : ℝ) - 1) / 3) := by
            rw [← two_rpow_mul_two_rpow, Real.rpow_one]
    -- 2^(2(k-1)/3) ≤ μ^(2/3)
    have h3 : (2 : ℝ) ^ (2 * ((k : ℝ) - 1) / 3) ≤ (μ : ℝ) ^ ((2 : ℝ) / 3) := by
      have hpred : ((k.pred : ℕ) : ℝ) = (k : ℝ) - 1 := by
        rw [Nat.pred_eq_sub_one, Nat.cast_sub hk1, Nat.cast_one]
      have hltR : (2 : ℝ) ^ (k.pred) ≤ (μ : ℝ) := by exact_mod_cast hlt.le
      calc (2 : ℝ) ^ (2 * ((k : ℝ) - 1) / 3) = ((2 : ℝ) ^ (k.pred)) ^ ((2 : ℝ) / 3) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), hpred]
            congr 1
            ring
        _ ≤ (μ : ℝ) ^ ((2 : ℝ) / 3) := Real.rpow_le_rpow (by positivity) hltR (by norm_num)
    have : (0 : ℝ) ≤ (2 : ℝ) ^ (2 * ((k : ℝ) - 1) / 3) := (two_rpow_pos _).le
    nlinarith

/-- **Lemma 3.6, full query cost.**  Under the hypotheses of `oracle_query_le` and `1 ≤ γ`,
the two naive scans plus the binary search cost
`2 γ μ^(2/3) + ⌈log₂ μ⌉ ≤ 10 (2K)^(2/3) γ^(1/3) m^(2/3)`. -/
theorem oracle_query_total_le {γ m K : ℝ} {μ : ℕ} (hγ : 1 ≤ γ) (hγm : γ ≤ m) (hK : 0 ≤ K)
    (hμ : (μ : ℝ) ≤ K * (m / γ + 1)) :
    2 * γ * (μ : ℝ) ^ ((2 : ℝ) / 3) + (Nat.clog 2 μ : ℝ) ≤
      10 * ((2 * K) ^ ((2 : ℝ) / 3) * γ ^ ((1 : ℝ) / 3) * m ^ ((2 : ℝ) / 3)) := by
  have hq := oracle_query_le (by linarith) hγm (Nat.cast_nonneg μ) hK hμ
  have hlog := clog_le_eight_rpow μ
  have hμ23 : (0 : ℝ) ≤ (μ : ℝ) ^ ((2 : ℝ) / 3) := Real.rpow_nonneg (Nat.cast_nonneg μ) _
  have : (μ : ℝ) ^ ((2 : ℝ) / 3) ≤ γ * (μ : ℝ) ^ ((2 : ℝ) / 3) := by nlinarith
  nlinarith

/-- **Lemma 3.6, the case `μ = 1`.**  If `m ≤ K γ` (a single face with `O(γ)` edges) then the
naive `O(m)` query is within the bound: `m ≤ K^(1/3) γ^(1/3) m^(2/3)`. -/
theorem oracle_naive_le {γ m K : ℝ} (hγ : 0 ≤ γ) (hm : 0 ≤ m) (hK : 0 ≤ K) (hmK : m ≤ K * γ) :
    m ≤ K ^ ((1 : ℝ) / 3) * γ ^ ((1 : ℝ) / 3) * m ^ ((2 : ℝ) / 3) := by
  have hsplit : m = m ^ ((1 : ℝ) / 3) * m ^ ((2 : ℝ) / 3) := by
    rcases hm.lt_or_eq with hm' | hm'
    · rw [← Real.rpow_add hm']; norm_num
    · subst hm'; rw [Real.zero_rpow (by norm_num)]; ring
  have h13 : m ^ ((1 : ℝ) / 3) ≤ (K * γ) ^ ((1 : ℝ) / 3) :=
    Real.rpow_le_rpow hm hmK (by norm_num)
  rw [Real.mul_rpow hK hγ] at h13
  conv_lhs => rw [hsplit]
  exact mul_le_mul_of_nonneg_right h13 (Real.rpow_nonneg hm _)

/-- **Lemma 3.6, preprocessing.**  With `μ ≤ K(m/γ + 1)` faces, `0 < γ ≤ m` and `L ≥ 0`
(`L = log m`), the `O(μ log m)` preprocessing is `μ L ≤ 2K · m L / γ`. -/
theorem oracle_prep_le {γ m μ K L : ℝ} (hγ : 0 < γ) (hγm : γ ≤ m) (hK : 0 ≤ K) (hL : 0 ≤ L)
    (hμ : μ ≤ K * (m / γ + 1)) : μ * L ≤ 2 * K * (m * L / γ) := by
  have h1 : 1 ≤ m / γ := by rw [le_div_iff₀ hγ]; linarith
  have hμ2 : μ ≤ 2 * K * (m / γ) := by nlinarith
  calc μ * L ≤ 2 * K * (m / γ) * L := mul_le_mul_of_nonneg_right hμ2 hL
    _ = 2 * K * (m * L / γ) := by ring

/-- **The ray-shooting oracle in Lemma 4.1 (p. 517), with the revised schedule** (design doc
§10).  Shooting toward a chain of grade `μ ≤ ⌈βλ⌉ + 11` uses Lemma 3.6 with a granularity
`γ ≤ 1201 · 2^⌈βμ⌉` (the revised `γ'_μ`, `gradeGran_le_real`) and `m = 2^μ + 1` vertices, at cost
`γ^(1/3) m^(2/3) ≤ 11264 · 2^(β²λ/3 + 2βλ/3)` (the paper's bound up to the constant; formerly
`μ ≤ ⌈βλ⌉`, `γ = 2^⌈βμ⌉` and the constant `4`). -/
theorem oracle_chain_cost_le {lam μ : ℕ} {γ : ℝ} (hγ0 : 0 ≤ γ)
    (hγ : γ ≤ 1201 * (2 : ℝ) ^ (ceilBeta μ)) (hμ : μ ≤ ceilBeta lam + 11) :
    γ ^ ((1 : ℝ) / 3) * ((2 : ℝ) ^ μ + 1) ^ ((2 : ℝ) / 3) ≤
      11264 * (2 : ℝ) ^ (beta ^ 2 * lam / 3 + 2 * beta * lam / 3) := by
  have hb0 : (0 : ℝ) ≤ beta := by rw [beta_eq]; norm_num
  have hcμ : ((ceilBeta μ : ℕ) : ℝ) < beta * μ + 1 :=
    Nat.ceil_lt_add_one (mul_nonneg hb0 (Nat.cast_nonneg μ))
  have hcl : ((ceilBeta lam : ℕ) : ℝ) < beta * lam + 1 :=
    Nat.ceil_lt_add_one (mul_nonneg hb0 (Nat.cast_nonneg lam))
  have hμR : (μ : ℝ) ≤ ((ceilBeta lam : ℕ) : ℝ) + 11 := by exact_mod_cast hμ
  -- first factor: γ^(1/3) ≤ 11 · 2^(⌈βμ⌉/3)
  set y : ℝ := 11 * (2 : ℝ) ^ (((ceilBeta μ : ℕ) : ℝ) / 3) with hy
  have hy0 : 0 ≤ y := by positivity
  have hy3 : y ^ (3 : ℕ) = 1331 * (2 : ℝ) ^ (ceilBeta μ) := by
    rw [hy, mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ (((ceilBeta μ : ℕ) : ℝ) / 3)),
      ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast (2 : ℝ) (ceilBeta μ)]
    norm_num
  have hA : γ ^ ((1 : ℝ) / 3) ≤ y := by
    have h1 : γ ≤ y ^ (3 : ℕ) := by
      rw [hy3]
      have : (0 : ℝ) ≤ (2 : ℝ) ^ (ceilBeta μ) := by positivity
      linarith
    calc γ ^ ((1 : ℝ) / 3) ≤ (y ^ (3 : ℕ)) ^ ((1 : ℝ) / 3) :=
          Real.rpow_le_rpow hγ0 h1 (by norm_num)
      _ = y := by
          rw [show ((1 : ℝ) / 3) = ((3 : ℕ) : ℝ)⁻¹ by norm_num]
          exact Real.pow_rpow_inv_natCast hy0 (by norm_num)
  -- second factor
  have hB : ((2 : ℝ) ^ μ + 1) ^ ((2 : ℝ) / 3) ≤ (2 : ℝ) ^ (2 * ((μ : ℝ) + 1) / 3) := by
    have h1 : (2 : ℝ) ^ μ + 1 ≤ (2 : ℝ) ^ ((μ : ℝ) + 1) := by
      rw [← two_rpow_mul_two_rpow, Real.rpow_natCast, Real.rpow_one]
      have : (1 : ℝ) ≤ (2 : ℝ) ^ μ := one_le_pow₀ (by norm_num)
      linarith
    calc ((2 : ℝ) ^ μ + 1) ^ ((2 : ℝ) / 3) ≤ ((2 : ℝ) ^ ((μ : ℝ) + 1)) ^ ((2 : ℝ) / 3) :=
          Real.rpow_le_rpow (by positivity) h1 (by norm_num)
      _ = (2 : ℝ) ^ (2 * ((μ : ℝ) + 1) / 3) := by
          rw [← Real.rpow_mul (by norm_num)]
          congr 1
          ring
  have hB0 : (0 : ℝ) ≤ ((2 : ℝ) ^ μ + 1) ^ ((2 : ℝ) / 3) := by positivity
  calc γ ^ ((1 : ℝ) / 3) * ((2 : ℝ) ^ μ + 1) ^ ((2 : ℝ) / 3)
      ≤ y * (2 : ℝ) ^ (2 * ((μ : ℝ) + 1) / 3) := mul_le_mul hA hB hB0 hy0
    _ = 11 * (2 : ℝ) ^ (((ceilBeta μ : ℕ) : ℝ) / 3 + 2 * ((μ : ℝ) + 1) / 3) := by
        rw [hy, mul_assoc, two_rpow_mul_two_rpow]
    _ ≤ 11 * (2 : ℝ) ^ (10 + (beta ^ 2 * lam / 3 + 2 * beta * lam / 3)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        apply two_rpow_le_two_rpow
        rw [beta_eq] at hcμ hcl ⊢
        nlinarith
    _ = 11264 * (2 : ℝ) ^ (beta ^ 2 * lam / 3 + 2 * beta * lam / 3) := by
        rw [← two_rpow_mul_two_rpow]
        norm_num
        ring

end

end Chazelle.Cost
