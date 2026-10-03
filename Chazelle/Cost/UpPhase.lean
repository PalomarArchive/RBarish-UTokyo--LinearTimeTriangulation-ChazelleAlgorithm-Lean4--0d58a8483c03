module

public import Chazelle.Cost.Analytic

/-!
# The up-phase arithmetic (Chazelle §4.1, Lemma 4.1 and p. 518)

Notation: `n = 2^p + 1`, grades `g = 0, …, p` (the paper's `λ`), `β = 1/5`, and the granularity
of a canonical submap of a grade-`g` chain is `γ = 2^⌈βg⌉` (`ceilBeta g = ⌈βg⌉`).

## Exponent bookkeeping
* `lemma41_exponent`: `1 - β/3 + 4β²/3 = 74/75` (Lemma 4.1).
* `upPhase_exponent`: `β(4β/3 - 1/3) = -1/75` (p. 518).
* `downPhase_exponent`: `β²(4β/3 - 1/3) = -1/375` (p. 520).
* `mergeCost_exponent`: `-β + β²/3 + 2β/3 + β² = -1/75`.

## Lemma 4.1's internal arithmetic (proof on pp. 517–518)
* `resetCost_le`: the granularity-reset cost `Σ_{0 ≤ k < λ} 2^(k - ⌈βk⌉) ≤ 10 · 2^((1-β)λ)`.
* `mergeCost_le`: a single merge of `m ≤ 2^(λ+1)` vertices costs
  `λ² (m / 2^(βλ)) 2^(β²λ/3 + 2βλ/3) (2^(β²λ) + ⌈log₂ m⌉) ≤ 52 λ² m 2^(-λ/75)`.
* `mergeTree_le`: summing merges over `L` levels with at most `2^(λ+1)` vertices per level gives
  at most `104 L λ² 2^((74/75)λ)`.
* `mergeCostFull_le`, `mergeTreeFull_le`: the same keeping Lemma 3.5's `+1` term (dropped in the
  paper), with at most `2λ` merges: `≤ 104 L λ² 2^((74/75)λ) + 416 λ² 2^((74/75)λ)`.
* `clog_le_one_add_clog`: a balanced tree on `j ≤ 2λ` leaves has `≤ 1 + ⌈log₂ λ⌉` levels.
* `lemma41_assembly`: for `λ ≥ 2`, partition + reset + merge tree cost
  `≤ (c_p + 10 c_r + 624 c_m) · λ² ⌈log₂ λ⌉ 2^((74/75)λ)` (Lemma 4.1 with explicit constant).

## Processing a grade and the whole up phase (p. 518)
* `upGradeCost c₀ c₁ c₂ p g`: `2^(p-g)` chains, each costing `c₀` (naive/constant overhead)
  `+ c₁ · λ² ⌈log₂ λ⌉ 2^((1 - β/3 + 4β²/3)λ)` (Lemma 4.1) `+ c₂ · (m ⌈log₂ m⌉ / γ + 1)`
  (Lemma 3.6 preprocessing, `m = 2^λ + 1`, `γ = 2^⌈βλ⌉`).
* `upGradeCost_le_slack`: the paper's "preprocessing grade `λ` takes `O(n 2^(-λ/76))`":
  `upGradeCost c₀ c₁ c₂ p g ≤ (c₀ + 34200³ c₁ + 27 c₂) · 2^p · 2^(-g/76)`.
* `upPhaseCost_le`: `Σ_{g ≤ p} upGradeCost c₀ c₁ c₂ p g ≤ 304 (c₀ + 34200³ c₁ + 27 c₂) · 2^p`.
* `upPhase_series_le`: `Σ_{g ≤ p} 2^(p-g) · λ²⌈log₂ λ⌉2^((74/75)λ) ≤ 900³ · 600 · 2^p`
  (the up-phase series bounded via `Σ λ³ 2^(-λ/75)`).
* `paper_upGrade_slack`: `n λ² ⌈log₂ λ⌉ 2^(βλ(4β/3 - 1/3)) + n λ 2^(-βλ) ≤ (34200³ + 12) n 2^(-λ/76)`.
-/

namespace Chazelle.Cost

public section

open Finset

/-! ### `β = 1/5` and exponents -/

/-- Chazelle's granularity exponent `β = 1/5` (p. 516). -/
@[expose] noncomputable def beta : ℝ := 1 / 5

theorem beta_eq : beta = 1 / 5 := rfl

/-- `⌈βg⌉` (a natural number): the granularity exponent of a canonical submap of a grade-`g`
chain is `γ = 2^⌈βg⌉`. -/
@[expose] noncomputable def ceilBeta (g : ℕ) : ℕ := ⌈beta * g⌉₊

/-- Lemma 4.1's exponent: `1 - β/3 + 4β²/3 = 74/75`. -/
theorem lemma41_exponent : 1 - beta / 3 + 4 * beta ^ 2 / 3 = 74 / 75 := by
  rw [beta_eq]; norm_num

/-- Up-phase exponent (p. 518): `β(4β/3 - 1/3) = -1/75`. -/
theorem upPhase_exponent : beta * (4 * beta / 3 - 1 / 3) = -1 / 75 := by
  rw [beta_eq]; norm_num

/-- Down-phase exponent (p. 520): `β²(4β/3 - 1/3) = -1/375`. -/
theorem downPhase_exponent : beta ^ 2 * (4 * beta / 3 - 1 / 3) = -1 / 375 := by
  rw [beta_eq]; norm_num

/-- The merge-cost exponent of p. 518: `-β + β²/3 + 2β/3 + β² = -1/75`. -/
theorem mergeCost_exponent : -beta + (beta ^ 2 / 3 + 2 * beta / 3) + beta ^ 2 = -1 / 75 := by
  rw [beta_eq]; norm_num

/-- `βg ≤ ⌈βg⌉`. -/
theorem beta_mul_le_ceilBeta (g : ℕ) : beta * g ≤ ceilBeta g := Nat.le_ceil _

/-- `⌈βg⌉ ≤ g`. -/
theorem ceilBeta_le (g : ℕ) : ceilBeta g ≤ g := by
  unfold ceilBeta
  rw [Nat.ceil_le, beta_eq]
  have : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  linarith

/-- `⌈βg⌉ ≤ g - 1` for `g ≥ 2` (used in Lemmas 4.1 and 4.2: "`⌈βλ⌉ < λ` for `λ` large enough";
in fact `λ ≥ 2` suffices). -/
theorem ceilBeta_le_sub_one {g : ℕ} (hg : 2 ≤ g) : ceilBeta g ≤ g - 1 := by
  unfold ceilBeta
  rw [Nat.ceil_le, beta_eq, Nat.cast_sub (by omega : 1 ≤ g)]
  have : (2 : ℝ) ≤ g := by exact_mod_cast hg
  push_cast
  linarith

/-- `⌈βg⌉ ≥ 1` for `g ≥ 1`. -/
theorem one_le_ceilBeta {g : ℕ} (hg : 1 ≤ g) : 1 ≤ ceilBeta g := by
  unfold ceilBeta
  apply Nat.one_le_iff_ne_zero.mpr
  apply Nat.pos_iff_ne_zero.mp
  rw [Nat.ceil_pos, beta_eq]
  have : (1 : ℝ) ≤ g := by exact_mod_cast hg
  linarith

/-- `1 / 2^⌈βg⌉ ≤ 2^(-g/5)`. -/
theorem inv_two_pow_ceilBeta_le (g : ℕ) :
    1 / (2 : ℝ) ^ (ceilBeta g) ≤ (2 : ℝ) ^ (-(g : ℝ) / 5) := by
  rw [one_div, ← Real.rpow_natCast, ← Real.rpow_neg (by norm_num)]
  apply two_rpow_le_two_rpow
  have := beta_mul_le_ceilBeta g
  rw [beta_eq] at this
  linarith

/-! ### Two slack inequalities with explicit constants -/

/-- `λ³ 2^(-λ/75) ≤ 34200³ · 2^(-λ/76)` (the `−1/76` slack of p. 518; `34200 = 2·3·5700`,
`1/75 - 1/76 = 1/5700`). -/
theorem slack76_cubic (g : ℕ) :
    (g : ℝ) ^ 3 * (2 : ℝ) ^ (-(g : ℝ) / 75) ≤ 34200 ^ 3 * (2 : ℝ) ^ (-(g : ℝ) / 76) := by
  have h := natPow_le_two_rpow 3 5700 (by norm_num) g
  have hpos : 0 ≤ (2 : ℝ) ^ (-(g : ℝ) / 75) := (two_rpow_pos _).le
  have h' : (g : ℝ) ^ 3 ≤ 34200 ^ 3 * (2 : ℝ) ^ ((g : ℝ) / 5700) := by
    have e : (2 * ((3 : ℕ) : ℝ) * ((5700 : ℕ) : ℝ)) = 34200 := by norm_num
    rw [e] at h
    exact_mod_cast h
  calc (g : ℝ) ^ 3 * (2 : ℝ) ^ (-(g : ℝ) / 75)
      ≤ (34200 ^ 3 * (2 : ℝ) ^ ((g : ℝ) / 5700)) * (2 : ℝ) ^ (-(g : ℝ) / 75) :=
        mul_le_mul_of_nonneg_right h' hpos
    _ = 34200 ^ 3 * ((2 : ℝ) ^ ((g : ℝ) / 5700) * (2 : ℝ) ^ (-(g : ℝ) / 75)) := by ring
    _ = 34200 ^ 3 * (2 : ℝ) ^ (-(g : ℝ) / 76) := by
        rw [two_rpow_mul_two_rpow]
        congr 2
        ring

/-- `λ · 2^(-λ/5) ≤ 12 · 2^(-λ/76)`. -/
theorem slack76_linear (g : ℕ) :
    (g : ℝ) * (2 : ℝ) ^ (-(g : ℝ) / 5) ≤ 12 * (2 : ℝ) ^ (-(g : ℝ) / 76) := by
  have h := nat_le_two_rpow 6 (by norm_num) g
  have hpos : 0 ≤ (2 : ℝ) ^ (-(g : ℝ) / 5) := (two_rpow_pos _).le
  have hg : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  calc (g : ℝ) * (2 : ℝ) ^ (-(g : ℝ) / 5)
      ≤ (2 * ((6 : ℕ) : ℝ) * (2 : ℝ) ^ ((g : ℝ) / ((6 : ℕ) : ℝ))) * (2 : ℝ) ^ (-(g : ℝ) / 5) :=
        mul_le_mul_of_nonneg_right h hpos
    _ = 12 * ((2 : ℝ) ^ ((g : ℝ) / 6) * (2 : ℝ) ^ (-(g : ℝ) / 5)) := by push_cast; ring
    _ = 12 * (2 : ℝ) ^ (-(g : ℝ) / 30) := by
        rw [two_rpow_mul_two_rpow]
        congr 2
        ring
    _ ≤ 12 * (2 : ℝ) ^ (-(g : ℝ) / 76) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        apply two_rpow_le_two_rpow
        linarith

/-- `2^(-λ/5) ≤ 2^(-λ/76)` and `2^(-λ) ≤ 2^(-λ/76)`. -/
theorem two_rpow_neg_div5_le (g : ℕ) : (2 : ℝ) ^ (-(g : ℝ) / 5) ≤ (2 : ℝ) ^ (-(g : ℝ) / 76) := by
  apply two_rpow_le_two_rpow
  have : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  linarith

theorem two_rpow_neg_le76 (g : ℕ) : (2 : ℝ) ^ (-(g : ℝ)) ≤ (2 : ℝ) ^ (-(g : ℝ) / 76) := by
  apply two_rpow_le_two_rpow
  have : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  linarith

/-! ### Per-chain cost bounds -/

/-- Lemma 4.1's per-chain time bound (without its constant): `λ² ⌈log₂ λ⌉ 2^(λ(1 - β/3 + 4β²/3))`,
i.e. `λ² ⌈log₂ λ⌉ 2^((74/75)λ)`. -/
@[expose] noncomputable def lemma41Bound (g : ℕ) : ℝ :=
  (g : ℝ) ^ 2 * (Nat.clog 2 g : ℝ) * (2 : ℝ) ^ ((1 - beta / 3 + 4 * beta ^ 2 / 3) * g)

/-- Lemma 3.6's preprocessing bound (without its constant) for a grade-`g` chain:
`m ⌈log₂ m⌉ / γ + 1` with `m = 2^g + 1` vertices and `γ = 2^⌈βg⌉`. -/
@[expose] noncomputable def lemma36PrepBound (g : ℕ) : ℝ :=
  ((2 : ℝ) ^ g + 1) * (Nat.clog 2 (2 ^ g + 1) : ℝ) / (2 : ℝ) ^ (ceilBeta g) + 1

theorem lemma41Bound_eq (g : ℕ) :
    lemma41Bound g = (g : ℝ) ^ 2 * (Nat.clog 2 g : ℝ) * (2 : ℝ) ^ ((74 / 75 : ℝ) * g) := by
  unfold lemma41Bound
  rw [lemma41_exponent]

theorem lemma41Bound_nonneg (g : ℕ) : 0 ≤ lemma41Bound g := by
  rw [lemma41Bound_eq]
  have := two_rpow_pos ((74 / 75 : ℝ) * g)
  positivity

theorem lemma36PrepBound_nonneg (g : ℕ) : 0 ≤ lemma36PrepBound g := by
  unfold lemma36PrepBound
  positivity

/-- The `2^(p-g)` grade-`g` chains' Lemma 4.1 costs: `2^(p-g) λ²⌈log₂ λ⌉2^((74/75)λ) ≤ 2^p λ³ 2^(-λ/75)`. -/
theorem chains_mul_lemma41Bound_le_cubic {p g : ℕ} (hg : g ≤ p) :
    (2 : ℝ) ^ (p - g) * lemma41Bound g ≤ (2 : ℝ) ^ p * ((g : ℝ) ^ 3 * (2 : ℝ) ^ (-(g : ℝ) / 75)) := by
  rw [lemma41Bound_eq, two_pow_sub_eq hg]
  have hclog : (Nat.clog 2 g : ℝ) ≤ g := by exact_mod_cast clog_two_le_self g
  have hA : (g : ℝ) ^ 2 * (Nat.clog 2 g : ℝ) ≤ (g : ℝ) ^ 3 := by
    have : (0 : ℝ) ≤ (g : ℝ) ^ 2 := by positivity
    calc (g : ℝ) ^ 2 * (Nat.clog 2 g : ℝ) ≤ (g : ℝ) ^ 2 * g := mul_le_mul_of_nonneg_left hclog this
      _ = (g : ℝ) ^ 3 := by ring
  have hexp : (2 : ℝ) ^ (-(g : ℝ)) * (2 : ℝ) ^ ((74 / 75 : ℝ) * g) = (2 : ℝ) ^ (-(g : ℝ) / 75) := by
    rw [two_rpow_mul_two_rpow]
    congr 1
    ring
  have h2p : (0 : ℝ) ≤ (2 : ℝ) ^ p := by positivity
  have hq : (0 : ℝ) ≤ (2 : ℝ) ^ (-(g : ℝ) / 75) := (two_rpow_pos _).le
  calc (2 : ℝ) ^ p * (2 : ℝ) ^ (-(g : ℝ)) *
        ((g : ℝ) ^ 2 * (Nat.clog 2 g : ℝ) * (2 : ℝ) ^ ((74 / 75 : ℝ) * g))
      = (2 : ℝ) ^ p * ((g : ℝ) ^ 2 * (Nat.clog 2 g : ℝ) *
          ((2 : ℝ) ^ (-(g : ℝ)) * (2 : ℝ) ^ ((74 / 75 : ℝ) * g))) := by ring
    _ = (2 : ℝ) ^ p * ((g : ℝ) ^ 2 * (Nat.clog 2 g : ℝ) * (2 : ℝ) ^ (-(g : ℝ) / 75)) := by
        rw [hexp]
    _ ≤ (2 : ℝ) ^ p * ((g : ℝ) ^ 3 * (2 : ℝ) ^ (-(g : ℝ) / 75)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hA hq) h2p

/-- `2^(p-g) · λ²⌈log₂ λ⌉2^((74/75)λ) ≤ 34200³ · 2^p · 2^(-λ/76)`. -/
theorem chains_mul_lemma41Bound_le {p g : ℕ} (hg : g ≤ p) :
    (2 : ℝ) ^ (p - g) * lemma41Bound g ≤ 34200 ^ 3 * ((2 : ℝ) ^ p * (2 : ℝ) ^ (-(g : ℝ) / 76)) := by
  refine le_trans (chains_mul_lemma41Bound_le_cubic hg) ?_
  have h2p : (0 : ℝ) ≤ (2 : ℝ) ^ p := by positivity
  calc (2 : ℝ) ^ p * ((g : ℝ) ^ 3 * (2 : ℝ) ^ (-(g : ℝ) / 75))
      ≤ (2 : ℝ) ^ p * (34200 ^ 3 * (2 : ℝ) ^ (-(g : ℝ) / 76)) :=
        mul_le_mul_of_nonneg_left (slack76_cubic g) h2p
    _ = 34200 ^ 3 * ((2 : ℝ) ^ p * (2 : ℝ) ^ (-(g : ℝ) / 76)) := by ring

/-- `⌈log₂ (2^g + 1)⌉ ≤ g + 1`. -/
theorem clog_two_pow_add_one_le (g : ℕ) : Nat.clog 2 (2 ^ g + 1) ≤ g + 1 := by
  apply Nat.clog_le_of_le_pow
  have := Nat.one_le_two_pow (n := g)
  rw [Nat.pow_succ]
  omega

/-- The `2^(p-g)` grade-`g` chains' Lemma 3.6 preprocessing:
`2^(p-g) (m⌈log₂ m⌉/γ + 1) ≤ 27 · 2^p · 2^(-g/76)`. -/
theorem chains_mul_lemma36PrepBound_le {p g : ℕ} (hg : g ≤ p) :
    (2 : ℝ) ^ (p - g) * lemma36PrepBound g ≤ 27 * ((2 : ℝ) ^ p * (2 : ℝ) ^ (-(g : ℝ) / 76)) := by
  unfold lemma36PrepBound
  have hclog : (Nat.clog 2 (2 ^ g + 1) : ℝ) ≤ g + 1 := by
    exact_mod_cast clog_two_pow_add_one_le g
  have h2g : (1 : ℝ) ≤ (2 : ℝ) ^ g := one_le_pow₀ (by norm_num)
  have hinv := inv_two_pow_ceilBeta_le g
  have hγ : (0 : ℝ) < (2 : ℝ) ^ (ceilBeta g) := by positivity
  have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have hq5 : (0 : ℝ) ≤ (2 : ℝ) ^ (-(g : ℝ) / 5) := (two_rpow_pos _).le
  -- main term
  have hmain : ((2 : ℝ) ^ g + 1) * (Nat.clog 2 (2 ^ g + 1) : ℝ) / (2 : ℝ) ^ (ceilBeta g) ≤
      2 * (2 : ℝ) ^ g * ((g + 1) * (2 : ℝ) ^ (-(g : ℝ) / 5)) := by
    rw [div_eq_mul_one_div]
    have hc0 : (0 : ℝ) ≤ (Nat.clog 2 (2 ^ g + 1) : ℝ) := Nat.cast_nonneg _
    have h1 : ((2 : ℝ) ^ g + 1) * (Nat.clog 2 (2 ^ g + 1) : ℝ) ≤ 2 * (2 : ℝ) ^ g * (g + 1) := by
      have : (2 : ℝ) ^ g + 1 ≤ 2 * (2 : ℝ) ^ g := by linarith
      calc ((2 : ℝ) ^ g + 1) * (Nat.clog 2 (2 ^ g + 1) : ℝ) ≤ (2 * (2 : ℝ) ^ g) * (g + 1) :=
            mul_le_mul this hclog hc0 (by positivity)
        _ = 2 * (2 : ℝ) ^ g * (g + 1) := by ring
    calc ((2 : ℝ) ^ g + 1) * (Nat.clog 2 (2 ^ g + 1) : ℝ) * (1 / (2 : ℝ) ^ (ceilBeta g))
        ≤ (2 * (2 : ℝ) ^ g * (g + 1)) * (2 : ℝ) ^ (-(g : ℝ) / 5) :=
          mul_le_mul h1 hinv (by positivity) (by positivity)
      _ = 2 * (2 : ℝ) ^ g * ((g + 1) * (2 : ℝ) ^ (-(g : ℝ) / 5)) := by ring
  have hsub : (2 : ℝ) ^ (p - g) * (2 : ℝ) ^ g = (2 : ℝ) ^ p := by
    rw [← pow_add, Nat.sub_add_cancel hg]
  have hsub' := two_pow_sub_eq hg
  have hlin := slack76_linear g
  have h5 := two_rpow_neg_div5_le g
  have h1 := two_rpow_neg_le76 g
  have h2p : (0 : ℝ) < (2 : ℝ) ^ p := by positivity
  have hpg : (0 : ℝ) ≤ (2 : ℝ) ^ (p - g) := by positivity
  calc (2 : ℝ) ^ (p - g) *
        (((2 : ℝ) ^ g + 1) * (Nat.clog 2 (2 ^ g + 1) : ℝ) / (2 : ℝ) ^ (ceilBeta g) + 1)
      ≤ (2 : ℝ) ^ (p - g) * (2 * (2 : ℝ) ^ g * ((g + 1) * (2 : ℝ) ^ (-(g : ℝ) / 5)) + 1) := by
        gcongr
    _ = 2 * ((2 : ℝ) ^ (p - g) * (2 : ℝ) ^ g) * ((g + 1) * (2 : ℝ) ^ (-(g : ℝ) / 5)) +
          (2 : ℝ) ^ (p - g) := by ring
    _ = 2 * (2 : ℝ) ^ p * ((g + 1) * (2 : ℝ) ^ (-(g : ℝ) / 5)) +
          (2 : ℝ) ^ p * (2 : ℝ) ^ (-(g : ℝ)) := by rw [hsub, hsub']
    _ = (2 : ℝ) ^ p * (2 * ((g : ℝ) * (2 : ℝ) ^ (-(g : ℝ) / 5)) + 2 * (2 : ℝ) ^ (-(g : ℝ) / 5)
          + (2 : ℝ) ^ (-(g : ℝ))) := by ring
    _ ≤ (2 : ℝ) ^ p * (2 * (12 * (2 : ℝ) ^ (-(g : ℝ) / 76)) + 2 * (2 : ℝ) ^ (-(g : ℝ) / 76)
          + (2 : ℝ) ^ (-(g : ℝ) / 76)) := by gcongr
    _ = 27 * ((2 : ℝ) ^ p * (2 : ℝ) ^ (-(g : ℝ) / 76)) := by ring

/-! ### Processing a grade; the whole up phase -/

/-- Time to process grade `g` (Chazelle p. 516–518), for `n = 2^p + 1`: there are `2^(p-g)`
chains in grade `g`; for each we pay a constant `c₀` (naive processing of the early grades and
bookkeeping), `c₁` times Lemma 4.1's bound (computing its canonical submap), and `c₂` times
Lemma 3.6's preprocessing bound (with `γ = 2^⌈βg⌉`). -/
@[expose] noncomputable def upGradeCost (c₀ c₁ c₂ : ℝ) (p g : ℕ) : ℝ :=
  (2 : ℝ) ^ (p - g) * (c₀ + c₁ * lemma41Bound g + c₂ * lemma36PrepBound g)

/-- Total up-phase time: processing grades `0, 1, …, p`. -/
@[expose] noncomputable def upPhaseCost (c₀ c₁ c₂ : ℝ) (p : ℕ) : ℝ :=
  ∑ g ∈ range (p + 1), upGradeCost c₀ c₁ c₂ p g

/-- The explicit up-phase per-grade constant `c₀ + 34200³ c₁ + 27 c₂`. -/
@[expose] noncomputable def upSlackConst (c₀ c₁ c₂ : ℝ) : ℝ := c₀ + 34200 ^ 3 * c₁ + 27 * c₂

/-- **"Preprocessing grade `λ` takes `O(n 2^(-λ/76))` time" (p. 518), explicit form.**
For `g ≤ p` and nonnegative constants,
`upGradeCost c₀ c₁ c₂ p g ≤ (c₀ + 34200³ c₁ + 27 c₂) · 2^p · 2^(-g/76)`. -/
theorem upGradeCost_le_slack {c₀ c₁ c₂ : ℝ} (h₀ : 0 ≤ c₀) (h₁ : 0 ≤ c₁) (h₂ : 0 ≤ c₂)
    {p g : ℕ} (hg : g ≤ p) :
    upGradeCost c₀ c₁ c₂ p g ≤ upSlackConst c₀ c₁ c₂ * ((2 : ℝ) ^ p * (2 : ℝ) ^ (-(g : ℝ) / 76)) := by
  unfold upGradeCost upSlackConst
  have hA := chains_mul_lemma41Bound_le hg
  have hB := chains_mul_lemma36PrepBound_le hg
  have hC : (2 : ℝ) ^ (p - g) ≤ (2 : ℝ) ^ p * (2 : ℝ) ^ (-(g : ℝ) / 76) := by
    rw [two_pow_sub_eq hg]
    exact mul_le_mul_of_nonneg_left (two_rpow_neg_le76 g) (by positivity)
  have e : (2 : ℝ) ^ (p - g) * (c₀ + c₁ * lemma41Bound g + c₂ * lemma36PrepBound g) =
      c₀ * (2 : ℝ) ^ (p - g) + c₁ * ((2 : ℝ) ^ (p - g) * lemma41Bound g) +
        c₂ * ((2 : ℝ) ^ (p - g) * lemma36PrepBound g) := by ring
  rw [e]
  have i0 := mul_le_mul_of_nonneg_left hC h₀
  have i1 := mul_le_mul_of_nonneg_left hA h₁
  have i2 := mul_le_mul_of_nonneg_left hB h₂
  nlinarith

/-- **The up phase takes linear time (p. 518), explicit form.**
`Σ_{g=0}^{p} upGradeCost c₀ c₁ c₂ p g ≤ 304 (c₀ + 34200³ c₁ + 27 c₂) · 2^p`
(the factor `304 = 4 · 76` bounds `Σ_g 2^(-g/76)`). -/
theorem upPhaseCost_le {c₀ c₁ c₂ : ℝ} (h₀ : 0 ≤ c₀) (h₁ : 0 ≤ c₁) (h₂ : 0 ≤ c₂) (p : ℕ) :
    upPhaseCost c₀ c₁ c₂ p ≤ 304 * upSlackConst c₀ c₁ c₂ * (2 : ℝ) ^ p := by
  unfold upPhaseCost
  have hK : 0 ≤ upSlackConst c₀ c₁ c₂ := by unfold upSlackConst; positivity
  calc ∑ g ∈ range (p + 1), upGradeCost c₀ c₁ c₂ p g
      ≤ ∑ g ∈ range (p + 1), upSlackConst c₀ c₁ c₂ * ((2 : ℝ) ^ p * (2 : ℝ) ^ (-(g : ℝ) / 76)) := by
        apply Finset.sum_le_sum
        intro g hg
        exact upGradeCost_le_slack h₀ h₁ h₂ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hg))
    _ = upSlackConst c₀ c₁ c₂ * (2 : ℝ) ^ p * ∑ g ∈ range (p + 1), (2 : ℝ) ^ (-(g : ℝ) / 76) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro g _
        ring
    _ ≤ upSlackConst c₀ c₁ c₂ * (2 : ℝ) ^ p * (4 * ((76 : ℕ) : ℝ)) := by
        apply mul_le_mul_of_nonneg_left (sum_two_rpow_neg_le 76 (by norm_num) (p + 1))
        positivity
    _ = 304 * upSlackConst c₀ c₁ c₂ * (2 : ℝ) ^ p := by push_cast; ring

/-- **The up-phase series (deliverable form).**
`Σ_{g=0}^{p} 2^(p-g) · λ² ⌈log₂ λ⌉ 2^((74/75)λ) ≤ 900³ · 600 · 2^p`, via
`Σ_λ λ³ 2^(-λ/75) ≤ (4·3·75)³ · (8·75)`. -/
theorem upPhase_series_le (p : ℕ) :
    ∑ g ∈ range (p + 1), (2 : ℝ) ^ (p - g) * lemma41Bound g ≤ 900 ^ 3 * 600 * (2 : ℝ) ^ p := by
  calc ∑ g ∈ range (p + 1), (2 : ℝ) ^ (p - g) * lemma41Bound g
      ≤ ∑ g ∈ range (p + 1), (2 : ℝ) ^ p * ((g : ℝ) ^ 3 * (2 : ℝ) ^ (-(g : ℝ) / 75)) := by
        apply Finset.sum_le_sum
        intro g hg
        exact chains_mul_lemma41Bound_le_cubic (Nat.lt_succ_iff.mp (Finset.mem_range.mp hg))
    _ = (2 : ℝ) ^ p * ∑ g ∈ range (p + 1), (g : ℝ) ^ 3 * (2 : ℝ) ^ (-(g : ℝ) / 75) := by
        rw [Finset.mul_sum]
    _ ≤ (2 : ℝ) ^ p * ((4 * ((3 : ℕ) : ℝ) * ((75 : ℕ) : ℝ)) ^ 3 * (8 * ((75 : ℕ) : ℝ))) := by
        apply mul_le_mul_of_nonneg_left (sum_natPow_mul_two_rpow_neg_le 3 75 (by norm_num) (p + 1))
        positivity
    _ = 900 ^ 3 * 600 * (2 : ℝ) ^ p := by push_cast; ring

/-- **The paper's slack statement (p. 518).**  With `β = 1/5`, for every `n ≥ 0` and grade `λ`,
`n λ² ⌈log₂ λ⌉ 2^(βλ(4β/3 - 1/3)) + n λ 2^(-βλ) ≤ (34200³ + 12) · n · 2^(-λ/76)`. -/
theorem paper_upGrade_slack (n : ℝ) (hn : 0 ≤ n) (g : ℕ) :
    n * (g : ℝ) ^ 2 * (Nat.clog 2 g : ℝ) * (2 : ℝ) ^ (beta * g * (4 * beta / 3 - 1 / 3)) +
      n * g * (2 : ℝ) ^ (-(beta * g)) ≤ (34200 ^ 3 + 12) * n * (2 : ℝ) ^ (-(g : ℝ) / 76) := by
  have e1 : beta * g * (4 * beta / 3 - 1 / 3) = -(g : ℝ) / 75 := by
    have := upPhase_exponent
    calc beta * g * (4 * beta / 3 - 1 / 3) = (beta * (4 * beta / 3 - 1 / 3)) * g := by ring
      _ = -(g : ℝ) / 75 := by rw [this]; ring
  have e2 : -(beta * g) = -(g : ℝ) / 5 := by rw [beta_eq]; ring
  rw [e1, e2]
  have hclog : (Nat.clog 2 g : ℝ) ≤ g := by exact_mod_cast clog_two_le_self g
  have hq : (0 : ℝ) ≤ (2 : ℝ) ^ (-(g : ℝ) / 75) := (two_rpow_pos _).le
  have hA : (g : ℝ) ^ 2 * (Nat.clog 2 g : ℝ) * (2 : ℝ) ^ (-(g : ℝ) / 75) ≤
      (g : ℝ) ^ 3 * (2 : ℝ) ^ (-(g : ℝ) / 75) := by
    apply mul_le_mul_of_nonneg_right _ hq
    have : (0 : ℝ) ≤ (g : ℝ) ^ 2 := by positivity
    calc (g : ℝ) ^ 2 * (Nat.clog 2 g : ℝ) ≤ (g : ℝ) ^ 2 * g := mul_le_mul_of_nonneg_left hclog this
      _ = (g : ℝ) ^ 3 := by ring
  have i1 := mul_le_mul_of_nonneg_left (hA.trans (slack76_cubic g)) hn
  have i2 := mul_le_mul_of_nonneg_left (slack76_linear g) hn
  calc n * (g : ℝ) ^ 2 * (Nat.clog 2 g : ℝ) * (2 : ℝ) ^ (-(g : ℝ) / 75) +
        n * g * (2 : ℝ) ^ (-(g : ℝ) / 5)
      = n * ((g : ℝ) ^ 2 * (Nat.clog 2 g : ℝ) * (2 : ℝ) ^ (-(g : ℝ) / 75)) +
          n * ((g : ℝ) * (2 : ℝ) ^ (-(g : ℝ) / 5)) := by ring
    _ ≤ n * (34200 ^ 3 * (2 : ℝ) ^ (-(g : ℝ) / 76)) + n * (12 * (2 : ℝ) ^ (-(g : ℝ) / 76)) :=
        add_le_add i1 i2
    _ = (34200 ^ 3 + 12) * n * (2 : ℝ) ^ (-(g : ℝ) / 76) := by ring

/-- Summing the paper's slack over all grades: `Σ_{λ ≤ p} K n 2^(-λ/76) ≤ 304 K n`. -/
theorem sum_slack76_le (K n : ℝ) (hK : 0 ≤ K) (hn : 0 ≤ n) (p : ℕ) :
    ∑ g ∈ range (p + 1), K * n * (2 : ℝ) ^ (-(g : ℝ) / 76) ≤ 304 * K * n := by
  rw [← Finset.mul_sum]
  calc K * n * ∑ g ∈ range (p + 1), (2 : ℝ) ^ (-(g : ℝ) / 76) ≤ K * n * (4 * ((76 : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left (sum_two_rpow_neg_le 76 (by norm_num) (p + 1)) (by positivity)
    _ = 304 * K * n := by push_cast; ring

/-! ### Lemma 4.1's internal arithmetic -/

/-- **Granularity reset cost in Lemma 4.1 (p. 517).**
`Σ_{0 ≤ k < λ} 2^(k - ⌈βk⌉) ≤ 10 · 2^((1-β)λ)` (the paper: `O(2^(λ(1-β)))`). -/
theorem resetCost_le (lam : ℕ) :
    ∑ k ∈ range lam, (2 : ℝ) ^ (k - ceilBeta k) ≤ 10 * (2 : ℝ) ^ ((1 - beta) * lam) := by
  set r := (2 : ℝ) ^ ((4 : ℝ) / 5) with hr
  have hterm : ∀ k ∈ range lam, (2 : ℝ) ^ (k - ceilBeta k) ≤ r ^ k := by
    intro k _
    rw [← Real.rpow_natCast, hr, ← Real.rpow_mul_natCast (by norm_num)]
    apply two_rpow_le_two_rpow
    rw [Nat.cast_sub (ceilBeta_le k)]
    have := beta_mul_le_ceilBeta k
    rw [beta_eq] at this
    linarith
  refine le_trans (Finset.sum_le_sum hterm) ?_
  -- r ≥ 2^(1/5) ≥ 1 + 1/10
  have hu := sub_one_ge_of_pow_eq_two (N := 5) (by norm_num) (Real.rpow_nonneg (by norm_num) _)
    (two_rpow_one_div_pow 5 (by norm_num))
  have hr1 : (2 : ℝ) ^ ((1 : ℝ) / ((5 : ℕ) : ℝ)) ≤ r := by
    rw [hr]; apply two_rpow_le_two_rpow; norm_num
  have hr11 : 1 + 1 / 10 ≤ r := by push_cast at hu hr1 ⊢; linarith
  have hr0 : 1 < r := by linarith
  rw [geom_sum_eq hr0.ne']
  have hrl : r ^ lam = (2 : ℝ) ^ ((1 - beta) * lam) := by
    rw [hr, ← Real.rpow_mul_natCast (by norm_num), beta_eq]
    congr 1
    ring
  rw [hrl]
  have hpos : 0 < r - 1 := by linarith
  rw [div_le_iff₀ hpos]
  have h2 : 0 < (2 : ℝ) ^ ((1 - beta) * lam) := two_rpow_pos _
  nlinarith

/-- **Log-weighted granularity reset cost in Lemma 4.1** (design doc §10, `design-merge-v2.md`
§6: `GranularizeSpec` costs `K (⌈log₂ K⌉ + 1)`, and the chain of grade `k` has
`K ≤ c 2^(k - ⌈βk⌉)` chords, so `⌈log₂ K⌉ + 1 ≤ k + a` for a constant `a`):
`Σ_{0 ≤ k < λ} 2^(k - ⌈βk⌉) (k + a) ≤ 10 (λ + a) · 2^((1-β)λ)`. -/
theorem resetCostLog_le (lam : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    ∑ k ∈ range lam, (2 : ℝ) ^ (k - ceilBeta k) * ((k : ℝ) + a) ≤
      10 * ((lam : ℝ) + a) * (2 : ℝ) ^ ((1 - beta) * lam) := by
  have hterm : ∀ k ∈ range lam, (2 : ℝ) ^ (k - ceilBeta k) * ((k : ℝ) + a) ≤
      (2 : ℝ) ^ (k - ceilBeta k) * ((lam : ℝ) + a) := by
    intro k hk
    have : (k : ℝ) ≤ lam := by exact_mod_cast (Finset.mem_range.1 hk).le
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  refine le_trans (Finset.sum_le_sum hterm) ?_
  rw [← Finset.sum_mul]
  have h := resetCost_le lam
  have hl : (0 : ℝ) ≤ (lam : ℝ) + a := by positivity
  calc (∑ k ∈ range lam, (2 : ℝ) ^ (k - ceilBeta k)) * ((lam : ℝ) + a)
      ≤ (10 * (2 : ℝ) ^ ((1 - beta) * lam)) * ((lam : ℝ) + a) := mul_le_mul_of_nonneg_right h hl
    _ = 10 * ((lam : ℝ) + a) * (2 : ℝ) ^ ((1 - beta) * lam) := by ring

/-- The reset cost is dominated by Lemma 4.1's bound: `2^((1-β)λ) ≤ 2^((74/75)λ)`. -/
theorem reset_exponent_le (lam : ℕ) :
    (2 : ℝ) ^ ((1 - beta) * lam) ≤ (2 : ℝ) ^ ((74 / 75 : ℝ) * lam) := by
  apply two_rpow_le_two_rpow
  rw [beta_eq]
  have : (0 : ℝ) ≤ lam := Nat.cast_nonneg lam
  nlinarith

/-- The time of one merge at grade `λ` (Lemma 3.5 with `f(γ) = λ2^(β²λ/3 + 2βλ/3)`,
`g(γ) = λ`, `h(γ) = 2^(β²λ)`, input curves with `m` vertices in total; p. 518):
`λ² (m / 2^(βλ)) 2^(β²λ/3 + 2βλ/3) (2^(β²λ) + ⌈log₂ m⌉)`. -/
@[expose] noncomputable def mergeCost (lam m : ℕ) : ℝ :=
  (lam : ℝ) ^ 2 * ((m : ℝ) / (2 : ℝ) ^ (beta * lam)) *
    (2 : ℝ) ^ (beta ^ 2 * lam / 3 + 2 * beta * lam / 3) *
      ((2 : ℝ) ^ (beta ^ 2 * lam) + (Nat.clog 2 m : ℝ))

/-- **One merge (p. 518).**  If `m ≤ 2^(λ+1)` then `mergeCost λ m ≤ 52 λ² m 2^(-λ/75)`. -/
theorem mergeCost_le (lam m : ℕ) (hm : m ≤ 2 ^ (lam + 1)) :
    mergeCost lam m ≤ 52 * (lam : ℝ) ^ 2 * m * (2 : ℝ) ^ (-(lam : ℝ) / 75) := by
  unfold mergeCost
  have hclog : (Nat.clog 2 m : ℝ) ≤ lam + 1 := by exact_mod_cast Nat.clog_le_of_le_pow hm
  -- rewrite everything in powers of 2 with explicit exponents
  have hdiv : (m : ℝ) / (2 : ℝ) ^ (beta * lam) = m * (2 : ℝ) ^ (-(lam : ℝ) / 5) := by
    rw [div_eq_mul_inv, ← Real.rpow_neg (by norm_num), beta_eq]
    congr 2
    ring
  rw [hdiv]
  have e1 : (2 : ℝ) ^ (-(lam : ℝ) / 5) * (2 : ℝ) ^ (beta ^ 2 * lam / 3 + 2 * beta * lam / 3) *
      (2 : ℝ) ^ (beta ^ 2 * lam) = (2 : ℝ) ^ (-(lam : ℝ) / 75) := by
    rw [two_rpow_mul_two_rpow, two_rpow_mul_two_rpow, beta_eq]
    congr 1
    ring
  have e2 : (2 : ℝ) ^ (-(lam : ℝ) / 5) * (2 : ℝ) ^ (beta ^ 2 * lam / 3 + 2 * beta * lam / 3) =
      (2 : ℝ) ^ (-(lam : ℝ) / 25) * (2 : ℝ) ^ (-(lam : ℝ) / 75) := by
    rw [two_rpow_mul_two_rpow, two_rpow_mul_two_rpow, beta_eq]
    congr 1
    ring
  -- (λ + 1) 2^(-λ/25) ≤ 51
  have hlin : ((lam : ℝ) + 1) * (2 : ℝ) ^ (-(lam : ℝ) / 25) ≤ 51 := by
    have h := nat_le_two_rpow 25 (by norm_num) lam
    push_cast at h
    have hq : (2 : ℝ) ^ ((lam : ℝ) / 25) * (2 : ℝ) ^ (-(lam : ℝ) / 25) = 1 := by
      rw [two_rpow_mul_two_rpow]
      have : (lam : ℝ) / 25 + -(lam : ℝ) / 25 = 0 := by ring
      rw [this, Real.rpow_zero]
    have hle1 : (2 : ℝ) ^ (-(lam : ℝ) / 25) ≤ 1 := by
      apply Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
      have : (0 : ℝ) ≤ lam := Nat.cast_nonneg lam
      linarith
    have hpos : 0 ≤ (2 : ℝ) ^ (-(lam : ℝ) / 25) := (two_rpow_pos _).le
    have : (lam : ℝ) * (2 : ℝ) ^ (-(lam : ℝ) / 25) ≤ 50 := by
      calc (lam : ℝ) * (2 : ℝ) ^ (-(lam : ℝ) / 25)
          ≤ (2 * 25 * (2 : ℝ) ^ ((lam : ℝ) / 25)) * (2 : ℝ) ^ (-(lam : ℝ) / 25) :=
            mul_le_mul_of_nonneg_right h hpos
        _ = 50 * ((2 : ℝ) ^ ((lam : ℝ) / 25) * (2 : ℝ) ^ (-(lam : ℝ) / 25)) := by ring
        _ = 50 := by rw [hq]; ring
    nlinarith
  have hq75 : 0 ≤ (2 : ℝ) ^ (-(lam : ℝ) / 75) := (two_rpow_pos _).le
  have hq25 : 0 ≤ (2 : ℝ) ^ (-(lam : ℝ) / 25) := (two_rpow_pos _).le
  have hc0 : (0 : ℝ) ≤ (Nat.clog 2 m : ℝ) := Nat.cast_nonneg _
  have hlog : (Nat.clog 2 m : ℝ) * (2 : ℝ) ^ (-(lam : ℝ) / 25) ≤ 51 := by
    calc (Nat.clog 2 m : ℝ) * (2 : ℝ) ^ (-(lam : ℝ) / 25)
        ≤ ((lam : ℝ) + 1) * (2 : ℝ) ^ (-(lam : ℝ) / 25) := mul_le_mul_of_nonneg_right hclog hq25
      _ ≤ 51 := hlin
  have hX : (lam : ℝ) ^ 2 * (m : ℝ) ≥ 0 := by positivity
  calc (lam : ℝ) ^ 2 * ((m : ℝ) * (2 : ℝ) ^ (-(lam : ℝ) / 5)) *
        (2 : ℝ) ^ (beta ^ 2 * lam / 3 + 2 * beta * lam / 3) *
          ((2 : ℝ) ^ (beta ^ 2 * lam) + (Nat.clog 2 m : ℝ))
      = (lam : ℝ) ^ 2 * (m : ℝ) * ((2 : ℝ) ^ (-(lam : ℝ) / 5) *
          (2 : ℝ) ^ (beta ^ 2 * lam / 3 + 2 * beta * lam / 3) * (2 : ℝ) ^ (beta ^ 2 * lam)) +
        (lam : ℝ) ^ 2 * (m : ℝ) * ((2 : ℝ) ^ (-(lam : ℝ) / 5) *
          (2 : ℝ) ^ (beta ^ 2 * lam / 3 + 2 * beta * lam / 3)) * (Nat.clog 2 m : ℝ) := by ring
    _ = (lam : ℝ) ^ 2 * (m : ℝ) * (2 : ℝ) ^ (-(lam : ℝ) / 75) +
        (lam : ℝ) ^ 2 * (m : ℝ) * (2 : ℝ) ^ (-(lam : ℝ) / 75) *
          ((Nat.clog 2 m : ℝ) * (2 : ℝ) ^ (-(lam : ℝ) / 25)) := by rw [e1, e2]; ring
    _ ≤ (lam : ℝ) ^ 2 * (m : ℝ) * (2 : ℝ) ^ (-(lam : ℝ) / 75) +
        (lam : ℝ) ^ 2 * (m : ℝ) * (2 : ℝ) ^ (-(lam : ℝ) / 75) * 51 := by
        gcongr
    _ = 52 * (lam : ℝ) ^ 2 * m * (2 : ℝ) ^ (-(lam : ℝ) / 75) := by ring

/-- `Σ_{m ∈ l} a · m = a · Σ_{m ∈ l} m` for a list of naturals cast to `ℝ`. -/
theorem list_sum_map_mul_cast (a : ℝ) (l : List ℕ) :
    (l.map (fun m : ℕ => a * (m : ℝ))).sum = a * (l.sum : ℝ) := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons, List.sum_cons, ih, List.sum_cons, Nat.cast_add]
    ring

/-- **The merge tree of Lemma 4.1 (p. 518).**  If the merges are organised in `levels` (a list of
levels, each a list of the vertex counts `m` of its merges), every level involves at most
`2^(λ+1)` vertices in total (`b - a ≤ 2^λ` edges plus shared endpoints), then the total merge
time is at most `104 · (#levels) · λ² 2^((74/75)λ)`.  With `j ≤ 2λ` leaves, a perfectly balanced
tree has `⌈log₂ j⌉ ≤ 1 + ⌈log₂ λ⌉` levels, which gives the paper's `λ²(log λ)2^(λ - βλ/3 + 4β²λ/3)`. -/
theorem mergeTree_le (lam : ℕ) (levels : List (List ℕ))
    (hlev : ∀ lv ∈ levels, lv.sum ≤ 2 ^ (lam + 1)) :
    (levels.map (fun lv => (lv.map (mergeCost lam)).sum)).sum ≤
      104 * levels.length * ((lam : ℝ) ^ 2 * (2 : ℝ) ^ ((74 / 75 : ℝ) * lam)) := by
  have hq75 : 0 ≤ (2 : ℝ) ^ (-(lam : ℝ) / 75) := (two_rpow_pos _).le
  -- one level
  have hone : ∀ lv : List ℕ, lv.sum ≤ 2 ^ (lam + 1) →
      (lv.map (mergeCost lam)).sum ≤ 104 * ((lam : ℝ) ^ 2 * (2 : ℝ) ^ ((74 / 75 : ℝ) * lam)) := by
    intro lv hsum
    have hmem : ∀ m ∈ lv, m ≤ 2 ^ (lam + 1) := fun m hm =>
      le_trans (List.le_sum_of_mem hm) hsum
    have hstep : (lv.map (mergeCost lam)).sum ≤
        (lv.map (fun m : ℕ => 52 * (lam : ℝ) ^ 2 * (m : ℝ) * (2 : ℝ) ^ (-(lam : ℝ) / 75))).sum := by
      apply List.sum_le_sum
      intro m hm
      exact mergeCost_le lam m (hmem m hm)
    have hlin := list_sum_map_mul_cast (52 * (lam : ℝ) ^ 2 * (2 : ℝ) ^ (-(lam : ℝ) / 75)) lv
    have hfun : (fun m : ℕ => 52 * (lam : ℝ) ^ 2 * (m : ℝ) * (2 : ℝ) ^ (-(lam : ℝ) / 75)) =
        (fun m : ℕ => 52 * (lam : ℝ) ^ 2 * (2 : ℝ) ^ (-(lam : ℝ) / 75) * (m : ℝ)) := by
      funext m; ring
    rw [hfun] at hstep
    rw [hlin] at hstep
    have hs : (lv.sum : ℝ) ≤ 2 * (2 : ℝ) ^ lam := by
      have := Nat.cast_le (α := ℝ) |>.mpr hsum
      rw [Nat.cast_pow, Nat.cast_ofNat, pow_succ] at this
      linarith
    have hexp : (2 : ℝ) ^ (-(lam : ℝ) / 75) * (2 : ℝ) ^ lam = (2 : ℝ) ^ ((74 / 75 : ℝ) * lam) := by
      rw [← Real.rpow_natCast, two_rpow_mul_two_rpow]
      congr 1
      ring
    have hl2 : (0 : ℝ) ≤ 52 * (lam : ℝ) ^ 2 * (2 : ℝ) ^ (-(lam : ℝ) / 75) := by positivity
    calc (lv.map (mergeCost lam)).sum
        ≤ 52 * (lam : ℝ) ^ 2 * (2 : ℝ) ^ (-(lam : ℝ) / 75) * (lv.sum : ℝ) := hstep
      _ ≤ 52 * (lam : ℝ) ^ 2 * (2 : ℝ) ^ (-(lam : ℝ) / 75) * (2 * (2 : ℝ) ^ lam) :=
          mul_le_mul_of_nonneg_left hs hl2
      _ = 104 * ((lam : ℝ) ^ 2 * ((2 : ℝ) ^ (-(lam : ℝ) / 75) * (2 : ℝ) ^ lam)) := by ring
      _ = 104 * ((lam : ℝ) ^ 2 * (2 : ℝ) ^ ((74 / 75 : ℝ) * lam)) := by rw [hexp]
  induction levels with
  | nil => simp
  | cons lv rest ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    have h1 := hone lv (hlev lv (by simp))
    have h2 := ih (fun l hl => hlev l (by simp [hl]))
    nlinarith

/-! ### Lemma 4.1 with the `+1` terms of Lemma 3.5, and the assembled per-chain bound -/

/-- `⌈log₂ m⌉ · 2^(-λ/25) ≤ 51` when `m ≤ 2^(λ+1)`. -/
theorem clog_mul_two_rpow_neg_le {lam m : ℕ} (hm : m ≤ 2 ^ (lam + 1)) :
    (Nat.clog 2 m : ℝ) * (2 : ℝ) ^ (-(lam : ℝ) / 25) ≤ 51 := by
  have hclog : (Nat.clog 2 m : ℝ) ≤ lam + 1 := by exact_mod_cast Nat.clog_le_of_le_pow hm
  have h := nat_le_two_rpow 25 (by norm_num) lam
  push_cast at h
  have hq : (2 : ℝ) ^ ((lam : ℝ) / 25) * (2 : ℝ) ^ (-(lam : ℝ) / 25) = 1 := by
    rw [two_rpow_mul_two_rpow]
    have : (lam : ℝ) / 25 + -(lam : ℝ) / 25 = 0 := by ring
    rw [this, Real.rpow_zero]
  have hle1 : (2 : ℝ) ^ (-(lam : ℝ) / 25) ≤ 1 := by
    apply Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
    have : (0 : ℝ) ≤ lam := Nat.cast_nonneg lam
    linarith
  have hpos : 0 ≤ (2 : ℝ) ^ (-(lam : ℝ) / 25) := (two_rpow_pos _).le
  have h50 : (lam : ℝ) * (2 : ℝ) ^ (-(lam : ℝ) / 25) ≤ 50 := by
    calc (lam : ℝ) * (2 : ℝ) ^ (-(lam : ℝ) / 25)
        ≤ (2 * 25 * (2 : ℝ) ^ ((lam : ℝ) / 25)) * (2 : ℝ) ^ (-(lam : ℝ) / 25) :=
          mul_le_mul_of_nonneg_right h hpos
      _ = 50 * ((2 : ℝ) ^ ((lam : ℝ) / 25) * (2 : ℝ) ^ (-(lam : ℝ) / 25)) := by ring
      _ = 50 := by rw [hq]; ring
  calc (Nat.clog 2 m : ℝ) * (2 : ℝ) ^ (-(lam : ℝ) / 25)
      ≤ ((lam : ℝ) + 1) * (2 : ℝ) ^ (-(lam : ℝ) / 25) := mul_le_mul_of_nonneg_right hclog hpos
    _ ≤ 51 := by nlinarith

/-- Lemma 3.5's bound for one merge at grade `λ`, keeping the `+1` of `(n₁/γ₁ + n₂/γ₂ + 1)`:
`λ² (m / 2^(βλ) + 1) 2^(β²λ/3 + 2βλ/3) (2^(β²λ) + ⌈log₂ m⌉)` (the paper drops the `+1`). -/
@[expose] noncomputable def mergeCostFull (lam m : ℕ) : ℝ :=
  (lam : ℝ) ^ 2 * ((m : ℝ) / (2 : ℝ) ^ (beta * lam) + 1) *
    (2 : ℝ) ^ (beta ^ 2 * lam / 3 + 2 * beta * lam / 3) *
      ((2 : ℝ) ^ (beta ^ 2 * lam) + (Nat.clog 2 m : ℝ))

/-- One merge with the `+1` term: `mergeCostFull λ m ≤ 52 λ² m 2^(-λ/75) + 52 λ² 2^((14/75)λ)`
for `m ≤ 2^(λ+1)`. -/
theorem mergeCostFull_le (lam m : ℕ) (hm : m ≤ 2 ^ (lam + 1)) :
    mergeCostFull lam m ≤ 52 * (lam : ℝ) ^ 2 * (2 : ℝ) ^ (-(lam : ℝ) / 75) * m +
      52 * ((lam : ℝ) ^ 2 * (2 : ℝ) ^ ((14 / 75 : ℝ) * lam)) := by
  have hsplit : mergeCostFull lam m = mergeCost lam m +
      (lam : ℝ) ^ 2 * (2 : ℝ) ^ (beta ^ 2 * lam / 3 + 2 * beta * lam / 3) *
        ((2 : ℝ) ^ (beta ^ 2 * lam) + (Nat.clog 2 m : ℝ)) := by
    unfold mergeCostFull mergeCost
    ring
  rw [hsplit]
  have h1 := mergeCost_le lam m hm
  have hlog := clog_mul_two_rpow_neg_le hm
  have e1 : (2 : ℝ) ^ (beta ^ 2 * lam / 3 + 2 * beta * lam / 3) * (2 : ℝ) ^ (beta ^ 2 * lam) =
      (2 : ℝ) ^ ((14 / 75 : ℝ) * lam) := by
    rw [two_rpow_mul_two_rpow, beta_eq]
    congr 1
    ring
  have e2 : (2 : ℝ) ^ (beta ^ 2 * lam / 3 + 2 * beta * lam / 3) =
      (2 : ℝ) ^ ((14 / 75 : ℝ) * lam) * (2 : ℝ) ^ (-(lam : ℝ) / 25) := by
    rw [two_rpow_mul_two_rpow, beta_eq]
    congr 1
    ring
  have hX : (0 : ℝ) ≤ (lam : ℝ) ^ 2 * (2 : ℝ) ^ ((14 / 75 : ℝ) * lam) := by
    have := two_rpow_pos ((14 / 75 : ℝ) * lam)
    positivity
  have h2 : (lam : ℝ) ^ 2 * (2 : ℝ) ^ (beta ^ 2 * lam / 3 + 2 * beta * lam / 3) *
        ((2 : ℝ) ^ (beta ^ 2 * lam) + (Nat.clog 2 m : ℝ)) ≤
      52 * ((lam : ℝ) ^ 2 * (2 : ℝ) ^ ((14 / 75 : ℝ) * lam)) := by
    calc (lam : ℝ) ^ 2 * (2 : ℝ) ^ (beta ^ 2 * lam / 3 + 2 * beta * lam / 3) *
          ((2 : ℝ) ^ (beta ^ 2 * lam) + (Nat.clog 2 m : ℝ))
        = (lam : ℝ) ^ 2 * ((2 : ℝ) ^ (beta ^ 2 * lam / 3 + 2 * beta * lam / 3) *
            (2 : ℝ) ^ (beta ^ 2 * lam)) +
          (lam : ℝ) ^ 2 * (2 : ℝ) ^ (beta ^ 2 * lam / 3 + 2 * beta * lam / 3) *
            (Nat.clog 2 m : ℝ) := by ring
      _ = (lam : ℝ) ^ 2 * (2 : ℝ) ^ ((14 / 75 : ℝ) * lam) +
          (lam : ℝ) ^ 2 * (2 : ℝ) ^ ((14 / 75 : ℝ) * lam) *
            ((Nat.clog 2 m : ℝ) * (2 : ℝ) ^ (-(lam : ℝ) / 25)) := by rw [e1, e2]; ring
      _ ≤ (lam : ℝ) ^ 2 * (2 : ℝ) ^ ((14 / 75 : ℝ) * lam) +
          (lam : ℝ) ^ 2 * (2 : ℝ) ^ ((14 / 75 : ℝ) * lam) * 51 := by gcongr
      _ = 52 * ((lam : ℝ) ^ 2 * (2 : ℝ) ^ ((14 / 75 : ℝ) * lam)) := by ring
  have h1' : mergeCost lam m ≤ 52 * (lam : ℝ) ^ 2 * (2 : ℝ) ^ (-(lam : ℝ) / 75) * m := by
    linarith [h1]
  linarith

/-- Affine bound on a list sum: if `f m ≤ A m + B` on `l`, then `Σ f ≤ A Σ m + B |l|`. -/
theorem list_sum_le_affine (l : List ℕ) (f : ℕ → ℝ) (A B : ℝ)
    (h : ∀ m ∈ l, f m ≤ A * m + B) : (l.map f).sum ≤ A * (l.sum : ℝ) + B * l.length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons, List.sum_cons, List.sum_cons, List.length_cons, Nat.cast_add,
      Nat.cast_add, Nat.cast_one]
    have hx := h x (by simp)
    have hxs := ih (fun m hm => h m (by simp [hm]))
    linarith

/-- Summing per-level bounds `F lv ≤ X + Y |lv|` over the levels. -/
theorem list_sum_levels_le (levels : List (List ℕ)) (F : List ℕ → ℝ) (X Y : ℝ)
    (h : ∀ lv ∈ levels, F lv ≤ X + Y * lv.length) :
    (levels.map F).sum ≤ X * levels.length + Y * ((levels.map List.length).sum : ℝ) := by
  induction levels with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, List.length_cons,
      Nat.cast_add, Nat.cast_add, Nat.cast_one]
    have hx := h x (by simp)
    have hxs := ih (fun lv hlv => h lv (by simp [hlv]))
    linarith

/-- `λ · 2^((14/75)λ) ≤ 4 · 2^((74/75)λ)`. -/
theorem nat_mul_two_rpow_14_le (lam : ℕ) :
    (lam : ℝ) * (2 : ℝ) ^ ((14 / 75 : ℝ) * lam) ≤ 4 * (2 : ℝ) ^ ((74 / 75 : ℝ) * lam) := by
  have h := nat_le_two_rpow 2 (by norm_num) lam
  push_cast at h
  have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ ((14 / 75 : ℝ) * lam) := (two_rpow_pos _).le
  have hl0 : (0 : ℝ) ≤ lam := Nat.cast_nonneg lam
  calc (lam : ℝ) * (2 : ℝ) ^ ((14 / 75 : ℝ) * lam)
      ≤ (2 * 2 * (2 : ℝ) ^ ((lam : ℝ) / 2)) * (2 : ℝ) ^ ((14 / 75 : ℝ) * lam) :=
        mul_le_mul_of_nonneg_right h hpos
    _ = 4 * (2 : ℝ) ^ ((lam : ℝ) / 2 + (14 / 75 : ℝ) * lam) := by
        rw [← two_rpow_mul_two_rpow]; ring
    _ ≤ 4 * (2 : ℝ) ^ ((74 / 75 : ℝ) * lam) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        apply two_rpow_le_two_rpow
        nlinarith

/-- **The merge tree of Lemma 4.1 with Lemma 3.5's `+1` terms.**  With at most `2^(λ+1)`
vertices per level and at most `2λ` merges in total (a binary tree on `j ≤ 2λ` leaves has
`j - 1` internal nodes), the total merge time is at most
`104 · (#levels) · λ² 2^((74/75)λ) + 416 · λ² 2^((74/75)λ)`. -/
theorem mergeTreeFull_le (lam : ℕ) (levels : List (List ℕ))
    (hlev : ∀ lv ∈ levels, lv.sum ≤ 2 ^ (lam + 1))
    (hcount : (levels.map List.length).sum ≤ 2 * lam) :
    (levels.map (fun lv => (lv.map (mergeCostFull lam)).sum)).sum ≤
      104 * levels.length * ((lam : ℝ) ^ 2 * (2 : ℝ) ^ ((74 / 75 : ℝ) * lam)) +
        416 * ((lam : ℝ) ^ 2 * (2 : ℝ) ^ ((74 / 75 : ℝ) * lam)) := by
  set X := (lam : ℝ) ^ 2 * (2 : ℝ) ^ ((74 / 75 : ℝ) * lam) with hX
  set E := 52 * ((lam : ℝ) ^ 2 * (2 : ℝ) ^ ((14 / 75 : ℝ) * lam)) with hE
  have hE0 : 0 ≤ E := by
    have := two_rpow_pos ((14 / 75 : ℝ) * lam)
    rw [hE]; positivity
  have hlevel : ∀ lv ∈ levels, (lv.map (mergeCostFull lam)).sum ≤ 104 * X + E * lv.length := by
    intro lv hlv
    have hsum := hlev lv hlv
    have hmem : ∀ m ∈ lv, m ≤ 2 ^ (lam + 1) := fun m hm =>
      le_trans (List.le_sum_of_mem hm) hsum
    have h1 := list_sum_le_affine lv (mergeCostFull lam)
      (52 * (lam : ℝ) ^ 2 * (2 : ℝ) ^ (-(lam : ℝ) / 75)) E
      (fun m hm => mergeCostFull_le lam m (hmem m hm))
    have hs : (lv.sum : ℝ) ≤ 2 * (2 : ℝ) ^ lam := by
      have := Nat.cast_le (α := ℝ) |>.mpr hsum
      rw [Nat.cast_pow, Nat.cast_ofNat, pow_succ] at this
      linarith
    have hexp : (2 : ℝ) ^ (-(lam : ℝ) / 75) * (2 : ℝ) ^ lam = (2 : ℝ) ^ ((74 / 75 : ℝ) * lam) := by
      rw [← Real.rpow_natCast, two_rpow_mul_two_rpow]
      congr 1
      ring
    have hl2 : (0 : ℝ) ≤ 52 * (lam : ℝ) ^ 2 * (2 : ℝ) ^ (-(lam : ℝ) / 75) := by positivity
    have h2 : 52 * (lam : ℝ) ^ 2 * (2 : ℝ) ^ (-(lam : ℝ) / 75) * (lv.sum : ℝ) ≤ 104 * X := by
      calc 52 * (lam : ℝ) ^ 2 * (2 : ℝ) ^ (-(lam : ℝ) / 75) * (lv.sum : ℝ)
          ≤ 52 * (lam : ℝ) ^ 2 * (2 : ℝ) ^ (-(lam : ℝ) / 75) * (2 * (2 : ℝ) ^ lam) :=
            mul_le_mul_of_nonneg_left hs hl2
        _ = 104 * ((lam : ℝ) ^ 2 * ((2 : ℝ) ^ (-(lam : ℝ) / 75) * (2 : ℝ) ^ lam)) := by ring
        _ = 104 * X := by rw [hexp]
    linarith
  have htot := list_sum_levels_le levels _ (104 * X) E hlevel
  have hcountR : ((levels.map List.length).sum : ℝ) ≤ 2 * lam := by exact_mod_cast hcount
  have hEcount : E * ((levels.map List.length).sum : ℝ) ≤ 416 * X := by
    have h14 := nat_mul_two_rpow_14_le lam
    have hl2 : (0 : ℝ) ≤ (lam : ℝ) ^ 2 := by positivity
    calc E * ((levels.map List.length).sum : ℝ) ≤ E * (2 * lam) :=
          mul_le_mul_of_nonneg_left hcountR hE0
      _ = 104 * (lam : ℝ) ^ 2 * ((lam : ℝ) * (2 : ℝ) ^ ((14 / 75 : ℝ) * lam)) := by rw [hE]; ring
      _ ≤ 104 * (lam : ℝ) ^ 2 * (4 * (2 : ℝ) ^ ((74 / 75 : ℝ) * lam)) :=
          mul_le_mul_of_nonneg_left h14 (by positivity)
      _ = 416 * X := by rw [hX]; ring
  calc (levels.map (fun lv => (lv.map (mergeCostFull lam)).sum)).sum
      ≤ 104 * X * levels.length + E * ((levels.map List.length).sum : ℝ) := htot
    _ ≤ 104 * X * levels.length + 416 * X := by linarith
    _ = 104 * levels.length * X + 416 * X := by ring

/-- A perfectly balanced binary tree on `j ≤ 2λ` leaves has `⌈log₂ j⌉ ≤ 1 + ⌈log₂ λ⌉` levels. -/
theorem clog_le_one_add_clog {j lam : ℕ} (hj : j ≤ 2 * lam) :
    Nat.clog 2 j ≤ 1 + Nat.clog 2 lam := by
  apply Nat.clog_le_of_le_pow
  have := Nat.le_pow_clog (b := 2) (by norm_num) lam
  rw [Nat.pow_add, pow_one]
  omega

/-- **Lemma 4.1, assembled (pp. 517–518).**  For `λ ≥ 2`, the time
`c_p λ` (partition into `≤ 2λ` chains) `+ c_r Σ_{k<λ} 2^(k - ⌈βk⌉)` (granularity reset)
`+ c_m Σ merges` (merge tree with `≤ 1 + ⌈log₂ λ⌉` levels, `≤ 2^(λ+1)` vertices per level and
`≤ 2λ` merges, each costing `mergeCostFull`) is at most
`(c_p + 10 c_r + 624 c_m) · λ² ⌈log₂ λ⌉ 2^((74/75)λ)`. -/
theorem lemma41_assembly {cp cr cm : ℝ} (hp : 0 ≤ cp) (hr : 0 ≤ cr) (hm : 0 ≤ cm) {lam : ℕ}
    (h2 : 2 ≤ lam) (levels : List (List ℕ)) (hlev : ∀ lv ∈ levels, lv.sum ≤ 2 ^ (lam + 1))
    (hcount : (levels.map List.length).sum ≤ 2 * lam)
    (hL : levels.length ≤ 1 + Nat.clog 2 lam) :
    cp * lam + cr * (∑ k ∈ range lam, (2 : ℝ) ^ (k - ceilBeta k)) +
        cm * (levels.map (fun lv => (lv.map (mergeCostFull lam)).sum)).sum ≤
      (cp + 10 * cr + 624 * cm) * lemma41Bound lam := by
  rw [lemma41Bound_eq]
  set X := (lam : ℝ) ^ 2 * (2 : ℝ) ^ ((74 / 75 : ℝ) * lam) with hX
  have hclog1 : 1 ≤ Nat.clog 2 lam := Nat.clog_pos (by norm_num) (by omega)
  have hclogR : (1 : ℝ) ≤ (Nat.clog 2 lam : ℝ) := by exact_mod_cast hclog1
  have hlR : (2 : ℝ) ≤ lam := by exact_mod_cast h2
  have hE1 : (1 : ℝ) ≤ (2 : ℝ) ^ ((74 / 75 : ℝ) * lam) :=
    Real.one_le_rpow (by norm_num) (by positivity)
  have hX0 : 0 ≤ X := by positivity
  have hB : X * (Nat.clog 2 lam : ℝ) = (lam : ℝ) ^ 2 * (Nat.clog 2 lam : ℝ) *
      (2 : ℝ) ^ ((74 / 75 : ℝ) * lam) := by rw [hX]; ring
  rw [← hB]
  -- partition
  have hpart : (lam : ℝ) ≤ X * (Nat.clog 2 lam : ℝ) := by
    have : (lam : ℝ) ≤ (lam : ℝ) ^ 2 := by nlinarith
    have : (lam : ℝ) ^ 2 ≤ X := by
      rw [hX]; nlinarith
    nlinarith
  -- reset
  have hreset : ∑ k ∈ range lam, (2 : ℝ) ^ (k - ceilBeta k) ≤ 10 * (X * (Nat.clog 2 lam : ℝ)) := by
    have h1 := resetCost_le lam
    have h2' := reset_exponent_le lam
    have : (2 : ℝ) ^ ((74 / 75 : ℝ) * lam) ≤ X * (Nat.clog 2 lam : ℝ) := by
      have hl2 : (1 : ℝ) ≤ (lam : ℝ) ^ 2 := by nlinarith
      rw [hX]
      have hpos : 0 ≤ (2 : ℝ) ^ ((74 / 75 : ℝ) * lam) := by positivity
      nlinarith
    linarith
  -- merges
  have hmerge := mergeTreeFull_le lam levels hlev hcount
  rw [← hX] at hmerge
  have hLR : (levels.length : ℝ) ≤ 1 + (Nat.clog 2 lam : ℝ) := by exact_mod_cast hL
  have hmerge' : (levels.map (fun lv => (lv.map (mergeCostFull lam)).sum)).sum ≤
      624 * (X * (Nat.clog 2 lam : ℝ)) := by
    have : 104 * (levels.length : ℝ) * X ≤ 208 * (X * (Nat.clog 2 lam : ℝ)) := by nlinarith
    nlinarith
  have i1 := mul_le_mul_of_nonneg_left hpart hp
  have i2 := mul_le_mul_of_nonneg_left hreset hr
  have i3 := mul_le_mul_of_nonneg_left hmerge' hm
  nlinarith

/-- **Lemma 4.1, assembled with the log-weighted reset** (design doc §10; the reset uses
`GranularizeSpec`, whose cost is `K (⌈log₂ K⌉ + 1)`).  For `λ ≥ 2` and `a ≥ 0`, the time
`c_p λ + c_r Σ_{k<λ} 2^(k - ⌈βk⌉) (k + a) + c_m Σ merges` is at most
`(c_p + 10 (1 + a) c_r + 624 c_m) · λ² ⌈log₂ λ⌉ 2^((74/75)λ)`. -/
theorem lemma41_assembly_log {cp cr cm a : ℝ} (hp : 0 ≤ cp) (hr : 0 ≤ cr) (hm : 0 ≤ cm)
    (ha : 0 ≤ a) {lam : ℕ} (h2 : 2 ≤ lam) (levels : List (List ℕ))
    (hlev : ∀ lv ∈ levels, lv.sum ≤ 2 ^ (lam + 1))
    (hcount : (levels.map List.length).sum ≤ 2 * lam)
    (hL : levels.length ≤ 1 + Nat.clog 2 lam) :
    cp * lam + cr * (∑ k ∈ range lam, (2 : ℝ) ^ (k - ceilBeta k) * ((k : ℝ) + a)) +
        cm * (levels.map (fun lv => (lv.map (mergeCostFull lam)).sum)).sum ≤
      (cp + 10 * (1 + a) * cr + 624 * cm) * lemma41Bound lam := by
  have h0 := lemma41_assembly hp (le_refl (0 : ℝ)) hm h2 levels hlev hcount hL
  have hreset := resetCostLog_le lam ha
  have hexp := reset_exponent_le lam
  have hB := lemma41Bound_eq lam
  have hclog1 : 1 ≤ Nat.clog 2 lam := Nat.clog_pos (by norm_num) (by omega)
  have hclogR : (1 : ℝ) ≤ (Nat.clog 2 lam : ℝ) := by exact_mod_cast hclog1
  have hlR : (2 : ℝ) ≤ lam := by exact_mod_cast h2
  have hE0 : (0 : ℝ) ≤ (2 : ℝ) ^ ((1 - beta) * lam) := (two_rpow_pos _).le
  have hE1 : (0 : ℝ) ≤ (2 : ℝ) ^ ((74 / 75 : ℝ) * lam) := (two_rpow_pos _).le
  -- (λ + a) ≤ (1 + a) λ² ⌈log₂ λ⌉
  have hpoly : (lam : ℝ) + a ≤ (1 + a) * ((lam : ℝ) ^ 2 * (Nat.clog 2 lam : ℝ)) := by
    have h1 : (lam : ℝ) ≤ (lam : ℝ) ^ 2 := by nlinarith
    have h2' : (lam : ℝ) ^ 2 ≤ (lam : ℝ) ^ 2 * (Nat.clog 2 lam : ℝ) := by nlinarith
    have h3 : (1 : ℝ) ≤ (lam : ℝ) ^ 2 * (Nat.clog 2 lam : ℝ) := by nlinarith
    nlinarith
  have hresetB : ∑ k ∈ range lam, (2 : ℝ) ^ (k - ceilBeta k) * ((k : ℝ) + a) ≤
      10 * (1 + a) * lemma41Bound lam := by
    rw [hB]
    have hl0 : (0 : ℝ) ≤ (lam : ℝ) + a := by positivity
    calc ∑ k ∈ range lam, (2 : ℝ) ^ (k - ceilBeta k) * ((k : ℝ) + a)
        ≤ 10 * ((lam : ℝ) + a) * (2 : ℝ) ^ ((1 - beta) * lam) := hreset
      _ ≤ 10 * ((1 + a) * ((lam : ℝ) ^ 2 * (Nat.clog 2 lam : ℝ))) *
            (2 : ℝ) ^ ((74 / 75 : ℝ) * lam) := by
          apply mul_le_mul (by linarith) hexp hE0
          positivity
      _ = 10 * (1 + a) * ((lam : ℝ) ^ 2 * (Nat.clog 2 lam : ℝ) *
            (2 : ℝ) ^ ((74 / 75 : ℝ) * lam)) := by ring
  have i2 := mul_le_mul_of_nonneg_left hresetB hr
  simp only [zero_mul, add_zero, mul_zero] at h0
  nlinarith

end

end Chazelle.Cost
