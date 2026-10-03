module

public import Chazelle.Cost.UpPhase

/-!
# The down-phase arithmetic (Chazelle §4.2, Lemma 4.2) and the linear total (Theorem 4.3)

## Lemma 4.2 (p. 518–520)
"Let `λ` be any positive grade and let `C` be an arbitrary chain in any grade `l ≥ λ`.  If a
`2^⌈βλ⌉`-granular conformal submap of `V(C)` is available in normal form, then it is possible to
compute `V(C)` in time at most `(c − 1/λ)2^l`, where `c` is some constant large enough."

The proof is an induction on `λ` (with `l` fixed): refining all regions of the submap costs at
most `a 2^l λ² (log λ) 2^(β²λ(4β/3 − 1/3))` (`= a 2^l λ² (log λ) 2^(-λ/375)` for `β = 1/5`) and
produces a `2^⌈β⌈βλ⌉⌉`-granular submap, to which the induction hypothesis applies with
`λ' = ⌈βλ⌉ ≤ λ - 1`.  **Consolidated revision** (design doc §10): with the revised granularity
schedule `γ'_λ = 2^⌈βλ⌉ + λ(⌈log₂ λ⌉ + 2) ≤ 2^(⌈βλ⌉+11)`, the pieces of a region have up to
`2^(⌈βλ⌉+11)` edges and the recursion index is shifted to `λ' = ⌈βλ⌉ + 11 < λ` (`λ ≥ 16`).  We
formalise the time bound as a function `T : ℕ → ℝ` (`T λ` = time to finish from a submap of
granularity between `2^⌈βλ⌉` and `2^(⌈βλ⌉+11)`) satisfying the recurrence
`DownRecurrence T a b l Λ`:
* `T λ ≤ b 2^l` for `λ < Λ` (base case: bounded region size, constant time per region);
* `T λ ≤ a 2^l · downOverhead λ + T (⌈βλ⌉ + 11)` for `λ ≥ Λ ≥ 16` (the inductive step).

Main results:
* `downStep_cost_le`: the region-refinement cost of the step (Lemma 2.3 region count times
  Lemma 4.1's cost at grade `⌈βλ⌉ + 11`) is `≤ 4096 Kk · 2^l · downOverhead λ` (`λ ≥ 14`).
* `DownRecurrence.le_linear`: `T λ ≤ (b + 4500³ · 3000 · a) · 2^l` for all `λ` (the clean
  linear solution; `Σ_λ λ³ 2^(-λ/375) ≤ 4500³ · 3000`).
* `DownRecurrence.paper_form`: the paper's statement `T λ ≤ (c − 1/λ) 2^l` for `λ ≥ 1`, for any
  `c ≥ b + 1`, provided the threshold `Λ ≥ 1500 · a · 7500⁵` ("for `λ` large enough").
* `overhead_le_telescoping`: `a λ² ⌈log₂ λ⌉ 2^(-λ/375) ≤ 1/(λ-1) - 1/λ` for
  `λ ≥ max(2, 1500 · a · 7500⁵)` (the paper's final inequality, explicit threshold).

## Theorem 4.3 (p. 521)
* `total_linear`: up phase + down phase (Lemma 4.2 with `λ = l = p`) + final stage
  (`F ≤ c₃ n`, visibility map to triangulation) `≤ totalConst · n` for `n = 2^p + 1`, where
  `totalConst = 304 (c₀ + 34200³ c₁ + 27 c₂) + b + 4500³ · 3000 · a + c₃`.
* `padding_le`: padding `N ≥ 2` vertices to `n = 2^p + 1`, `p = ⌈log₂ (N - 1)⌉`, gives
  `N ≤ n ≤ 2N`; `total_linear_padded` restates the total as `≤ 2 · totalConst · N`.
-/

namespace Chazelle.Cost

public section

open Finset

/-! ### The down-phase overhead -/

/-- Lemma 4.2's overhead factor `λ² ⌈log₂ λ⌉ 2^(β²λ(4β/3 − 1/3))` (`= λ²⌈log₂ λ⌉2^(-λ/375)`). -/
@[expose] noncomputable def downOverhead (lam : ℕ) : ℝ :=
  (lam : ℝ) ^ 2 * (Nat.clog 2 lam : ℝ) * (2 : ℝ) ^ (beta ^ 2 * lam * (4 * beta / 3 - 1 / 3))

theorem downOverhead_eq (lam : ℕ) :
    downOverhead lam = (lam : ℝ) ^ 2 * (Nat.clog 2 lam : ℝ) * (2 : ℝ) ^ (-(lam : ℝ) / 375) := by
  unfold downOverhead
  congr 2
  have := downPhase_exponent
  calc beta ^ 2 * lam * (4 * beta / 3 - 1 / 3) = (beta ^ 2 * (4 * beta / 3 - 1 / 3)) * lam := by ring
    _ = -(lam : ℝ) / 375 := by rw [this]; ring

theorem downOverhead_nonneg (lam : ℕ) : 0 ≤ downOverhead lam := by
  rw [downOverhead_eq]
  have := two_rpow_pos (-(lam : ℝ) / 375)
  positivity

/-- `downOverhead λ ≤ λ³ 2^(-λ/375)`. -/
theorem downOverhead_le_cubic (lam : ℕ) :
    downOverhead lam ≤ (lam : ℝ) ^ 3 * (2 : ℝ) ^ (-(lam : ℝ) / 375) := by
  rw [downOverhead_eq]
  have hclog : (Nat.clog 2 lam : ℝ) ≤ lam := by exact_mod_cast clog_two_le_self lam
  have hq : (0 : ℝ) ≤ (2 : ℝ) ^ (-(lam : ℝ) / 375) := (two_rpow_pos _).le
  apply mul_le_mul_of_nonneg_right _ hq
  have : (0 : ℝ) ≤ (lam : ℝ) ^ 2 := by positivity
  calc (lam : ℝ) ^ 2 * (Nat.clog 2 lam : ℝ) ≤ (lam : ℝ) ^ 2 * lam :=
        mul_le_mul_of_nonneg_left hclog this
    _ = (lam : ℝ) ^ 3 := by ring

/-- `Σ_{j<n} downOverhead j ≤ 4500³ · 3000`. -/
theorem sum_downOverhead_le (n : ℕ) :
    ∑ j ∈ range n, downOverhead j ≤ 4500 ^ 3 * 3000 := by
  calc ∑ j ∈ range n, downOverhead j
      ≤ ∑ j ∈ range n, (j : ℝ) ^ 3 * (2 : ℝ) ^ (-(j : ℝ) / 375) :=
        Finset.sum_le_sum (fun j _ => downOverhead_le_cubic j)
    _ ≤ (4 * ((3 : ℕ) : ℝ) * ((375 : ℕ) : ℝ)) ^ 3 * (8 * ((375 : ℕ) : ℝ)) :=
        sum_natPow_mul_two_rpow_neg_le 3 375 (by norm_num) n
    _ = 4500 ^ 3 * 3000 := by push_cast; ring

/-! ### The cost of one refinement step of Lemma 4.2 -/

/-- `2^(-⌈βλ⌉/75) ≤ 2^(-λ/375)`. -/
theorem two_rpow_neg_ceilBeta_le (lam : ℕ) :
    (2 : ℝ) ^ (-((ceilBeta lam : ℕ) : ℝ) / 75) ≤ (2 : ℝ) ^ (-(lam : ℝ) / 375) := by
  apply two_rpow_le_two_rpow
  have := beta_mul_le_ceilBeta lam
  rw [beta_eq] at this
  linarith

/-- `⌈βλ⌉ + 11 ≤ λ` for `λ ≥ 14`. -/
theorem ceilBeta_add_eleven_le {lam : ℕ} (h : 14 ≤ lam) : ceilBeta lam + 11 ≤ lam := by
  have hb0 : (0 : ℝ) ≤ beta := by rw [beta_eq]; norm_num
  have hc : ((ceilBeta lam : ℕ) : ℝ) < beta * lam + 1 :=
    Nat.ceil_lt_add_one (mul_nonneg hb0 (Nat.cast_nonneg lam))
  have hl : (14 : ℝ) ≤ lam := by exact_mod_cast h
  rw [beta_eq] at hc
  have : ((ceilBeta lam : ℕ) : ℝ) + 10 < lam := by linarith
  have : ceilBeta lam + 10 < lam := by exact_mod_cast this
  omega

/-- `⌈βλ⌉ + 11 < λ` for `λ ≥ 16` (the shifted recursion index decreases). -/
theorem ceilBeta_add_eleven_lt {lam : ℕ} (h : 16 ≤ lam) : ceilBeta lam + 11 < lam := by
  have hb0 : (0 : ℝ) ≤ beta := by rw [beta_eq]; norm_num
  have hc : ((ceilBeta lam : ℕ) : ℝ) < beta * lam + 1 :=
    Nat.ceil_lt_add_one (mul_nonneg hb0 (Nat.cast_nonneg lam))
  have hl : (16 : ℝ) ≤ lam := by exact_mod_cast h
  rw [beta_eq] at hc
  have : ((ceilBeta lam : ℕ) : ℝ) + 11 < lam := by linarith
  exact_mod_cast this

/-- **The refinement step of Lemma 4.2 (pp. 519–520), explicit form, with the revised
granularity schedule** (design doc §10: `γ'_λ = 2^⌈βλ⌉ + λ(⌈log₂ λ⌉ + 2) ≤ 2^(⌈βλ⌉ + 11)`, so
the pieces of a region have at most `2^μ` edges with `μ = ⌈βλ⌉ + 11`).  Let `14 ≤ λ ≤ l`.
Suppose the (at least `2^⌈βλ⌉`-granular) submap of the grade-`l` chain has
`R ≤ K (2^l / 2^⌈βλ⌉ + 1)` regions (Lemma 2.3) and each region is refined in time at most
`k · μ² ⌈log₂ μ⌉ 2^((74/75)μ)` (a constant number of calls to Lemma 4.1 on pieces with at most
`2^μ` edges, plus a constant number of merges).  Then the total time is at most
`4096 K k · 2^l λ² ⌈log₂ λ⌉ 2^(β²λ(4β/3 − 1/3))` (the shift costs the factor `2^11`). -/
theorem downStep_cost_le {K k : ℝ} (hK : 0 ≤ K) (hk : 0 ≤ k) {lam l : ℕ} (h14 : 14 ≤ lam)
    (hl : lam ≤ l) {R : ℝ} (hR : R ≤ K * ((2 : ℝ) ^ l / (2 : ℝ) ^ (ceilBeta lam) + 1)) :
    R * (k * lemma41Bound (ceilBeta lam + 11)) ≤
      4096 * K * k * ((2 : ℝ) ^ l * downOverhead lam) := by
  set c := ceilBeta lam with hcdef
  set μ := c + 11 with hμdef
  have hμl : μ ≤ lam := ceilBeta_add_eleven_le h14
  have hcl : c ≤ lam := by omega
  have hX : 0 ≤ k * lemma41Bound μ := mul_nonneg hk (lemma41Bound_nonneg μ)
  refine le_trans (mul_le_mul_of_nonneg_right hR hX) ?_
  rw [lemma41Bound_eq, downOverhead_eq]
  -- polynomial part
  have hpoly : (μ : ℝ) ^ 2 * (Nat.clog 2 μ : ℝ) ≤ (lam : ℝ) ^ 2 * (Nat.clog 2 lam : ℝ) := by
    have h1 : (μ : ℝ) ≤ lam := by exact_mod_cast hμl
    have h2 : (Nat.clog 2 μ : ℝ) ≤ Nat.clog 2 lam := by
      exact_mod_cast Nat.clog_mono_right 2 hμl
    have h0 : (0 : ℝ) ≤ μ := Nat.cast_nonneg μ
    have h3 : (μ : ℝ) ^ 2 ≤ (lam : ℝ) ^ 2 := pow_le_pow_left₀ h0 h1 2
    exact mul_le_mul h3 h2 (Nat.cast_nonneg _) (by positivity)
  -- exponential part: (2^l/2^c + 1) 2^((74/75)μ) ≤ 4096 · 2^l 2^(-λ/375)
  have hexp : ((2 : ℝ) ^ l / (2 : ℝ) ^ c + 1) * (2 : ℝ) ^ ((74 / 75 : ℝ) * μ) ≤
      4096 * ((2 : ℝ) ^ l * (2 : ℝ) ^ (-(lam : ℝ) / 375)) := by
    have hμR : ((μ : ℕ) : ℝ) = (c : ℝ) + 11 := by rw [hμdef]; push_cast; ring
    have hsplit : (2 : ℝ) ^ ((74 / 75 : ℝ) * μ) =
        (2 : ℝ) ^ c * ((2 : ℝ) ^ (11 : ℝ) * (2 : ℝ) ^ (-((μ : ℕ) : ℝ) / 75)) := by
      rw [← Real.rpow_natCast (2 : ℝ) c, two_rpow_mul_two_rpow, two_rpow_mul_two_rpow]
      congr 1
      rw [hμR]
      ring
    have h2c : (0 : ℝ) < (2 : ℝ) ^ c := by positivity
    have hcl' : (2 : ℝ) ^ c ≤ (2 : ℝ) ^ l := pow_le_pow_right₀ (by norm_num) (hcl.trans hl)
    have hq : (2 : ℝ) ^ (-((μ : ℕ) : ℝ) / 75) ≤ (2 : ℝ) ^ (-(lam : ℝ) / 375) := by
      refine le_trans (two_rpow_le_two_rpow ?_) (two_rpow_neg_ceilBeta_le lam)
      rw [hμR]
      linarith
    have hq0 : (0 : ℝ) ≤ (2 : ℝ) ^ (-((μ : ℕ) : ℝ) / 75) := (two_rpow_pos _).le
    have h11 : (2 : ℝ) ^ (11 : ℝ) = 2048 := by norm_num
    rw [hsplit, h11]
    have e : ((2 : ℝ) ^ l / (2 : ℝ) ^ c + 1) * ((2 : ℝ) ^ c * (2048 * (2 : ℝ) ^ (-((μ : ℕ) : ℝ) / 75))) =
        2048 * (((2 : ℝ) ^ l + (2 : ℝ) ^ c) * (2 : ℝ) ^ (-((μ : ℕ) : ℝ) / 75)) := by
      field_simp
    rw [e]
    have h2l : (0 : ℝ) ≤ (2 : ℝ) ^ l := by positivity
    have : ((2 : ℝ) ^ l + (2 : ℝ) ^ c) * (2 : ℝ) ^ (-((μ : ℕ) : ℝ) / 75) ≤
        (2 * (2 : ℝ) ^ l) * (2 : ℝ) ^ (-(lam : ℝ) / 375) :=
      mul_le_mul (by linarith) hq hq0 (by positivity)
    nlinarith
  have hP0 : (0 : ℝ) ≤ (μ : ℝ) ^ 2 * (Nat.clog 2 μ : ℝ) := by positivity
  have hE0 : (0 : ℝ) ≤ (2 : ℝ) ^ l / (2 : ℝ) ^ c + 1 := by positivity
  have hq75 : (0 : ℝ) ≤ (2 : ℝ) ^ ((74 / 75 : ℝ) * μ) := (two_rpow_pos _).le
  calc K * ((2 : ℝ) ^ l / (2 : ℝ) ^ c + 1) *
        (k * ((μ : ℝ) ^ 2 * (Nat.clog 2 μ : ℝ) * (2 : ℝ) ^ ((74 / 75 : ℝ) * μ)))
      = K * k * ((μ : ℝ) ^ 2 * (Nat.clog 2 μ : ℝ)) *
          (((2 : ℝ) ^ l / (2 : ℝ) ^ c + 1) * (2 : ℝ) ^ ((74 / 75 : ℝ) * μ)) := by ring
    _ ≤ K * k * ((lam : ℝ) ^ 2 * (Nat.clog 2 lam : ℝ)) *
          (4096 * ((2 : ℝ) ^ l * (2 : ℝ) ^ (-(lam : ℝ) / 375))) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left hpoly (mul_nonneg hK hk)) hexp
          (mul_nonneg hE0 hq75)
        exact mul_nonneg (mul_nonneg hK hk) (by positivity)
    _ = 4096 * K * k * ((2 : ℝ) ^ l *
          ((lam : ℝ) ^ 2 * (Nat.clog 2 lam : ℝ) * (2 : ℝ) ^ (-(lam : ℝ) / 375))) := by ring

/-! ### The recurrence of Lemma 4.2 and its solution -/

/-- The recurrence of Lemma 4.2 for a chain of grade `l`, with the revised granularity schedule
(design doc §10): `T λ` bounds the time to compute `V(C)` from a conformal submap whose
granularity `γ` satisfies `2^⌈βλ⌉ ≤ γ ≤ 2^(⌈βλ⌉ + 11)`.  Below the threshold `Λ ≥ 16` the base
case applies (cost `≤ b 2^l`); from `Λ` on, one refinement step costs `≤ a 2^l · downOverhead λ`
(`downStep_cost_le`) and leaves a submap of granularity `γ'_μ + 8` with `μ = ⌈βλ⌉ + 11`, i.e.
the problem at `λ' = ⌈βλ⌉ + 11 < λ` (`ceilBeta_add_eleven_lt`).  The paper's recursion is at
`⌈βλ⌉`; the shift by `11` absorbs the lower-order term of the revised schedule. -/
structure DownRecurrence (T : ℕ → ℝ) (a b : ℝ) (l Λ : ℕ) : Prop where
  sixteen_le : 16 ≤ Λ
  base : ∀ lam, lam < Λ → T lam ≤ b * (2 : ℝ) ^ l
  step : ∀ lam, Λ ≤ lam → T lam ≤ a * (2 : ℝ) ^ l * downOverhead lam + T (ceilBeta lam + 11)

/-- Unrolled solution of the recurrence:
`T λ ≤ b 2^l + a 2^l Σ_{j ≤ λ} downOverhead j`. -/
theorem DownRecurrence.le_sum {T : ℕ → ℝ} {a b : ℝ} {l Λ : ℕ} (h : DownRecurrence T a b l Λ)
    (ha : 0 ≤ a) (lam : ℕ) :
    T lam ≤ b * (2 : ℝ) ^ l + a * (2 : ℝ) ^ l * ∑ j ∈ range (lam + 1), downOverhead j := by
  have h2l : (0 : ℝ) ≤ (2 : ℝ) ^ l := by positivity
  have hsum_nonneg : ∀ n, 0 ≤ ∑ j ∈ range n, downOverhead j :=
    fun n => Finset.sum_nonneg (fun j _ => downOverhead_nonneg j)
  induction lam using Nat.strong_induction_on with
  | _ lam ih =>
    rcases Nat.lt_or_ge lam Λ with hlt | hge
    · have := h.base lam hlt
      have : 0 ≤ a * (2 : ℝ) ^ l * ∑ j ∈ range (lam + 1), downOverhead j :=
        mul_nonneg (mul_nonneg ha h2l) (hsum_nonneg _)
      linarith
    · have hstep := h.step lam hge
      have hμlt : ceilBeta lam + 11 < lam := ceilBeta_add_eleven_lt (le_trans h.sixteen_le hge)
      have hih := ih (ceilBeta lam + 11) hμlt
      have hsub : ∑ j ∈ range (ceilBeta lam + 11 + 1), downOverhead j ≤
          ∑ j ∈ range lam, downOverhead j :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr (by omega))
          (fun j _ _ => downOverhead_nonneg j)
      rw [Finset.sum_range_succ]
      have := mul_le_mul_of_nonneg_left hsub (mul_nonneg ha h2l)
      nlinarith

/-- **Lemma 4.2, clean linear form.**  Under the recurrence, for every `λ`,
`T λ ≤ (b + 4500³ · 3000 · a) · 2^l`. -/
theorem DownRecurrence.le_linear {T : ℕ → ℝ} {a b : ℝ} {l Λ : ℕ} (h : DownRecurrence T a b l Λ)
    (ha : 0 ≤ a) (lam : ℕ) :
    T lam ≤ (b + 4500 ^ 3 * 3000 * a) * (2 : ℝ) ^ l := by
  have h1 := h.le_sum ha lam
  have h2 := sum_downOverhead_le (lam + 1)
  have h2l : (0 : ℝ) ≤ (2 : ℝ) ^ l := by positivity
  have := mul_le_mul_of_nonneg_left h2 (mul_nonneg ha h2l)
  nlinarith

/-- `a λ⁵ 2^(-λ/375) ≤ 1` once `λ ≥ 1500 · a · 7500⁵` (`a ≥ 0`). -/
theorem quintic_overhead_le_one {a : ℝ} (ha : 0 ≤ a) {lam : ℕ}
    (hlam : 1500 * a * 7500 ^ 5 ≤ lam) :
    a * (lam : ℝ) ^ 5 * (2 : ℝ) ^ (-(lam : ℝ) / 375) ≤ 1 := by
  have h5 := natPow_le_two_rpow 5 750 (by norm_num) lam
  have e : (2 * ((5 : ℕ) : ℝ) * ((750 : ℕ) : ℝ)) = 7500 := by norm_num
  rw [e] at h5
  have h1 := nat_le_two_rpow 750 (by norm_num) lam
  push_cast at h1
  set E := (2 : ℝ) ^ ((lam : ℝ) / 750) with hE
  have hE0 : 0 < E := two_rpow_pos _
  have hsplit : (2 : ℝ) ^ (-(lam : ℝ) / 375) * E * E = 1 := by
    rw [hE, two_rpow_mul_two_rpow, two_rpow_mul_two_rpow]
    have : -(lam : ℝ) / 375 + (lam : ℝ) / 750 + (lam : ℝ) / 750 = 0 := by ring
    rw [this, Real.rpow_zero]
  -- a · 7500^5 ≤ E
  have haE : a * 7500 ^ 5 ≤ E := by
    have : 1500 * (a * 7500 ^ 5) ≤ 1500 * E := by nlinarith
    linarith
  have hq : 0 ≤ (2 : ℝ) ^ (-(lam : ℝ) / 375) := (two_rpow_pos _).le
  calc a * (lam : ℝ) ^ 5 * (2 : ℝ) ^ (-(lam : ℝ) / 375)
      ≤ a * (7500 ^ 5 * E) * (2 : ℝ) ^ (-(lam : ℝ) / 375) := by
        apply mul_le_mul_of_nonneg_right _ hq
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast h5) ha
    _ = (a * 7500 ^ 5) * ((2 : ℝ) ^ (-(lam : ℝ) / 375) * E) := by ring
    _ ≤ E * ((2 : ℝ) ^ (-(lam : ℝ) / 375) * E) :=
        mul_le_mul_of_nonneg_right haE (mul_nonneg hq hE0.le)
    _ = 1 := by rw [← hsplit]; ring

/-- **The paper's final inequality in Lemma 4.2 (p. 520), explicit threshold.**
For `a ≥ 0` and `λ ≥ max(2, 1500 · a · 7500⁵)`:
`a λ² ⌈log₂ λ⌉ 2^(β²λ(4β/3 − 1/3)) ≤ 1/(λ-1) - 1/λ`. -/
theorem overhead_le_telescoping {a : ℝ} (ha : 0 ≤ a) {lam : ℕ} (h2 : 2 ≤ lam)
    (hlam : 1500 * a * 7500 ^ 5 ≤ lam) :
    a * downOverhead lam ≤ 1 / ((lam : ℝ) - 1) - 1 / lam := by
  have hl2 : (2 : ℝ) ≤ lam := by exact_mod_cast h2
  have hq : 0 ≤ (2 : ℝ) ^ (-(lam : ℝ) / 375) := (two_rpow_pos _).le
  have hquint := quintic_overhead_le_one ha hlam
  have hcub := downOverhead_le_cubic lam
  have hne1 : (lam : ℝ) - 1 ≠ 0 := by
    have : (0 : ℝ) < (lam : ℝ) - 1 := by linarith
    exact this.ne'
  have hne0 : (lam : ℝ) ≠ 0 := by
    have : (0 : ℝ) < (lam : ℝ) := by linarith
    exact this.ne'
  have htel : 1 / ((lam : ℝ) - 1) - 1 / lam = 1 / ((lam : ℝ) * ((lam : ℝ) - 1)) := by
    rw [div_sub_div _ _ hne1 hne0]
    ring
  rw [htel, le_div_iff₀ (by nlinarith)]
  -- a · D · λ(λ-1) ≤ a λ³ 2^(-λ/375) · λ² ≤ 1
  have hD0 := downOverhead_nonneg lam
  have hll : (lam : ℝ) * ((lam : ℝ) - 1) ≤ (lam : ℝ) ^ 2 := by nlinarith
  calc a * downOverhead lam * ((lam : ℝ) * ((lam : ℝ) - 1))
      ≤ a * ((lam : ℝ) ^ 3 * (2 : ℝ) ^ (-(lam : ℝ) / 375)) * (lam : ℝ) ^ 2 := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left hcub ha) hll (by nlinarith)
        exact mul_nonneg ha (by positivity)
    _ = a * (lam : ℝ) ^ 5 * (2 : ℝ) ^ (-(lam : ℝ) / 375) := by ring
    _ ≤ 1 := hquint

/-- **Lemma 4.2 in the paper's form (p. 518).**  If `T` satisfies the recurrence with a threshold
`Λ ≥ 1500 · a · 7500⁵` (the paper's "for `λ` large enough"), then for every `c ≥ b + 1` and every
positive grade `λ`, `T λ ≤ (c − 1/λ) 2^l`. -/
theorem DownRecurrence.paper_form {T : ℕ → ℝ} {a b : ℝ} {l Λ : ℕ}
    (h : DownRecurrence T a b l Λ) (ha : 0 ≤ a) (hΛ : 1500 * a * 7500 ^ 5 ≤ Λ)
    {c : ℝ} (hc : b + 1 ≤ c) :
    ∀ lam, 1 ≤ lam → T lam ≤ (c - 1 / (lam : ℝ)) * (2 : ℝ) ^ l := by
  have h2l : (0 : ℝ) < (2 : ℝ) ^ l := by positivity
  intro lam
  induction lam using Nat.strong_induction_on with
  | _ lam ih =>
    intro hlam1
    have hl1 : (1 : ℝ) ≤ lam := by exact_mod_cast hlam1
    rcases Nat.lt_or_ge lam Λ with hlt | hge
    · have hb := h.base lam hlt
      have hinv : 1 / (lam : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact hl1
      have : b * (2 : ℝ) ^ l ≤ (c - 1 / (lam : ℝ)) * (2 : ℝ) ^ l :=
        mul_le_mul_of_nonneg_right (by linarith) h2l.le
      linarith
    · have h16 : 16 ≤ lam := le_trans h.sixteen_le hge
      have h2 : 2 ≤ lam := by omega
      have hstep := h.step lam hge
      have hμ : ceilBeta lam + 11 < lam := ceilBeta_add_eleven_lt h16
      have hμ1 : 1 ≤ ceilBeta lam + 11 := by omega
      have hih := ih (ceilBeta lam + 11) hμ hμ1
      have hμR : ((ceilBeta lam + 11 : ℕ) : ℝ) ≤ (lam : ℝ) - 1 := by
        have : ceilBeta lam + 11 + 1 ≤ lam := by omega
        have : ((ceilBeta lam + 11 + 1 : ℕ) : ℝ) ≤ lam := by exact_mod_cast this
        push_cast at this ⊢
        linarith
      have hμ1R : (1 : ℝ) ≤ ((ceilBeta lam + 11 : ℕ) : ℝ) := by exact_mod_cast hμ1
      have hinv : 1 / ((lam : ℝ) - 1) ≤ 1 / ((ceilBeta lam + 11 : ℕ) : ℝ) :=
        one_div_le_one_div_of_le (by linarith) hμR
      have htel := overhead_le_telescoping ha h2 (le_trans hΛ (by exact_mod_cast hge))
      -- combine
      have e1 : a * (2 : ℝ) ^ l * downOverhead lam = (a * downOverhead lam) * (2 : ℝ) ^ l := by ring
      have i1 : (a * downOverhead lam) * (2 : ℝ) ^ l ≤
          (1 / ((lam : ℝ) - 1) - 1 / lam) * (2 : ℝ) ^ l :=
        mul_le_mul_of_nonneg_right htel h2l.le
      have i2 : (c - 1 / ((ceilBeta lam + 11 : ℕ) : ℝ)) * (2 : ℝ) ^ l ≤
          (c - 1 / ((lam : ℝ) - 1)) * (2 : ℝ) ^ l :=
        mul_le_mul_of_nonneg_right (by linarith) h2l.le
      calc T lam ≤ a * (2 : ℝ) ^ l * downOverhead lam + T (ceilBeta lam + 11) := hstep
        _ ≤ (1 / ((lam : ℝ) - 1) - 1 / lam) * (2 : ℝ) ^ l +
            (c - 1 / ((lam : ℝ) - 1)) * (2 : ℝ) ^ l := by rw [e1]; linarith
        _ = (c - 1 / (lam : ℝ)) * (2 : ℝ) ^ l := by ring

/-! ### Theorem 4.3: the linear total -/

/-- The explicit constant of the whole algorithm:
`304 (c₀ + 34200³ c₁ + 27 c₂) + b + 4500³ · 3000 · a + c₃`. -/
@[expose] noncomputable def totalConst (c₀ c₁ c₂ a b c₃ : ℝ) : ℝ :=
  304 * upSlackConst c₀ c₁ c₂ + (b + 4500 ^ 3 * 3000 * a) + c₃

/-- **Theorem 4.3, arithmetic skeleton.**  Let `n = 2^p + 1`.  Suppose
* the up phase costs `upPhaseCost c₀ c₁ c₂ p` (grades `0..p`, see `Chazelle.Cost.UpPhase`);
* the down phase costs `T p`, where `T` satisfies Lemma 4.2's recurrence for the chain `P` of
  grade `l = p` (the up phase leaves a `2^⌈βp⌉`-granular submap of `V(P)`, so `λ = p`);
* the final stage (visibility map to triangulation, [6], [11]) costs `F ≤ c₃ n`.
Then the total is at most `totalConst c₀ c₁ c₂ a b c₃ · n`. -/
theorem total_linear {c₀ c₁ c₂ a b c₃ : ℝ} (h₀ : 0 ≤ c₀) (h₁ : 0 ≤ c₁) (h₂ : 0 ≤ c₂)
    (ha : 0 ≤ a) (hb : 0 ≤ b) {T : ℕ → ℝ} {p Λ : ℕ}
    (hT : DownRecurrence T a b p Λ) {F : ℝ} (hF : F ≤ c₃ * ((2 : ℝ) ^ p + 1)) :
    upPhaseCost c₀ c₁ c₂ p + T p + F ≤ totalConst c₀ c₁ c₂ a b c₃ * ((2 : ℝ) ^ p + 1) := by
  have hup := upPhaseCost_le h₀ h₁ h₂ p
  have hdown := hT.le_linear ha p
  have hK : 0 ≤ upSlackConst c₀ c₁ c₂ := by unfold upSlackConst; positivity
  have h2p : (0 : ℝ) ≤ (2 : ℝ) ^ p := by positivity
  have hB : 0 ≤ b + 4500 ^ 3 * 3000 * a := by positivity
  unfold totalConst
  nlinarith

/-- Padding (Chazelle p. 516): a curve with `N ≥ 2` vertices is padded to `n = 2^p + 1`
vertices, `p = ⌈log₂ (N - 1)⌉`; then `N ≤ 2^p + 1 ≤ 2N`. -/
theorem padding_le {N : ℕ} (hN : 2 ≤ N) :
    N ≤ 2 ^ (Nat.clog 2 (N - 1)) + 1 ∧ 2 ^ (Nat.clog 2 (N - 1)) + 1 ≤ 2 * N := by
  have h1 : N - 1 ≤ 2 ^ Nat.clog 2 (N - 1) := Nat.le_pow_clog (by norm_num) (N - 1)
  refine ⟨by omega, ?_⟩
  rcases Nat.lt_or_ge (N - 1) 2 with hlt | hge
  · have : N - 1 = 1 := by omega
    rw [this, Nat.clog_one_right]
    omega
  · have h2 := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) (x := N - 1) (by omega)
    have hp : 1 ≤ Nat.clog 2 (N - 1) := by
      by_contra hcon
      have : Nat.clog 2 (N - 1) = 0 := by omega
      rw [this] at h1
      omega
    have : 2 ^ Nat.clog 2 (N - 1) = 2 * 2 ^ (Nat.clog 2 (N - 1)).pred := by
      rw [← Nat.pow_succ', Nat.succ_pred_eq_of_pos hp]
    omega

/-- **Theorem 4.3 for an arbitrary number `N ≥ 2` of vertices.**  With `p = ⌈log₂ (N - 1)⌉`
(padding to `n = 2^p + 1 ≤ 2N` vertices), the total time is at most
`2 · totalConst c₀ c₁ c₂ a b c₃ · N`. -/
theorem total_linear_padded {c₀ c₁ c₂ a b c₃ : ℝ} (h₀ : 0 ≤ c₀) (h₁ : 0 ≤ c₁) (h₂ : 0 ≤ c₂)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (h₃ : 0 ≤ c₃) {T : ℕ → ℝ} {N Λ : ℕ} (hN : 2 ≤ N)
    (hT : DownRecurrence T a b (Nat.clog 2 (N - 1)) Λ) {F : ℝ}
    (hF : F ≤ c₃ * ((2 : ℝ) ^ (Nat.clog 2 (N - 1)) + 1)) :
    upPhaseCost c₀ c₁ c₂ (Nat.clog 2 (N - 1)) + T (Nat.clog 2 (N - 1)) + F ≤
      2 * totalConst c₀ c₁ c₂ a b c₃ * N := by
  have h := total_linear h₀ h₁ h₂ ha hb hT hF
  have hpad := (padding_le hN).2
  have hpadR : (2 : ℝ) ^ (Nat.clog 2 (N - 1)) + 1 ≤ 2 * (N : ℝ) := by exact_mod_cast hpad
  have hK : 0 ≤ totalConst c₀ c₁ c₂ a b c₃ := by
    unfold totalConst upSlackConst; positivity
  calc upPhaseCost c₀ c₁ c₂ (Nat.clog 2 (N - 1)) + T (Nat.clog 2 (N - 1)) + F
      ≤ totalConst c₀ c₁ c₂ a b c₃ * ((2 : ℝ) ^ (Nat.clog 2 (N - 1)) + 1) := h
    _ ≤ totalConst c₀ c₁ c₂ a b c₃ * (2 * (N : ℝ)) := mul_le_mul_of_nonneg_left hpadR hK
    _ = 2 * totalConst c₀ c₁ c₂ a b c₃ * N := by ring

end

end Chazelle.Cost
