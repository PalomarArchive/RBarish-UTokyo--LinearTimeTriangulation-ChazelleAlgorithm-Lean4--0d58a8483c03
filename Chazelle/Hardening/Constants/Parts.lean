module

public import Chazelle.Hardening.Constants.Count
public import Chazelle.Hardening.Constants.Merge

/-!
# Size of the constants, part 4: the summands of the core constant

`core + 10000 = cbTop + S` with `S = cbUp + κT + 2 cbPot + 1073752890`
(`Chazelle/Hardening/Constants/Shape.lean`).  Here:

* **the dominant term**: `15 Q ≤ cbTop ≤ 16 Q` with `Q = 242590 · cbCc · Γ²`, `Γ = 2^(2^30+15)`
  (`cbTop_bounds`): `topK κR κS κD κB Cc Γ = κR (3Cc+1)(5Γ+9)(Γ+3) + …` has the factor `Γ²`, and
  `κR = DrvB.κR 3000 40 + 60 = 242590`;
* the up phase: `cbUp ≤ 10^102 · 2^4144` (`cbUp_le`);
* the level constant: `cbLv ≤ 10^117 · 2^2230816` (`cbLv_le`), and
  `cbPot ≤ 10^136 · (cbM + 1) · 2^2230816` (`cbPot_le`);
* hence `4 S + 1 ≤ Q` (`cb_S_le`): the rest is negligible against `Γ² = 2^(2^31+30)`.

Closed pieces are never unfolded by `unfold`/`simp` (a definitional unfolding makes the kernel
compare, and possibly evaluate, the two sides): the bounds are proved for variables
(`cb_pot_le`, `cb_upF_le`, …) and instantiated.  `omega` is never called with a tower
(`2^(2^30+…)`, `2^1115408`) in its context (it expands ground powers), and no goal with a tower
is closed by `rfl`, `rw` or `positivity` (they may evaluate): equations are closed by
`cb_syn_rfl` (syntactic equality only).
-/

namespace Chazelle.Hardening.Program

open Chazelle Chazelle.Core

public section

/-! ## The top level -/

/-- `topK` with the values of the named constants is `≈ 15 κR Cc Γ²`. -/
theorem cb_topK_bounds {x g : ℕ} (hx : 1024 ≤ x) (hg : 1048576 ≤ g) :
    15 * (242590 * x * g ^ 2) ≤ DrvB.BTop.topK 242590 144000 80 24000 x g ∧
      DrvB.BTop.topK 242590 144000 80 24000 x g ≤ 16 * (242590 * x * g ^ 2) := by
  unfold DrvB.BTop.topK
  obtain ⟨x', rfl⟩ : ∃ x', x = x' + 1024 := ⟨x - 1024, by omega⟩
  obtain ⟨g', rfl⟩ : ∃ g', g = g' + 1048576 := ⟨g - 1048576, by omega⟩
  constructor
  · ring_nf
    omega
  · ring_nf
    omega

theorem cb_κR' : DrvB.κR 3000 40 + 60 = 242590 := by
  unfold DrvB.κR DrvB.ptA DrvB.visK DrvD.scanK
  norm_num

theorem cb_κS : DrvR.κSpl DownNF.κSorted = 144000 := by
  unfold DrvR.κSpl DownNF.κSorted
  norm_num

/-- `Γ² = 2^(2^31+30)` for `Γ = 2^(2^30+15)` (rewriting only). -/
theorem cbΓ_sq : ((2 : ℕ) ^ (2 ^ 30 + 15)) ^ 2 = 2 ^ (2 ^ 31 + 30) := by
  rewrite [← pow_mul, show (2 ^ 30 + 15) * 2 = 2 ^ 31 + 30 by norm_num]
  cb_syn_rfl

theorem cbΓ_ge : 1048576 ≤ (2 : ℕ) ^ (2 ^ 30 + 15) :=
  calc (1048576 : ℕ) = 2 ^ 20 := by norm_num
    _ ≤ 2 ^ (2 ^ 30 + 15) := cb_two_pow_le (by norm_num)

/-- `cbTop` with the values of its moderate arguments and `Γ = 2^(2^30+15)`. -/
theorem cbTop_eq : cbTop = DrvB.BTop.topK 242590 144000 80 24000 cbCc (2 ^ (2 ^ 30 + 15)) := by
  rewrite [cbTop, cb_κR', cb_κS, show DownNF.κSorted = 24000 from rfl,
    show Max.max 16 (2 ^ 30 + 2 + 1) + 12 = 2 ^ 30 + 15 by norm_num]
  cb_syn_rfl

/-- **The dominant term**: `15 Q ≤ cbTop ≤ 16 Q`, `Q = 242590 · cbCc · Γ²`. -/
theorem cbTop_bounds :
    15 * (242590 * cbCc * (2 ^ (2 ^ 30 + 15)) ^ 2) ≤ cbTop ∧
      cbTop ≤ 16 * (242590 * cbCc * (2 ^ (2 ^ 30 + 15)) ^ 2) := by
  have hx : 1024 ≤ cbCc := le_trans (by have := cbM_ge; omega) cbCc_bounds.1
  rewrite [cbTop_eq]
  exact cb_topK_bounds hx cbΓ_ge

/-! ## The up phase -/

theorem cb_clog840 : Nat.clog 2 (Up.l23c 4) = 10 := by
  apply le_antisymm
  · exact Nat.clog_le_of_le_pow (by norm_num [Up.l23c])
  · exact (Nat.lt_clog_iff_pow_lt (by norm_num)).2 (by norm_num [Up.l23c])

theorem cb_upF_mono {a b : ℕ} (h : a ≤ b) : cbUpF a ≤ cbUpF b := by
  unfold cbUpF chzK1N L41.lvK
  gcongr

theorem cb_upF_le (X : ℕ) (hX : 1 ≤ X) : cbUpF (10 ^ 36 * X) ≤ 10 ^ 102 * X := by
  unfold cbUpF chzK1N L41.lvK
  rw [cb_clog840]
  unfold Gran.κGran BuildRam.κBuild OracleR.κq Up.l23c
  norm_num
  omega

/-- **The up-phase constant**: `cbUp ≤ 10^102 · 2^4144`. -/
theorem cbUp_le : cbUp ≤ 10 ^ 102 * (2 ^ 2072 * 2 ^ 2072) :=
  (cb_upF_mono cbMK4_le).trans
    (cb_upF_le _ (Nat.mul_le_mul (cb_one_le_two_pow _) (cb_one_le_two_pow _)))

/-! ## The level and potential constants of the down phase -/

theorem cb_lvF_mono {a b c d : ℕ} (h1 : a ≤ b) (h2 : c ≤ d) : cbLvF a c ≤ cbLvF b d := by
  unfold cbLvF DrvLS.κLv DrvG.rgK DrvP.κP DrvP.κLst L41.lvK DrvG.mcK
  gcongr

theorem cb_κRD : DrvD.κR Restore.findκ DownNF.κSorted 134 ≤ 10 ^ 66 := by
  norm_num [DrvD.κR, DrvD.C2, DrvD.scanK, DrvR.κSpl, DownNF.κSorted, Restore.findκ,
    Restore.testκ, Restore.testK, Restore.shotAK, ShotListG.shotCostG, ShotListG.nodeG,
    Restore.validK, Restore.arcScanK, Restore.arcKB, Restore.vertexK, Restore.exitScanK,
    Restore.exitKB, Restore.buildK, Restore.bodyK, Restore.normK, Restore.postHitK,
    Restore.countK, Restore.countKB, Restore.shK]

theorem cb_lvF_le (X : ℕ) (hX : 1 ≤ X) : cbLvF (10 ^ 36 * X) (10 ^ 48 * X) ≤ 10 ^ 117 * X := by
  have hR := cb_κRD
  unfold cbLvF DrvLS.κLv DrvG.rgK DrvP.κP DrvP.κLst L41.lvK DrvG.mcK
  generalize DrvD.κR Restore.findκ DownNF.κSorted 134 = r at hR ⊢
  unfold OracleR.κq Gran.κGran BuildRam.κBuild DrvX.xKappa DrvR.κSpl DownNF.κSorted
  norm_num
  linarith

/-- The two exponents of the merge constants: `2^4144 ≤ 2^2230816`. -/
theorem cb_X4_le : (2 : ℕ) ^ 2072 * 2 ^ 2072 ≤ 2 ^ 1115408 * 2 ^ 1115408 :=
  Nat.mul_le_mul (cb_two_pow_le (by norm_num))
    (cb_two_pow_le (by norm_num))

/-- **The level constant of the down phase**: `cbLv ≤ 10^117 · 2^2230816`. -/
theorem cbLv_le : cbLv ≤ 10 ^ 117 * (2 ^ 1115408 * 2 ^ 1115408) :=
  (cb_lvF_mono (cbMK4_le.trans (Nat.mul_le_mul_left _ cb_X4_le)) cbMK130_le).trans
    (cb_lvF_le _ (Nat.mul_le_mul (cb_one_le_two_pow _) (cb_one_le_two_pow _)))

theorem cb_pot_le {M L X : ℕ} (hlv : L ≤ 10 ^ 117 * X) :
    DrvR.potConst M L ≤ 10 ^ 136 * ((M + 1) * X) := by
  unfold DrvR.potConst DrvR.lvlConst
  calc 4500 ^ 3 * 3000 * (4096 * (M + 1) * (4 * L))
      ≤ 4500 ^ 3 * 3000 * (4096 * (M + 1) * (4 * (10 ^ 117 * X))) := by gcongr
    _ = (4500 ^ 3 * 3000 * 4096 * 4 * 10 ^ 117) * ((M + 1) * X) := by ring
    _ ≤ 10 ^ 136 * ((M + 1) * X) := Nat.mul_le_mul_right _ (by norm_num)

/-- **The potential constant of the down phase**: `cbPot ≤ 10^136 (cbM + 1) 2^2230816`. -/
theorem cbPot_le : cbPot ≤ 10 ^ 136 * ((cbM + 1) * (2 ^ 1115408 * 2 ^ 1115408)) :=
  cb_pot_le cbLv_le

/-! ## The rest is negligible -/

set_option exponentiation.threshold 1000 in
/-- `10^138 · 2^2230816 ≤ Γ²`. -/
theorem cb_W_ge : 10 ^ 138 * (2 ^ 1115408 * 2 ^ 1115408) ≤ ((2 : ℕ) ^ (2 ^ 30 + 15)) ^ 2 := by
  rewrite [cbΓ_sq, ← pow_add 2 1115408 1115408]
  calc 10 ^ 138 * 2 ^ (1115408 + 1115408) ≤ 2 ^ 459 * 2 ^ (1115408 + 1115408) :=
        Nat.mul_le_mul_right _ (by norm_num)
    _ = 2 ^ (459 + (1115408 + 1115408)) := (pow_add _ _ _).symm
    _ ≤ 2 ^ (2 ^ 31 + 30) := cb_two_pow_le (by norm_num)

/-- The arithmetic of `cb_S_le`, on variables. -/
theorem cb_S_aux {U T0 P M Cc X W : ℕ} (hX : 1 ≤ X) (hM : 1 ≤ M) (hMC : M ≤ Cc)
    (hT0 : T0 ≤ 1600000000)
    (hU : U ≤ 10 ^ 102 * X) (hP : P ≤ 10 ^ 136 * ((M + 1) * X)) (hW : 10 ^ 138 * X ≤ W) :
    4 * (U + T0 + 2 * P + 1073752890) + 1 ≤ 242590 * Cc * W := by
  have e1 : (M + 1) * X = M * X + X := by ring
  have e2 : X ≤ M * X := Nat.le_mul_of_pos_left X hM
  have e3 : M * (10 ^ 138 * X) ≤ M * W := Nat.mul_le_mul_left _ hW
  have e4 : M * W ≤ 242590 * Cc * W := Nat.mul_le_mul_right _ (by omega)
  have e5 : M * (10 ^ 138 * X) = 10 ^ 138 * (M * X) := by ring
  rw [e1] at hP
  linarith

/-- **The non-dominant summands are negligible**: `4 S + 1 ≤ Q`. -/
theorem cb_S_le :
    4 * (cbUp + DrvT.κT + 2 * cbPot + 1073752890) + 1 ≤
      242590 * cbCc * (2 ^ (2 ^ 30 + 15)) ^ 2 := by
  have hU : cbUp ≤ 10 ^ 102 * (2 ^ 1115408 * 2 ^ 1115408) :=
    cbUp_le.trans (Nat.mul_le_mul_left _ cb_X4_le)
  have hX : 1 ≤ (2 : ℕ) ^ 1115408 * 2 ^ 1115408 :=
    Nat.mul_le_mul (cb_one_le_two_pow _) (cb_one_le_two_pow _)
  have hM : 1 ≤ cbM := le_trans (by norm_num) cbM_ge
  -- `DrvT.κT` is passed as a variable: unifying it with its value inside this sum would make
  -- the kernel evaluate the sum
  exact cb_S_aux hX hM cbCc_bounds.1 (le_of_eq (rfl : DrvT.κT = 1600000000)) hU cbPot_le cb_W_ge

end

end Chazelle.Hardening.Program
