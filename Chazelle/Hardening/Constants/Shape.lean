module

public import Chazelle.Hardening.Program.Defs
public meta import Lean.Elab.Tactic.Basic

/-!
# Size of the constants, part 1: named pieces of `chazelleC` and `chazelleK`

`chazelleC` and `chazelleK` (`Chazelle/Hardening/Program/Defs.lean`) are closed natural-number
expressions with large repeated subterms.  This file names the pieces used by the size bounds
(`Chazelle/Hardening/Constants/Bounds.lean`).  The names are local to the size analysis; every
one is a verbatim subterm of the definitions.

* `cbMK D`: the merge constant `MergeAsm.κM …` at `D = 4` (up phase) and `D = 130` (down phase);
* `cbUpF m`, `cbLvF m₄ m₁₃₀`: the up-phase constant and the level constant of the down phase, as
  functions of the two merge constants (so that monotonicity is a `gcongr` step);
* `cbCc = ∑ i < 2^30+3, lvCnt i`: an argument of the top-level constant `cbTop = topK …`
  (the other one is `Γ = 2^(max 16 (2^30+3) + 12)`);
* `cbPot = potConst cbM cbLv`, with `cbM = cntMax (2^134) 147840`;
* with `core = 64 + cbUp + (κT + cbTop + 2 cbPot + (2^30+2) + 300) + 700`:
  `chazelleC = 4 (core + 10000) + 1` (`chazelleC_eq_core`) and
  `chazelleK = (core + 3) + core + 100 + 1` (`chazelleK_eq_core`).

The two decomposition lemmas are proved by rewriting with the equation lemmas of the pieces until
both sides are syntactically equal, so neither the elaborator nor the kernel ever compares
arithmetic terms that are not identical (such a comparison could evaluate the towers inside).
For the same reason every named closed piece has a regular definition (not `+`, `*`, `^`) at the
head of its value: an equation lemma `c = a + b` is checked by unfolding `+` first and evaluating
`a + b`.
-/

namespace Chazelle.Hardening.Program

open Chazelle Chazelle.Core

@[expose] public section

set_option linter.unusedVariables false in
/-- The fusion constant `fuseκ (asmK κE κ₀ κL) κBuild` of the merge, with the event,
initial-candidate and loop constants `κE`, `κ₀`, `κL` of the sweep (verbatim). -/
def cbFK : ℕ → ℕ :=
  FuseAsm.fuseκ
    (SweepIo.asmK
      (fun D => SweepEv.κI + (fun D => SweepEv.runA D (SweepEv.κW D) (SweepEv.κGen D) 200 56000 400
        ((fun D => 24 * SweepEv.κOrg (fun D => SweepEv.κGen D + 40000) (fun D => SweepEv.κGen D +
        SweepEv.stbK + 60000) (fun D => 44200 + 11040 + (fun D => 11041 + (fun x => 60000) D) D) D
        + 45 * 40000 + 400) D) ((fun x => 200000) D)) D + 5)
      (SweepIo.κ0 (fun D => (11106 + 20000000) * (D + 2)) fun D => (fun x => SweepIo.S0C.kIn 11106)
        D + SweepIo.S0C.qK 11106)
      (fun D => 5 * (fun D => SweepIo.κ0 (fun D => (11106 + 20000000) * (D + 2)) (fun D => (fun x
        => SweepIo.S0C.kIn 11106) D + SweepIo.S0C.qK 11106) D + (fun D => 2 * SweepEv.κGen D +
        SweepIo.bruteK + SweepIo.tabK + 35007 + 30000) D + 87100) D + 21))
    BuildRam.κBuild

set_option linter.unusedVariables false in
/-- The merge constant `MergeAsm.κM …` at `D`. -/
def cbMK (D : ℕ) : ℕ :=
  MergeAsm.κM cbFK (fun D => 7 + 4 * D * (16 * D + 65))
    (Restore.κRestore Restore.findκ BuildRam.κBuild) (fun d0 x => 2 ^ (d0 + 1))
    (Gran.κGran BuildRam.κBuild 1000) (fun D => 140 * (D + 2)) D

/-- The up-phase constant as a function of the merge constant `m = cbMK 4`. -/
def cbUpF (m : ℕ) : ℕ :=
  312 *
        chzK1N (20000 + 30 * BuildRam.κBuild + 30 * Gran.κGran BuildRam.κBuild 1000 4)
          (L41.lvK m (18900 * (2 * OracleR.κq + 600503) + 3000000) + 400)
          (Gran.κGran BuildRam.κBuild 1000) OracleR.κq +
      3200 +
    300

/-- The up-phase constant. -/
def cbUp : ℕ := cbUpF (cbMK 4)

/-- The level constant of the down phase (the second argument of `potConst`), as a function of
the merge constants `m₄ = cbMK 4` and `m₁₃₀ = cbMK 130`. -/
def cbLvF (m₄ m₁₃₀ : ℕ) : ℕ :=
  DrvLS.κLv 3000
      (DrvG.rgK
        (DrvP.κP (L41.lvK m₄ (18900 * (2 * OracleR.κq + 600503) + 3000000) + 400)
          (20000 + 30 * BuildRam.κBuild + 30 * Gran.κGran BuildRam.κBuild 1000 4) BuildRam.κBuild
          (Gran.κGran BuildRam.κBuild 1000))
        m₁₃₀ (18900 * (2 * OracleR.κq + 600503) + 3000000))
      DrvX.xKappa (200000000000 * (0 ^ 2 + 1))
      (300 +
          48 *
            (200000000000 * ((172 * (18900 * (2 * OracleR.κq + 600503) + 3000000) + 23000 + 1) ^ 2
              + 1)) +
          5 * DrvR.κSpl DownNF.κSorted *
            (200000000000 * ((172 * (18900 * (2 * OracleR.κq + 600503) + 3000000) + 23000 + 1) ^ 2
              + 1)) +
        DrvD.κR Restore.findκ DownNF.κSorted 134 *
          (200000000000 * ((172 * (18900 * (2 * OracleR.κq + 600503) + 3000000) + 23000 + 1) ^ 2
            + 1))) +
    20

/-- The level constant of the down phase. -/
def cbLv : ℕ := cbLvF (cbMK 4) (cbMK 130)

/-- The bound `cntMax` on the chord counts of the down phase. -/
def cbM : ℕ := DownMath.cntMax (2 ^ (DrvR.regCap + 4)) (1120 * (DrvR.regCap + 2))

/-- The potential constant of the down phase. -/
def cbPot : ℕ := DrvR.potConst cbM cbLv

/-- The sum of the chord-count constants over the `2^30 + 3` levels. -/
def cbCc : ℕ := ∑ i ∈ Finset.range (Max.max 16 (2 ^ 30 + 2 + 1)), DrvR.lvCnt i

/-- The constant of the top level of the down phase (Lemma 3.5), the dominant term. -/
def cbTop : ℕ :=
  DrvB.BTop.topK (DrvB.κR 3000 40 + 60) (DrvR.κSpl DownNF.κSorted) 80 DownNF.κSorted cbCc
    (2 ^ (Max.max 16 (2 ^ 30 + 2 + 1) + 12))

end

public section

/-! ## Powers of two

Lemmas about `2 ^ n` stated here, so that their instance path is the one of every power in these
files: the generic lemmas reach `ℕ` through other instance paths, and unifying those with a
power whose exponent is a literal makes the elaborator try to evaluate it. -/

theorem cb_two_pow_le {n m : ℕ} (h : n ≤ m) : (2 : ℕ) ^ n ≤ 2 ^ m :=
  pow_le_pow_right₀ (by norm_num) h

theorem cb_two_pow_lt {n m : ℕ} (h : n < m) : (2 : ℕ) ^ n < 2 ^ m :=
  pow_lt_pow_right₀ (by norm_num) h

theorem cb_one_le_two_pow (n : ℕ) : 1 ≤ (2 : ℕ) ^ n := one_le_pow₀ (by norm_num)

theorem cb_two_pow_pos (n : ℕ) : 0 < (2 : ℕ) ^ n := pow_pos (by norm_num) n

theorem cb_pow_le_pow_left {a b : ℕ} (h : a ≤ b) (n : ℕ) : a ^ n ≤ b ^ n :=
  pow_le_pow_left₀ (Nat.zero_le _) h n

end

public section

open Lean Elab Tactic Meta in
/-- Close a goal `a = b` whose two sides are *syntactically* equal, by `Eq.refl a`, and fail
otherwise.  Unlike `rfl`, it never asks the elaborator to compare different terms: a definitional
comparison of terms containing the towers of `chazelleC` could evaluate them. -/
elab "cb_syn_rfl" : tactic => do
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  let some (_, a, b) := t.eq? | throwError "cb_syn_rfl: not an equation"
  unless a == b do throwError "cb_syn_rfl: the two sides are not syntactically equal"
  g.assign (← mkEqRefl a)
  replaceMainGoal []

end

set_option maxRecDepth 20000 in
/-- **`chazelleC` in terms of the named pieces**:
`chazelleC = 4 (core + 10000) + 1` with
`core = 64 + cbUp + (κT + cbTop + 2 cbPot + (2^30+2) + 300) + 700`.
Proved by rewriting with the equation lemmas of the pieces until both sides are syntactically
equal (`cb_syn_rfl`). -/
public theorem chazelleC_eq_core :
    chazelleC =
      4 * (64 + cbUp + (DrvT.κT + cbTop + 2 * cbPot + (2 ^ 30 + 2) + 300) + 700 + 10000) + 1 := by
  rewrite [cbUp, cbUpF, cbTop, cbPot, cbLv, cbLvF, cbM, cbCc, cbMK, cbMK, cbFK]
  rewrite [chazelleC, chzCfG]
  cb_syn_rfl

set_option maxRecDepth 20000 in
/-- **`chazelleK` in terms of the named pieces**: `chazelleK = (core + 3) + core + 100 + 1`. -/
public theorem chazelleK_eq_core :
    chazelleK = 64 + cbUp + (DrvT.κT + cbTop + 2 * cbPot + (2 ^ 30 + 2) + 300) + 700 + 3 +
      (64 + cbUp + (DrvT.κT + cbTop + 2 * cbPot + (2 ^ 30 + 2) + 300) + 700) + 100 + 1 := by
  rewrite [cbUp, cbUpF, cbTop, cbPot, cbLv, cbLvF, cbM, cbCc, cbMK, cbMK, cbFK]
  rewrite [chazelleK, chzKf]
  cb_syn_rfl

end Chazelle.Hardening.Program
