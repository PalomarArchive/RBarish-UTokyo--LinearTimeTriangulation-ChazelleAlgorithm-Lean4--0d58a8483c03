module

public import Chazelle.Hardening.Constants.Shape

/-!
# Size of the constants, part 3: the merge constants `cbMK 4` and `cbMK 130`

`MergeAsm.κM … D` contains `supTo (fun d => 2^(d+1)) (capF D)`, squared, with
`capF D = 7 + 4 D (16 D + 65)`, and `supTo (fun d => κRestore findκ κBuild d D) (capF D)`, whose
terms carry a factor `2^(d+1)`.  So `κM … D ≤ c_D · (2^(capF D + 1))²` with a moderate `c_D`
(`cb_κM_le`, `cb_κRestore_le`).  At `D = 4`, `capF 4 = 2071`; at `D = 130`,
`capF 130 = 1115407`:

* `cbMK 4 ≤ 10^36 · (2^2072 · 2^2072)` (`cbMK4_le`);
* `cbMK 130 ≤ 10^48 · (2^1115408 · 2^1115408)` (`cbMK130_le`).

The moderate parts (the sweep constants, `findκ`) are evaluated by `norm_num` after unfolding;
the powers `2^(capF D + 1)` are never evaluated.
-/

namespace Chazelle.Hardening.Program

open Chazelle Chazelle.Core

public section

/-! ## Generic bounds -/

theorem cb_findκ_mono {a b : ℕ} (h : a ≤ b) : Restore.findκ a ≤ Restore.findκ b := by
  unfold Restore.findκ Restore.testκ
  have h1 := Restore.testK_mono (A := a + 1) (A' := b + 1) (D := a) (D' := b) (by omega) h
  gcongr

/-- A restoration round constant at `d ≤ N` is at most `V_N · p` for `p ≥ 2^(N+1)`. -/
theorem cb_κRestore_le {κB D N F p d : ℕ} (hF : Restore.findκ (N + D) ≤ F)
    (hp : 2 ^ (N + 1) ≤ p) (hd : d ≤ N) :
    Restore.κRestore Restore.findκ κB d D ≤
      ((N + 1) * (83 + F + κB * (2 * N + 7) + 14) + N + D + 20) * p := by
  unfold Restore.κRestore Restore.C1
  have hq1 : 1 ≤ 2 ^ (d + 1) := (cb_one_le_two_pow _)
  have hq : 2 ^ (d + 1) ≤ p := (cb_two_pow_le (by omega)).trans hp
  have hp1 : 1 ≤ p := hq1.trans hq
  have hf : Restore.findκ (d + D) ≤ F := (cb_findκ_mono (by omega)).trans hF
  generalize 2 ^ (d + 1) = q at hq1 hq ⊢
  generalize Restore.findκ (d + D) = f at hf ⊢
  have hC : 40 + 21 * q + (f + 22) * q + κB * (2 * q * (d + 3) + 1) ≤
      (83 + F + κB * (2 * N + 7)) * p := by
    have e1 : 2 * q * (d + 3) + 1 ≤ (2 * N + 7) * q := by nlinarith
    have e2 : κB * (2 * q * (d + 3) + 1) ≤ κB * ((2 * N + 7) * q) := Nat.mul_le_mul_left _ e1
    have e3 : (f + 22) * q ≤ (F + 22) * q := Nat.mul_le_mul_right _ (by omega)
    have e4 : (83 + F + κB * (2 * N + 7)) * q =
        40 * q + 21 * q + (F + 22) * q + κB * ((2 * N + 7) * q) := by ring
    have e5 : (83 + F + κB * (2 * N + 7)) * q ≤ (83 + F + κB * (2 * N + 7)) * p :=
      Nat.mul_le_mul_left _ hq
    omega
  generalize 40 + 21 * q + (f + 22) * q + κB * (2 * q * (d + 3) + 1) = c at hC ⊢
  generalize 83 + F + κB * (2 * N + 7) = W at hC ⊢
  calc (d + 1) * (c + 14) + d + D + 20 ≤ (N + 1) * (W * p + 14) + N + D + 20 := by
        gcongr
    _ ≤ ((N + 1) * (W + 14) + N + D + 20) * p := by
        have h1 : (N + 1) * 14 ≤ (N + 1) * 14 * p := Nat.le_mul_of_pos_right _ hp1
        have h2 : N + D + 20 ≤ (N + D + 20) * p := Nat.le_mul_of_pos_right _ hp1
        have e : ((N + 1) * (W + 14) + N + D + 20) * p =
            (N + 1) * (W * p) + (N + 1) * 14 * p + (N + D + 20) * p := by ring
        have e' : (N + 1) * (W * p + 14) = (N + 1) * (W * p) + (N + 1) * 14 := by ring
        omega

/-- **The merge constant** is at most a moderate factor times `p²`, where `p` bounds the terms
`cR d D` and `κR d D / V` for `d ≤ capF D`. -/
theorem cb_κM_le {κF capF : ℕ → ℕ} {κR cR : ℕ → ℕ → ℕ} {κG c23 : ℕ → ℕ} {D N V p : ℕ}
    (hN : capF D = N) (hp : 1 ≤ p) (hR : ∀ d ≤ N, κR d D ≤ V * p)
    (hC : ∀ d ≤ N, cR d D ≤ p) :
    MergeAsm.κM κF capF κR cR κG c23 D ≤
      (κF D * (MergeAsm.βf c23 D + 2) + 8 * (MergeAsm.βf c23 D + 7) * V +
        κG D * (64 * MergeAsm.βf c23 D + 9) + 123) * (p * p) := by
  have h1 : MergeAsm.supTo (fun d => κR d D) (capF D) ≤ V * p :=
    Finset.sup_le fun d hd => hR d (by rw [Finset.mem_range] at hd; omega)
  have h2 : MergeAsm.supTo (fun d => cR d D) (capF D) ≤ p :=
    Finset.sup_le fun d hd => hC d (by rw [Finset.mem_range] at hd; omega)
  unfold MergeAsm.κM
  generalize MergeAsm.supTo (fun d => κR d D) (capF D) = s1 at h1 ⊢
  generalize MergeAsm.supTo (fun d => cR d D) (capF D) = s2 at h2 ⊢
  generalize MergeAsm.βf c23 D = β
  generalize κF D = a
  generalize κG D = g
  have hpp : p ≤ p * p := Nat.le_mul_of_pos_left p hp
  have hpp1 : 1 ≤ p * p := hp.trans hpp
  calc a * (β + 2) + 8 * (β + 7) * s1 + g * (8 * s2 * (8 * s2 * β + 1) + 1) + 123
      ≤ a * (β + 2) + 8 * (β + 7) * (V * p) + g * (8 * p * (8 * p * β + 1) + 1) + 123 := by
        gcongr
    _ ≤ (a * (β + 2) + 8 * (β + 7) * V + g * (64 * β + 9) + 123) * (p * p) := by
        have e1 : a * (β + 2) ≤ a * (β + 2) * (p * p) := Nat.le_mul_of_pos_right _ hpp1
        have e2 : 8 * (β + 7) * (V * p) ≤ 8 * (β + 7) * V * (p * p) := by
          rw [show 8 * (β + 7) * V * (p * p) = 8 * (β + 7) * (V * p) * p by ring]
          exact Nat.le_mul_of_pos_right _ hp
        have e3 : g * (8 * p * (8 * p * β + 1) + 1) ≤ g * ((64 * β + 9) * (p * p)) :=
          Nat.mul_le_mul_left _ (by nlinarith)
        have e4 : 123 ≤ 123 * (p * p) := Nat.le_mul_of_pos_right _ hpp1
        have e : (a * (β + 2) + 8 * (β + 7) * V + g * (64 * β + 9) + 123) * (p * p) =
            a * (β + 2) * (p * p) + 8 * (β + 7) * V * (p * p) + g * ((64 * β + 9) * (p * p)) +
              123 * (p * p) := by ring
        omega

/-! ## The moderate constants -/

/-- `findκ` at `capF 4 + 4`. -/
theorem cb_find4 : Restore.findκ (2071 + 4) ≤ 10 ^ 27 := by
  norm_num [Restore.findκ, Restore.testκ, Restore.testK, Restore.shotAK, ShotListG.shotCostG,
    ShotListG.nodeG, Restore.validK, Restore.arcScanK, Restore.arcKB, Restore.vertexK,
    Restore.exitScanK, Restore.exitKB, Restore.buildK, Restore.bodyK, Restore.normK,
    Restore.postHitK, Restore.countK, Restore.countKB, Restore.shK]

/-- `findκ` at `capF 130 + 130`. -/
theorem cb_find130 : Restore.findκ (1115407 + 130) ≤ 10 ^ 35 := by
  norm_num [Restore.findκ, Restore.testκ, Restore.testK, Restore.shotAK, ShotListG.shotCostG,
    ShotListG.nodeG, Restore.validK, Restore.arcScanK, Restore.arcKB, Restore.vertexK,
    Restore.exitScanK, Restore.exitKB, Restore.buildK, Restore.bodyK, Restore.normK,
    Restore.postHitK, Restore.countK, Restore.countKB, Restore.shK]

/-- The fusion constant at `D = 4`. -/
theorem cb_FK4 : cbFK 4 ≤ 10 ^ 17 := by
  norm_num [cbFK, FuseAsm.fuseκ, SweepIo.asmK, SweepEv.κI,
    SweepEv.runA, SweepEv.iterA, SweepEv.κW, SweepEv.κGen, SweepIo.localK, SweepIo.lh1K,
    SweepIo.regK, SweepIo.arcK, SweepIo.shotOfferK, ShotList.shotCost, SweepIo.offerFK,
    SweepIo.offerK, SweepIo.lhScanK, SweepIo.scanRK, SweepIo.scanBodyK, SweepIo.scanTestK,
    SweepEv.κOrg, SweepEv.stbK, SweepIo.bruteK, SweepIo.κ0, SweepIo.S0C.kIn, SweepIo.S0C.qK,
    SweepIo.S0C.checkK, SweepIo.S0C.hitK, SweepIo.tabK, BuildRam.κBuild]

/-- The fusion constant at `D = 130`. -/
theorem cb_FK130 : cbFK 130 ≤ 10 ^ 19 := by
  norm_num [cbFK, FuseAsm.fuseκ, SweepIo.asmK, SweepEv.κI,
    SweepEv.runA, SweepEv.iterA, SweepEv.κW, SweepEv.κGen, SweepIo.localK, SweepIo.lh1K,
    SweepIo.regK, SweepIo.arcK, SweepIo.shotOfferK, ShotList.shotCost, SweepIo.offerFK,
    SweepIo.offerK, SweepIo.lhScanK, SweepIo.scanRK, SweepIo.scanBodyK, SweepIo.scanTestK,
    SweepEv.κOrg, SweepEv.stbK, SweepIo.bruteK, SweepIo.κ0, SweepIo.S0C.kIn, SweepIo.S0C.qK,
    SweepIo.S0C.checkK, SweepIo.S0C.hitK, SweepIo.tabK, BuildRam.κBuild]

/-! ## The merge constants -/

/-- **The merge constant of the up phase**: `cbMK 4 ≤ 10^36 · 2^4144`. -/
theorem cbMK4_le : cbMK 4 ≤ 10 ^ 36 * (2 ^ 2072 * 2 ^ 2072) := by
  have key := cb_κM_le (κF := cbFK) (capF := fun D => 7 + 4 * D * (16 * D + 65))
    (κR := Restore.κRestore Restore.findκ BuildRam.κBuild) (cR := fun d0 _ => 2 ^ (d0 + 1))
    (κG := Gran.κGran BuildRam.κBuild 1000) (c23 := fun D => 140 * (D + 2)) (D := 4)
    (N := 2071) (p := 2 ^ 2072) (by norm_num) (cb_one_le_two_pow _)
    (fun d hd => cb_κRestore_le cb_find4 (cb_two_pow_le (by norm_num)) hd)
    (fun d hd => cb_two_pow_le (by omega))
  unfold cbMK
  refine key.trans (Nat.mul_le_mul_right _ ?_)
  clear key
  have h := cb_FK4
  norm_num [MergeAsm.βf, Gran.κGran, BuildRam.κBuild]
  linarith

/-- **The merge constant of the down phase**: `cbMK 130 ≤ 10^48 · 2^2230816`. -/
theorem cbMK130_le : cbMK 130 ≤ 10 ^ 48 * (2 ^ 1115408 * 2 ^ 1115408) := by
  have key := cb_κM_le (κF := cbFK) (capF := fun D => 7 + 4 * D * (16 * D + 65))
    (κR := Restore.κRestore Restore.findκ BuildRam.κBuild) (cR := fun d0 _ => 2 ^ (d0 + 1))
    (κG := Gran.κGran BuildRam.κBuild 1000) (c23 := fun D => 140 * (D + 2)) (D := 130)
    (N := 1115407) (p := 2 ^ 1115408) (by norm_num) (cb_one_le_two_pow _)
    (fun d hd => cb_κRestore_le cb_find130 (cb_two_pow_le (by norm_num)) hd)
    (fun d hd => cb_two_pow_le (by omega))
  unfold cbMK
  refine key.trans (Nat.mul_le_mul_right _ ?_)
  clear key
  have h := cb_FK130
  norm_num [MergeAsm.βf, Gran.κGran, BuildRam.κBuild]
  linarith

end

end Chazelle.Hardening.Program
