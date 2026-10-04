module

public import Chazelle.Core.RestorePrune

/-!
# WP-E, the search: walk vertices of a light piece

A piece of an arc with weight at most `1` (a kind-`0` piece of the cutter) starts on walk edge
`e₀` (its first key is in `[e₀, e₀ + 1)`).  If the walk has at most `7` uncounted edges, every walk
vertex in the piece's closed key interval is `(e₀ + t) mod n` for some `t < 10`: the edges
strictly between `e₀` and the vertex lie inside the interval, at most one of them is counted.
-/

namespace Chazelle.Core

namespace Restore

@[expose] public section

open Set
open Chazelle.Chain (sideInArc)

/-- **The walk vertices of a light piece.** -/
theorem kind0_cover (M : Model) {ks ke : ℝ} {e₀ v : ℕ} (he₀ : e₀ < M.W.n)
    (hks : (e₀ : ℝ) ≤ ks ∧ ks < e₀ + 1) (hv : v < M.W.n) (hin : ClosedArc ks ke v)
    (hwt : M.arcWt ks ke ≤ 1) (hunc : {p | p < M.W.n ∧ ¬ M.counted p}.ncard ≤ 7) :
    ∃ t, t < 10 ∧ (e₀ + t) % M.W.n = v := by
  set n := M.W.n with hn
  -- the edges whose middle is inside the interval
  set S : Set ℕ := {p | p < n ∧ sideInArc ks ke ((p : ℝ) + 1 / 2)} with hS
  have hfinI : (Iio n).Finite := finite_Iio n
  have hSle : S.ncard ≤ 8 := by
    have hsub : S ⊆ {p : ℕ | p < n ∧ M.counted p ∧ ∃ t : ℝ, 0 < t ∧ t < 1 ∧
        sideInArc ks ke (p + t)} ∪ {p | p < n ∧ ¬ M.counted p} := by
      rintro p ⟨hp, hpin⟩
      by_cases hc : M.counted p
      · exact Or.inl ⟨hp, hc, 1 / 2, by norm_num, by norm_num, hpin⟩
      · exact Or.inr ⟨hp, hc⟩
    have hf : ({p : ℕ | p < n ∧ M.counted p ∧ ∃ t : ℝ, 0 < t ∧ t < 1 ∧
        sideInArc ks ke (p + t)} ∪ {p | p < n ∧ ¬ M.counted p}).Finite :=
      hfinI.subset (by rintro p (⟨hp, -⟩ | ⟨hp, -⟩) <;> exact hp)
    calc S.ncard ≤ _ := ncard_le_ncard hsub hf
      _ ≤ _ := ncard_union_le _ _
      _ ≤ 1 + 7 := Nat.add_le_add hwt hunc
  by_cases hle : e₀ ≤ v
  · by_cases hd : v - e₀ < 10
    · exact ⟨v - e₀, hd, by rw [Nat.add_sub_cancel' hle, Nat.mod_eq_of_lt hv]⟩
    exfalso
    have hv1 : (e₀ : ℝ) + 1 < v := by
      have : e₀ + 1 < v := by omega
      exact_mod_cast this
    -- `v ≤ ke` when the interval does not wrap
    have hT : (↑(Finset.Ioo e₀ v) : Set ℕ) ⊆ S := by
      intro p hp
      simp only [Finset.coe_Ioo, mem_Ioo] at hp
      have hp1 : (e₀ : ℝ) + 1 ≤ p := by exact_mod_cast hp.1
      have hp2 : (p : ℝ) + 1 ≤ v := by exact_mod_cast hp.2
      refine ⟨by omega, ?_⟩
      unfold sideInArc
      split_ifs with h
      · refine ⟨by linarith, ?_⟩
        rcases hin with hin | hin | hin
        · unfold sideInArc at hin; rw [ite_eq_left h] at hin; linarith [hin.2]
        · linarith
        · linarith
      · left; linarith
    have := ncard_le_ncard hT (hfinI.subset fun p hp => hp.1)
    rw [ncard_coe_finset, Nat.card_Ioo] at this
    omega
  · push Not at hle
    by_cases hd : v + n - e₀ < 10
    · refine ⟨v + n - e₀, hd, ?_⟩
      rw [show e₀ + (v + n - e₀) = v + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hv]
    exfalso
    have hve : (v : ℝ) < e₀ := by exact_mod_cast hle
    -- the interval wraps: `v ≤ ke ≤ ks`
    have hwrap : (v : ℝ) ≤ ke ∧ ¬ ks < ke := by
      rcases hin with hin | hin | hin
      · unfold sideInArc at hin
        split_ifs at hin with h
        · linarith [hin.1]
        · rcases hin with hin | hin
          · linarith
          · exact ⟨hin.le, h⟩
      · linarith
      · refine ⟨hin.le, fun h => ?_⟩; linarith
    have hT : (↑(Finset.Ioo e₀ n ∪ Finset.range v) : Set ℕ) ⊆ S := by
      intro p hp
      simp only [Finset.coe_union, Finset.coe_Ioo, Finset.coe_range, mem_union, mem_Ioo,
        mem_Iio] at hp
      rcases hp with hp | hp
      · have hp1 : (e₀ : ℝ) + 1 ≤ p := by exact_mod_cast hp.1
        refine ⟨hp.2, ?_⟩
        unfold sideInArc; rw [ite_eq_right hwrap.2]; exact Or.inl (by linarith)
      · have hp2 : (p : ℝ) + 1 ≤ v := by exact_mod_cast hp
        refine ⟨by omega, ?_⟩
        unfold sideInArc; rw [ite_eq_right hwrap.2]; exact Or.inr (by linarith [hwrap.1])
    have := ncard_le_ncard hT (hfinI.subset fun p hp => hp.1)
    rw [ncard_coe_finset, Finset.card_union_of_disjoint, Nat.card_Ioo, Finset.card_range]
      at this
    · omega
    · rw [Finset.disjoint_left]
      intro p hp hp'
      simp only [Finset.mem_Ioo, Finset.mem_range] at hp hp'
      omega

/-- A chain model has `7` uncounted edges (the box and the up slit). -/
theorem chain_unc (C : Chain) :
    {p | p < (chainModel C).W.n ∧ ¬ (chainModel C).counted p}.ncard ≤ 7 := by
  have hn : (chainModel C).W.n = 2 * C.m + 7 := C.sideWalk_n _
  have hsub : {p | p < (chainModel C).W.n ∧ ¬ (chainModel C).counted p} ⊆
      ↑(Finset.range 6 ∪ {2 * C.m + 6}) := by
    rintro p ⟨hp, hc⟩
    change ¬ (6 ≤ p ∧ p < 2 * C.m + 6) at hc
    rw [hn] at hp
    simp only [Finset.coe_union, Finset.coe_range, Finset.coe_singleton, mem_union, mem_Iio,
      mem_singleton_iff]
    omega
  calc _ ≤ _ := ncard_le_ncard hsub (Finset.finite_toSet _)
    _ = (Finset.range 6 ∪ {2 * C.m + 6}).card := ncard_coe_finset _
    _ ≤ (Finset.range 6).card + ({2 * C.m + 6} : Finset ℕ).card := Finset.card_union_le _ _
    _ = 7 := by simp

/-- The interior model counts every edge. -/
theorem interior_unc (Q : Polygon) :
    {p | p < (interiorModel Q).W.n ∧ ¬ (interiorModel Q).counted p}.ncard ≤ 7 := by
  have : {p | p < (interiorModel Q).W.n ∧ ¬ (interiorModel Q).counted p} = ∅ := by
    ext p; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and, not_not]
    intro _; trivial
  rw [this, ncard_empty]; omega

end

end Restore

end Chazelle.Core
