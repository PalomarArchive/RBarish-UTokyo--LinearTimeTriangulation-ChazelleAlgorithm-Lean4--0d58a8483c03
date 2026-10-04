module

public import Chazelle.Core.SweepMachine6L

/-!
# The sweep (WP-D), mirror of `SweepMachine7`

Mirror (sweep with `i = 1`, generated from `SweepMachine7.lean` by exchanging the roles of `C₁` and
`C₂`).
-/

namespace Chazelle.Core

@[expose] public section

open Set Filter Topology Metric
open Chazelle.Chain (SideAttach sideInArc sidePt sideLeft sideCross freeIn regionsIn)
open WalkEmbed

namespace Sweep

section Machine

variable (J : Merge.Junction)

/-- **The top of `C` lies in `C₂` when the box of `C` lies inside the left stretch.** -/
theorem top_left_of_boxL (h : 2 * J.whole.m - tpos J.whole J.m₁ < 2 * J.m₂) :
    J.left.top.2 ≤ J.right.top.2 := by
  have h1 := J.one_le_m₂
  have h2 := J.one_le_m₁
  have hT := J.whole.topIdx_le
  have hTl : J.m₁ < J.whole.topIdx := by
    simp only [Merge.Junction.whole_m] at hT h
    unfold tpos bS Chain.sideS at h
    simp only [Merge.Junction.whole_m] at h
    cases hb : J.whole.sideBeta <;> simp only [hb, Bool.false_eq_true, ↓reduceIte] at h
    · rw [Nat.mod_eq_of_lt (show J.m₁ + 2 * (J.m₁ + J.m₂) - (2 * (J.m₁ + J.m₂) - J.whole.topIdx) <
        2 * (J.m₁ + J.m₂) by omega)] at h
      omega
    · by_contra hc
      rw [Nat.mod_eq_sub_mod (show 2 * (J.m₁ + J.m₂) ≤
          J.m₁ + 2 * (J.m₁ + J.m₂) - J.whole.topIdx by omega),
        Nat.mod_eq_of_lt (by omega)] at h
      omega
  have e : J.right.top = J.whole.top := by
    unfold Chain.top
    rw [right_topIdx_eq J hTl, ← Merge.Junction.whole_vertex_add,
      show J.m₁ + (J.whole.topIdx - J.m₁) = J.whole.topIdx by omega]
  rw [e]
  exact J.left_top_le

/-- **The positions of the left stretch in the walk of `C₂`**: tour positions, unless the box of `C`
lies inside the left stretch. -/
theorem left_pos_casesL {d : ℕ} (hd : d < rL1 J + rL2 J) :
    (∃ i, i < 2 * J.m₂ ∧
      (6 + tpos J.right 0 + dq (rL1 J) (rδ J) d) % (chainModel J.right).W.n = i + 6) ∨
    2 * J.whole.m - tpos J.whole J.m₁ < 2 * J.m₂ := by
  have hn₁ : (chainModel J.right).W.n = 2 * J.right.m + 7 := cm_n J.right
  have hτ := tpos_lt J.right 0
  have hm1 : J.right.m = J.m₂ := rfl
  rw [hm1] at hτ hn₁
  unfold rL1 rL2 rδ dq at *
  by_cases hA : 2 * J.whole.m - tpos J.whole J.m₁ < 2 * J.m₂
  · exact Or.inr hA
  · left
    simp only [ite_eq_right hA] at hd ⊢
    rw [hn₁]
    by_cases hN : 2 * J.m₂ ≤ 2 * J.right.m - tpos J.right 0
    · simp only [ite_eq_left hN] at hd ⊢
      rw [hm1] at hN
      have hτ0 : tpos J.right 0 = 0 := by omega
      refine ⟨d, by omega, ?_⟩
      rw [hτ0]
      split_ifs <;> (rw [Nat.mod_eq_of_lt (by omega)]; ring)
    · simp only [ite_eq_right hN] at hd ⊢
      rw [hm1] at hN hd ⊢
      split_ifs with hdl
      · exact ⟨tpos J.right 0 + d, by omega, by rw [Nat.mod_eq_of_lt (by omega)]; ring⟩
      · refine ⟨tpos J.right 0 + d - 2 * J.m₂, by omega, ?_⟩
        rw [show 6 + tpos J.right 0 + (d + 7) = (tpos J.right 0 + d - 2 * J.m₂ + 6) +
          (2 * J.m₂ + 7) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

/-- **A point of `C₁` at a position of the left stretch is the shared vertex.** -/
theorem left_stretch_ptL (hP : J.P.Simple)
    {d : ℕ} (hd : d < rL1 J + rL2 J) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1)
    (hx : sidePt (chainModel J.whole).W
      ((6 + tpos J.whole J.m₁ + d) % (chainModel J.whole).W.n) t ∈ J.left.set) :
    sidePt (chainModel J.whole).W
      ((6 + tpos J.whole J.m₁ + d) % (chainModel J.whole).W.n) t = J.shared := by
  have hC := corr_right0 J hP (S₂ := ∅) (empty_subset _) finite_empty
  have hleft : ∀ y, y ∈ J.right.set → y ∈ J.left.set → y = J.shared := by
    intro y h1 h2
    have := (Set.ext_iff.1 (J.left_inter_right hP) y).1 ⟨h2, h1⟩
    exact this
  rw [hC.sidePt_eq hd t] at hx ⊢
  set q := (6 + tpos J.right 0 + dq (rL1 J) (rδ J) d) % (chainModel J.right).W.n with hq
  have hqn : q < (chainModel J.right).W.n := Nat.mod_lt _ hC.n₂_pos
  -- a tour position gives a point of `C₂`
  have htour : ∀ i, i ≤ 2 * J.right.m → (i = 2 * J.right.m → t = 0) → q = i + 6 →
      sidePt (chainModel J.right).W q t = J.shared := by
    intro i hi hit hqi
    rw [hqi] at hx ⊢
    exact hleft _ (J.right.sideWalk_tour_pt_mem J.right.sideBeta hi hit ht0 ht1) hx
  rcases left_pos_casesL J hd with ⟨i, hi, hqi⟩ | hA
  · exact htour i (by rw [show J.right.m = J.m₂ from rfl]; omega) (fun h => by
      rw [show J.right.m = J.m₂ from rfl] at h; omega) hqi
  · -- the box of `C` in the left stretch: points of the box block of `C₂` are not on `C₁`
    have htop := top_left_of_boxL J hA
    rw [cm_W] at hx hqn
    have hb := J.left.abs_le_coordBound_of_mem_set hx
    have hR : Jordan.coordBound J.left.P < J.right.radius := by
      rw [FuseMath.radius_of_P J (C' := J.right) rfl, ← FuseMath.radius_of_P J (C' := J.left) rfl]
      exact J.left.coordBound_lt_radius
    have htopR := J.right.top_snd_lt_radius
    have hx2 := J.left.snd_le_top_of_mem_set hx
    obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := J.right.sidePt_box J.right.sideBeta t
    rcases J.right.sideWalk_pos_cases J.right.sideBeta hqn ht0 with (hp5 | ⟨hq6, htp⟩) | ⟨i, hi, hqi, hit⟩
    · exfalso
      have hq' : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
      rcases hq' with hq' | hq' | hq' | hq' | hq' | hq' <;> rw [hq'] at hx hb hx2
      · rw [h0] at hb; simp only at hb; have := (abs_le.1 hb.2).2; linarith
      · rw [h1] at hb; simp only at hb; have := (abs_le.1 hb.1).1; linarith
      · rw [h2] at hb; simp only at hb; have := (abs_le.1 hb.2).1; linarith
      · rw [h3] at hb; simp only at hb; have := (abs_le.1 hb.1).2; linarith
      · rw [h4] at hb; simp only at hb; have := (abs_le.1 hb.2).2; linarith
      · -- down the slit of `C₂`: the point is the top of `C₂`
        rw [h5] at hx hx2 hb
        simp only at hx2 hb
        have ht1' : t ≤ 1 := ht1.le
        have hy : J.right.top.2 + (1 - t) * (J.right.radius - J.right.top.2) ≤ J.left.top.2 := by
          nlinarith
        have : 0 < (1 - t) * (J.right.radius - J.right.top.2) := mul_pos (by linarith) (by linarith)
        linarith
    · exfalso
      rw [hq6] at hx hb hx2
      rw [h6] at hx hb hx2
      simp only at hx2
      -- up the slit of `C₂` above its top, at a height `≤ top(C₁) ≤ top(C₂)`
      have hpos : 0 < t * (J.right.radius - J.right.top.2) := mul_pos htp (by linarith)
      linarith
    · exact htour i hi hit hqi

/-- **The points of `C₁` other than the shared vertex are on the right stretch**: every position of
the walk of `C` whose point is such a point has its offset in `(0, L)`. -/
theorem off_right_pt_of_vntL (hP : J.P.Simple)
    (hT1 : TopStrict J.left) (hv : VNotTopM J) {S₁ : Set (Set Point)} (hS₁ : S₁ ⊆ Merge.augChords J.left)
    (hS₁f : S₁.Finite) {p : ℕ} (hp : p < (chainModel J.whole).W.n) {t : ℝ} (ht0 : 0 ≤ t)
    (ht1 : t < 1) (hx : sidePt (chainModel J.whole).W p t ∈ J.left.set)
    (hxv : sidePt (chainModel J.whole).W p t ≠ J.shared) :
    0 < off (chainModel J.whole).W.n ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) : ℕ) : ℝ) (p + t) ∧
      off (chainModel J.whole).W.n ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) : ℕ) : ℝ) (p + t) <
        ((lL1 J + lL2 J : ℕ) : ℝ) := by
  have hC := corr_right0 J hP (S₂ := ∅) (empty_subset _) finite_empty
  have hCr := corr_left J hP hT1 hS₁ hS₁f
  set n := (chainModel J.whole).W.n with hndef
  set gL := 6 + tpos J.whole J.m₁ with hgL
  set g := 6 + tpos J.whole (J.m₁ + 2 * J.m₂) with hg
  have hsum := rlen_add_llenL J hv
  have hbase := base_leftL J hv
  have hrl := lL1_add_lL2 J
  have hll := rL1_add_rL2 J
  obtain ⟨hpd, -⟩ := hC.decomp hp ht0 ht1
  set d := dOf n gL p with hd
  have hdn : d < n := dOf_lt (by omega) _ _
  by_cases hdl : d < rlen J
  · exfalso
    apply hxv
    rw [← hpd] at hx ⊢
    exact left_stretch_ptL J hP (by omega) ht0 ht1 hx
  · -- the position is in the right stretch
    have e : p = (g + (d - rlen J)) % n := by
      rw [← hpd, hgL, ← hbase, Nat.mod_add_mod, ← hg]
      rw [show g + llen J + d = (g + (d - rlen J)) + n by omega, Nat.add_mod_right]
    have hoff : off (n : ℝ) (g : ℝ) (p + t) = ((d - rlen J : ℕ) : ℝ) + t := by
      rw [e]
      exact off_key hCr.hg (by omega) ht0 ht1
    rw [hoff, hrl]
    refine ⟨?_, ?_⟩
    · rcases Nat.eq_zero_or_pos (d - rlen J) with h0 | h0
      · rcases ht0.lt_or_eq with htp | htp
        · rw [h0]; push_cast; linarith
        · exfalso
          apply hxv
          rw [e, h0, ← htp, add_zero]
          have := sidePt_off_zeroL J hP hT1 hS₁ hS₁f (p := g % n) (Nat.mod_lt _ (by omega)) le_rfl
            one_pos (by
              rw [show ((g % n : ℕ) : ℝ) + 0 = ((((g + 0) % n : ℕ)) : ℝ) + 0 by simp]
              rw [off_key hCr.hg (by omega) le_rfl one_pos]; simp)
          rwa [show g % n = (g + 0) % n by simp]
      · have : (1 : ℝ) ≤ ((d - rlen J : ℕ) : ℝ) := by exact_mod_cast h0
        linarith
    · have hlt : d - rlen J < llen J := by omega
      have : ((d - rlen J : ℕ) : ℝ) + 1 ≤ (llen J : ℝ) := by exact_mod_cast hlt
      linarith

/-- **The points of `C₁` other than the shared vertex are on the right stretch** (general form;
when the shared vertex is the top of `C`, the box block of `C` lies between the two stretches and
carries no point of `C₁`). -/
theorem off_right_ptL (hP : J.P.Simple) (hT1 : TopStrict J.left)
    {S₁ : Set (Set Point)} (hS₁ : S₁ ⊆ Merge.augChords J.left)
    (hS₁f : S₁.Finite) {p : ℕ} (hp : p < (chainModel J.whole).W.n) {t : ℝ} (ht0 : 0 ≤ t)
    (ht1 : t < 1) (hx : sidePt (chainModel J.whole).W p t ∈ J.left.set)
    (hxv : sidePt (chainModel J.whole).W p t ≠ J.shared) :
    0 < off (chainModel J.whole).W.n ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) : ℕ) : ℝ) (p + t) ∧
      off (chainModel J.whole).W.n ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) : ℕ) : ℝ) (p + t) <
        ((lL1 J + lL2 J : ℕ) : ℝ) := by
  by_cases hv : VNotTopM J
  · exact off_right_pt_of_vntL J hP hT1 hv hS₁ hS₁f hp ht0 ht1 hx hxv
  have hn : (chainModel J.whole).W.n = 2 * J.whole.m + 7 := cm_n J.whole
  have hm : J.whole.m = J.m₁ + J.m₂ := rfl
  have hτ := tpos_lt J.whole (J.m₁ + 2 * J.m₂)
  have h1 := J.one_le_m₂
  have h2 := J.one_le_m₁
  unfold VNotTopM at hv
  have hrl : lL1 J + lL2 J = 2 * J.m₁ := by
    rw [lL1_add_lL2]; unfold llen; rw [ite_eq_right (by omega)]
  have hT2' : tpos J.whole J.m₁ = 2 * J.m₁ ∨
      tpos J.whole J.m₁ = 0 := by
    rw [tpos_secondL J]
    rcases (show tpos J.whole (J.m₁ + 2 * J.m₂) = 0 ∨ tpos J.whole (J.m₁ + 2 * J.m₂) + 2 * J.m₁ = 2 * J.whole.m by omega)
      with h | h
    · left; rw [h, zero_add, Nat.mod_eq_of_lt (by omega)]
    · right; rw [h, Nat.mod_self]
  have hll : rL1 J + rL2 J = 2 * J.m₂ := by
    rw [rL1_add_rL2]; unfold rlen; rw [ite_eq_right (by omega)]
  -- no box position carries a point of the chain
  have hbox : ¬ (p ≤ 5 ∨ (p = 2 * J.whole.m + 6 ∧ 0 < t)) := fun hb =>
    (J.whole.sideWalk_box_pt J.whole.sideBeta hb ht0 ht1).1 (J.left_set_subset hx)
  have hg : 6 + tpos J.whole (J.m₁ + 2 * J.m₂) < (chainModel J.whole).W.n := by omega
  -- the copies of the shared vertex at the walk vertices `6 + τ` and `6 + τ + 2 m₂`
  have hv0 : (chainModel J.whole).W.vtx (6 + tpos J.whole (J.m₁ + 2 * J.m₂)) = J.shared := by
    have := walk_tour J.whole (J.m₁ + 2 * J.m₂) 0 (by omega)
    rw [add_zero, Nat.mod_eq_of_lt hg, tourV_left J (Nat.zero_le _), tourV_left_zero] at this
    exact this
  have htop6 : (chainModel J.whole).W.vtx 6 = (chainModel J.whole).W.vtx (2 * J.whole.m + 6) := by
    rw [cm_W, J.whole.sideWalk_vtx_six, J.whole.sideWalk_vtx_tour _ le_rfl,
      J.whole.sideTour_two_m]
  -- the left stretch carries no point of `C₁` but the shared vertex
  have hleft : ∀ d, d < 2 * J.m₂ →
      p = (6 + tpos J.whole J.m₁ + d) % (chainModel J.whole).W.n → False := by
    intro d hd hpd
    apply hxv
    rw [hpd] at hx ⊢
    exact left_stretch_ptL J hP (by omega) ht0 ht1 hx
  -- the right stretch
  have hright : ∀ d, d < 2 * J.m₁ → p = (6 + tpos J.whole (J.m₁ + 2 * J.m₂) + d) % (chainModel J.whole).W.n →
      0 < off (chainModel J.whole).W.n ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) : ℕ) : ℝ) (p + t) ∧
      off (chainModel J.whole).W.n ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) : ℕ) : ℝ) (p + t) <
        ((lL1 J + lL2 J : ℕ) : ℝ) := by
    intro d hd hpd
    rw [hpd, off_key hg (by omega) ht0 ht1, hrl]
    have hd' : (d : ℝ) + 1 ≤ ((2 * J.m₁ : ℕ) : ℝ) := by exact_mod_cast hd
    refine ⟨?_, by linarith⟩
    rcases Nat.eq_zero_or_pos d with rfl | hdp
    · rcases ht0.lt_or_eq with htp | htp
      · push_cast; linarith
      · exfalso; apply hxv
        rw [hpd, ← htp, Chazelle.Chain.sidePt_zero, add_zero, Nat.mod_eq_of_lt hg]
        exact hv0
    · have : (1 : ℝ) ≤ d := by exact_mod_cast hdp
      linarith
  have hp6 : 6 ≤ p := by omega
  rcases (show tpos J.whole (J.m₁ + 2 * J.m₂) = 0 ∨ tpos J.whole (J.m₁ + 2 * J.m₂) + 2 * J.m₁ = 2 * J.whole.m by omega)
    with hA | hB
  · -- the right stretch starts at the walk vertex `6`, the box block follows the left stretch
    have hL : tpos J.whole J.m₁ = 2 * J.m₁ := by
      rw [tpos_secondL J, hA, zero_add, Nat.mod_eq_of_lt (by omega)]
    rcases (show p = 2 * J.whole.m + 6 ∨ p < 2 * J.whole.m + 6 by omega) with hpe | hpe
    · exfalso
      have ht : t = 0 := by
        rcases ht0.lt_or_eq with h | h
        · exact absurd (Or.inr ⟨hpe, h⟩) hbox
        · exact h.symm
      apply hxv
      rw [hpe, ht, Chazelle.Chain.sidePt_zero, ← htop6, ← hv0, hA]
    · by_cases hi : p - 6 < 2 * J.m₁
      · exact hright (p - 6) hi (by rw [hA, Nat.mod_eq_of_lt (by omega)]; omega)
      · exact (hleft (p - 6 - 2 * J.m₁) (by omega)
          (by rw [hL, Nat.mod_eq_of_lt (by omega)]; omega)).elim
  · -- the left stretch starts at the walk vertex `6`, the box block follows the right stretch
    have hL : tpos J.whole J.m₁ = 0 := by
      rw [tpos_secondL J, hB, Nat.mod_self]
    rcases (show p = 2 * J.whole.m + 6 ∨ p < 2 * J.whole.m + 6 by omega) with hpe | hpe
    · exfalso
      have ht : t = 0 := by
        rcases ht0.lt_or_eq with h | h
        · exact absurd (Or.inr ⟨hpe, h⟩) hbox
        · exact h.symm
      apply hxv
      have := walk_tour J.whole (J.m₁ + 2 * J.m₂) (2 * J.m₁) (by omega)
      rw [tourV_left J le_rfl, tourV_left_end,
        Nat.mod_eq_of_lt (show 6 + tpos J.whole (J.m₁ + 2 * J.m₂) + 2 * J.m₁ < (chainModel J.whole).W.n by
          omega)] at this
      rw [hpe, ht, Chazelle.Chain.sidePt_zero, ← this]
      congr 1; omega
    · by_cases hi : tpos J.whole (J.m₁ + 2 * J.m₂) ≤ p - 6
      · exact hright (p - 6 - tpos J.whole (J.m₁ + 2 * J.m₂)) (by omega)
          (by rw [Nat.mod_eq_of_lt (by omega)]; omega)
      · exact (hleft (p - 6) (by omega) (by rw [hL, Nat.mod_eq_of_lt (by omega)]; omega)).elim

end Machine

end Sweep

end

end Chazelle.Core
