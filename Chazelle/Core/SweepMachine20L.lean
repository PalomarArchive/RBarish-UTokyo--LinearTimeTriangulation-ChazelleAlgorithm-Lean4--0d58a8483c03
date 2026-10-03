module

public import Chazelle.Core.SweepMachine19L

/-!
# The sweep (WP-D), mirror of `SweepMachine20`

Mirror (sweep with `i = 1`, generated from `SweepMachine20.lean` by exchanging the roles of `C₁` and
`C₂`).
-/

namespace Chazelle.Core

@[expose] public section

open Set Filter Topology Metric
open Chazelle.Chain (SideAttach sidePt sideLeft)
open Chazelle.Visibility (rayPt rayPt_fst rayPt_snd)
open Chazelle.Geometry (lerp point_ext)
open Chazelle.Merge (FreeAt)
open WalkEmbed

namespace Sweep

section Machine

variable (J : Merge.Junction)

/-- The two cases of `¬ VNotTopM`. -/
theorem vtop_casesL (hv : ¬ VNotTopM J) :
    tpos J.whole (J.m₁ + 2 * J.m₂) = 0 ∨ tpos J.whole (J.m₁ + 2 * J.m₂) + 2 * J.m₁ = 2 * J.whole.m := by
  unfold VNotTopM at hv; omega

/-- **The shared vertex is the top of `C`** (`¬ VNotTopM`). -/
theorem shared_eq_topL (hv : ¬ VNotTopM J) : J.shared = J.whole.top := by
  have hn : (chainModel J.whole).W.n = 2 * J.whole.m + 7 := cm_n J.whole
  have hτ := tpos_lt J.whole (J.m₁ + 2 * J.m₂)
  have hm : J.whole.m = J.m₁ + J.m₂ := rfl
  have h1 := J.one_le_m₂
  rcases vtop_casesL J hv with hA | hB
  · have := walk_tour J.whole (J.m₁ + 2 * J.m₂) 0 (by omega)
    rw [add_zero, hA, add_zero, Nat.mod_eq_of_lt (by omega), tourV_left J (Nat.zero_le _),
      tourV_left_zero, cm_W, J.whole.sideWalk_vtx_six] at this
    exact this.symm
  · have := walk_tour J.whole (J.m₁ + 2 * J.m₂) (2 * J.m₁) (by omega)
    rw [tourV_left J le_rfl, tourV_left_end,
      show 6 + tpos J.whole (J.m₁ + 2 * J.m₂) + 2 * J.m₁ = 2 * J.whole.m + 6 by omega,
      Nat.mod_eq_of_lt (by omega), cm_W, J.whole.sideWalk_vtx_tour _ le_rfl,
      J.whole.sideTour_two_m] at this
    exact this.symm

/-- The top of `C₂` is the shared vertex (`¬ VNotTopM`). -/
theorem left_top_eqL (hT2 : TopStrict J.right) (hv : ¬ VNotTopM J) : J.right.top = J.shared := by
  have h := shared_eq_topL J hv
  have h1 : J.shared.2 ≤ J.right.top.2 := by
    rw [← Merge.Junction.right_vertex_zero]; exact J.right.vertex_snd_le_top (Nat.zero_le _)
  have h2 := J.right_top_le
  rw [← h] at h2
  exact (hT2 _ J.shared_mem_right (le_antisymm h1 h2)).symm

/-- The top of `C₁` is the shared vertex (`¬ VNotTopM`). -/
theorem right_top_eqL (hT1 : TopStrict J.left) (hv : ¬ VNotTopM J) : J.left.top = J.shared := by
  have h := shared_eq_topL J hv
  have h1 : J.shared.2 ≤ J.left.top.2 := J.left.vertex_snd_le_top le_rfl
  have h2 := J.left_top_le
  rw [← h] at h2
  exact (hT1 _ J.shared_mem_left (le_antisymm h1 h2)).symm

/-- **The box blocks of `C` and `C₂` agree** (`¬ VNotTopM`): from the end of the tour of `C` and
of `C₂` (walk vertices `2m + 6` and `2m₁ + 6`), seven edges. -/
theorem box_agreeL (hT2 : TopStrict J.right) (hv : ¬ VNotTopM J) :
    Agree (chainModel J.whole).W (chainModel J.right).W (2 * J.whole.m + 6) (2 * J.right.m + 6) 7 := by
  intro e he
  have h1 := walk_box J.whole 0 e he
  have h2 := walk_box J.right 0 e he
  have hτ := tpos_lt J.whole 0
  have hτ₁ := tpos_lt J.right 0
  rw [show 6 + tpos J.whole 0 + (2 * J.whole.m - tpos J.whole 0) + e = 2 * J.whole.m + 6 + e by
    omega] at h1
  rw [show 6 + tpos J.right 0 + (2 * J.right.m - tpos J.right 0) + e = 2 * J.right.m + 6 + e by
    omega] at h2
  rw [h1, h2]
  refine boxPt_congr ?_ ?_ e
  · rw [← shared_eq_topL J hv, left_top_eqL J hT2 hv]
  · exact (FuseMath.radius_of_P J (C' := J.right) rfl).symm

/-! ## Offsets of the left stretch in all cases -/

/-- The offset of the base of the left stretch. -/
noncomputable def lOffL : ℕ :=
  dOf (chainModel J.whole).W.n (6 + tpos J.whole (J.m₁ + 2 * J.m₂)) (6 + tpos J.whole J.m₁)

/-- **The offset of the left base**: `2 m₂` when the second copy of `v` comes before the end of
the tour of `C`, else `2 m₂ + 7` (the box block of `C` is passed in between). -/
theorem lOff_eqL : lOffL J = if tpos J.whole (J.m₁ + 2 * J.m₂) + 2 * J.m₁ < 2 * J.whole.m then 2 * J.m₁
    else 2 * J.m₁ + 7 := by
  have hn : (chainModel J.whole).W.n = 2 * J.whole.m + 7 := cm_n J.whole
  have hτ := tpos_lt J.whole (J.m₁ + 2 * J.m₂)
  have hm : J.whole.m = J.m₁ + J.m₂ := rfl
  have h1 := J.one_le_m₂
  unfold lOffL dOf
  rw [tpos_secondL J, hn]
  split_ifs with h
  · rw [Nat.mod_eq_of_lt h, show 6 + (tpos J.whole (J.m₁ + 2 * J.m₂) + 2 * J.m₁) + (2 * J.whole.m + 7) -
      (6 + tpos J.whole (J.m₁ + 2 * J.m₂)) = 2 * J.m₁ + (2 * J.whole.m + 7) by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
  · have e : (tpos J.whole (J.m₁ + 2 * J.m₂) + 2 * J.m₁) % (2 * J.whole.m) =
        tpos J.whole (J.m₁ + 2 * J.m₂) + 2 * J.m₁ - 2 * J.whole.m := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [e, show 6 + (tpos J.whole (J.m₁ + 2 * J.m₂) + 2 * J.m₁ - 2 * J.whole.m) + (2 * J.whole.m + 7) -
        (6 + tpos J.whole (J.m₁ + 2 * J.m₂)) = 2 * J.m₁ + 7 by omega, Nat.mod_eq_of_lt (by omega)]

/-- The left stretch fits after its base offset. -/
theorem lOff_add_llenL : lOffL J + rlen J ≤ (chainModel J.whole).W.n := by
  have hn : (chainModel J.whole).W.n = 2 * J.whole.m + 7 := cm_n J.whole
  have hτ := tpos_lt J.whole (J.m₁ + 2 * J.m₂)
  have hm : J.whole.m = J.m₁ + J.m₂ := rfl
  have h1 := J.one_le_m₂
  rw [lOff_eqL, hn]
  unfold rlen
  rw [tpos_secondL J]
  by_cases h : tpos J.whole (J.m₁ + 2 * J.m₂) + 2 * J.m₁ < 2 * J.whole.m
  · rw [Nat.mod_eq_of_lt h]; split_ifs <;> omega
  · have e : (tpos J.whole (J.m₁ + 2 * J.m₂) + 2 * J.m₁) % (2 * J.whole.m) =
        tpos J.whole (J.m₁ + 2 * J.m₂) + 2 * J.m₁ - 2 * J.whole.m := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [e]; split_ifs <;> omega

/-- The left stretch starts after the right stretch. -/
theorem rlen_le_lOffL : llen J ≤ lOffL J := by
  have hτ := tpos_lt J.whole (J.m₁ + 2 * J.m₂)
  have hm : J.whole.m = J.m₁ + J.m₂ := rfl
  rw [lOff_eqL]; unfold llen; split_ifs <;> omega

/-- `lOffL = L` when the shared vertex is not the top of `C`. -/
theorem lOff_of_vntL (hv : VNotTopM J) : lOffL J = llen J := by
  have hτ := tpos_lt J.whole (J.m₁ + 2 * J.m₂)
  have hm : J.whole.m = J.m₁ + J.m₂ := rfl
  obtain ⟨hv1, hv2⟩ := hv
  rw [lOff_eqL]; unfold llen; split_ifs <;> omega

/-- **Offsets of the left stretch** (all cases): the position `d` of the left stretch has offset
`lOffL + d`. -/
theorem off_left_genL {d : ℕ} (hd : d < rlen J) {t : ℝ} (ht : 0 ≤ t) (ht1 : t < 1) :
    off (chainModel J.whole).W.n ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) : ℕ) : ℝ)
      ((((6 + tpos J.whole J.m₁ + d) % (chainModel J.whole).W.n : ℕ) : ℝ) + t) =
      (lOffL J : ℝ) + d + t := by
  have hn : (chainModel J.whole).W.n = 2 * J.whole.m + 7 := cm_n J.whole
  have hτ := tpos_lt J.whole (J.m₁ + 2 * J.m₂)
  have hτ' := tpos_lt J.whole J.m₁
  have hg : 6 + tpos J.whole (J.m₁ + 2 * J.m₂) < (chainModel J.whole).W.n := by omega
  have hgL : 6 + tpos J.whole J.m₁ < (chainModel J.whole).W.n := by omega
  have hsum := lOff_add_llenL J
  have e : (6 + tpos J.whole J.m₁ + d) % (chainModel J.whole).W.n =
      (6 + tpos J.whole (J.m₁ + 2 * J.m₂) + (lOffL J + d)) % (chainModel J.whole).W.n := by
    have hb := add_dOf hg hgL
    unfold lOffL
    rw [← add_assoc]
    conv_rhs => rw [← Nat.mod_add_mod, hb]
  rw [e, off_key hg (by omega) ht ht1]
  push_cast; ring

/-- **A genuine hit on the left stretch is a cut at offset `lOffL + d + t`** (all cases; see
`cut_of_genuineL`). -/
theorem cut_of_genuine_genL (hP : J.P.Simple) {a : Point}
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {τ : ℝ} (hτ : 0 < τ) (hhit : J.whole.hitParam a σ = τ)
    {d : ℕ} (hd : d < rL1 J + rL2 J) {t : ℝ} (hsec : t = 0 → d ≠ 0 ∧ d ≠ rL1 J)
    (hA : Arrival (chainModel J.right).W (rayPt a σ τ) σ
      ((6 + tpos J.right 0 + dq (rL1 J) (rδ J) d) % (chainModel J.right).W.n) t) :
    SideAttach (chainModel J.whole).W (Merge.shoot J.whole a σ)
        ((6 + tpos J.whole J.m₁ + d) % (chainModel J.whole).W.n) t ∧
      off (chainModel J.whole).W.n ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) : ℕ) : ℝ)
        ((((6 + tpos J.whole J.m₁ + d) % (chainModel J.whole).W.n : ℕ) : ℝ) + t) =
        (lOffL J : ℝ) + d + t := by
  refine ⟨?_, ?_⟩
  · unfold Merge.shoot
    rw [hhit]
    exact attach_whole_of_arrivalL J hP hσ hτ hd hsec hA
  · exact off_left_genL J (by rw [← rL1_add_rL2 J]; exact hd) hA.2.1 hA.2.2.1

/-! ## Detection on the box block of `C` (`¬ VNotTopM`) -/

/-- **Offsets of the box block of `C`**: the position `(2m + 6 + d, t)` has offset
`2m - τ + d + t`. -/
theorem off_box_posL {d : ℕ} (hd : d < 7) {t : ℝ} (ht : 0 ≤ t) (ht1 : t < 1) :
    off (chainModel J.whole).W.n ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) : ℕ) : ℝ)
      ((((2 * J.whole.m + 6 + d) % (chainModel J.whole).W.n : ℕ) : ℝ) + t) =
      ((2 * J.whole.m - tpos J.whole (J.m₁ + 2 * J.m₂) : ℕ) : ℝ) + d + t := by
  have hn : (chainModel J.whole).W.n = 2 * J.whole.m + 7 := cm_n J.whole
  have hτ := tpos_lt J.whole (J.m₁ + 2 * J.m₂)
  have hg : 6 + tpos J.whole (J.m₁ + 2 * J.m₂) < (chainModel J.whole).W.n := by omega
  rw [show 2 * J.whole.m + 6 + d = 6 + tpos J.whole (J.m₁ + 2 * J.m₂) + (2 * J.whole.m - tpos J.whole (J.m₁ + 2 * J.m₂) + d)
    by omega, off_key hg (by omega) ht ht1]
  push_cast; ring

/-- **Soundness on the box block**: a detection hit arriving at a position of the box block of the
model of `C₂` (not its first vertex) gives the piece attached at the corresponding position of
the box block of `C`. -/
theorem attach_box_of_arrivalL (hT2 : TopStrict J.right) (hv : ¬ VNotTopM J) {a : Point} {σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) {τ : ℝ} (hτ : 0 < τ) {d : ℕ} (hd : d < 7) {t : ℝ}
    (hsec : t = 0 → 1 ≤ d)
    (hA : Arrival (chainModel J.right).W (rayPt a σ τ) σ
      ((2 * J.right.m + 6 + d) % (chainModel J.right).W.n) t) :
    SideAttach (chainModel J.whole).W (Chazelle.segment a (rayPt a σ τ))
      ((2 * J.whole.m + 6 + d) % (chainModel J.whole).W.n) t := by
  have hB := box_agreeL J hT2 hv
  have hn : 0 < (chainModel J.whole).W.n := by rw [cm_n]; omega
  have hn₁ : 0 < (chainModel J.right).W.n := by rw [cm_n]; omega
  exact (hB.sideAttach_iff hn hn₁ hd hsec _).2 (attach_left_of_arrival hσ hτ hA)

/-- **Completeness on the box block**: a shot of `C` (free, from a point not above the top of
`C₂`) whose chord is attached at a position of the box block of `C` (not its first vertex) at its
first hit is genuine in the model of `C₂`, arriving at the corresponding position of its box
block. -/
theorem genuine_of_attach_boxL (hP : J.P.Simple) (hT2 : TopStrict J.right) (hv : ¬ VNotTopM J)
    {a : Point} (ha₁ : a.2 ≤ J.right.top.2) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hfree : FreeAt J.whole a σ) {d : ℕ} (hd : d < 7) {t : ℝ} (hsec : t = 0 → 1 ≤ d)
    (hA : SideAttach (chainModel J.whole).W (Merge.shoot J.whole a σ)
      ((2 * J.whole.m + 6 + d) % (chainModel J.whole).W.n) t)
    (hend : sidePt (chainModel J.whole).W
      ((2 * J.whole.m + 6 + d) % (chainModel J.whole).W.n) t =
        rayPt a σ (J.whole.hitParam a σ)) :
    Genuine J.right a σ (J.whole.hitParam a σ) ∧
      Arrival (chainModel J.right).W (rayPt a σ (J.whole.hitParam a σ)) σ
        ((2 * J.right.m + 6 + d) % (chainModel J.right).W.n) t := by
  have hB := box_agreeL J hT2 hv
  have hn : 0 < (chainModel J.whole).W.n := by rw [cm_n]; omega
  have hn₁ : 0 < (chainModel J.right).W.n := by rw [cm_n]; omega
  have hC := corr_right0 J hP (S₂ := ∅) (empty_subset _) finite_empty
  have hM₁ : WalkAx (chainModel J.right) := hC.hM₂
  set T := J.whole.hitParam a σ with hT
  have hz' : a.2 ≤ J.whole.top.2 := ha₁.trans J.right_top_le
  obtain ⟨hT0, -, hdom⟩ := Merge.hit_of_freeAt J.whole hz' hσ hfree
  have hA₁ := (hB.sideAttach_iff hn hn₁ hd hsec _).1 hA
  have hpt : sidePt (chainModel J.right).W
      ((2 * J.right.m + 6 + d) % (chainModel J.right).W.n) t = rayPt a σ T := by
    rw [← hB.sidePt_eq hd t]; exact hend
  refine ⟨⟨hT0, fun s h0 h1 => dom_right J (hdom s h0 h1) (by simpa [rayPt] using ha₁), ?_⟩, ?_⟩
  · rw [← hpt]
    exact hM₁.trace _ hA₁.1 t hA₁.2.1 hA₁.2.2.1.le
  · refine ⟨hA₁.1, hA₁.2.1, hA₁.2.2.1, hpt, ?_⟩
    obtain ⟨r, hr, hnear⟩ := hA₁.2.2.2.2
    set s := min (T / 2) (r / 2) with hs
    have hs0 : 0 < s := lt_min (by linarith) (by linarith)
    have hsT : s < T := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hsr : s < r := lt_of_le_of_lt (min_le_right _ _) (by linarith)
    have hmem : rayPt (rayPt a σ T) (-σ) s ∈ Merge.shoot J.whole a σ := by
      unfold Merge.shoot
      rw [← hT, rayPt_back]
      have hT' : T ≠ 0 := hT0.ne'
      have e : rayPt a σ (T - s) = lerp a (rayPt a σ T) ((T - s) / T) := by
        apply point_ext <;> simp [rayPt, lerp] <;> field_simp
      rw [e]
      exact Geometry.lerp_mem_segment _ _ (by apply div_nonneg <;> linarith)
        (by rw [div_le_one hT0]; linarith)
    have hne : rayPt (rayPt a σ T) (-σ) s ≠ rayPt a σ T := by
      intro h
      have := congrArg Prod.fst h
      simp only [rayPt_fst] at this
      rcases hσ with rfl | rfl <;> linarith
    have hnσ : -σ = 1 ∨ -σ = -1 := by rcases hσ with rfl | rfl <;> norm_num
    have hdist : dist (rayPt (rayPt a σ T) (-σ) s) (rayPt a σ T) < r := by
      rw [dist_rayPt _ hnσ hs0.le]; exact hsr
    have hl := hnear _ hmem (by rw [hpt]; exact hne) (by rw [hpt]; exact hdist)
    have h1 : sideLeft (chainModel J.right).W ((2 * J.right.m + 6 + d) % (chainModel J.right).W.n) t
        (rayPt (sidePt (chainModel J.right).W
          ((2 * J.right.m + 6 + d) % (chainModel J.right).W.n) t) (-σ) s) := by
      rw [hpt]; exact hl
    have := (sideLeft_rayPt_iff _ _ t (-σ) hs0 one_pos).1 h1
    rwa [hpt] at this

/-- **A genuine hit on the box block is a cut** of `F` at the corresponding position of the box
block of `C`, at the offset `2m - τ + d + t`. -/
theorem cut_of_genuine_boxL (hT2 : TopStrict J.right) (hv : ¬ VNotTopM J) {a : Point}
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {τ : ℝ} (hτ : 0 < τ) (hhit : J.whole.hitParam a σ = τ)
    {d : ℕ} (hd : d < 7) {t : ℝ} (hsec : t = 0 → 1 ≤ d)
    (hA : Arrival (chainModel J.right).W (rayPt a σ τ) σ
      ((2 * J.right.m + 6 + d) % (chainModel J.right).W.n) t) :
    SideAttach (chainModel J.whole).W (Merge.shoot J.whole a σ)
        ((2 * J.whole.m + 6 + d) % (chainModel J.whole).W.n) t ∧
      off (chainModel J.whole).W.n ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) : ℕ) : ℝ)
        ((((2 * J.whole.m + 6 + d) % (chainModel J.whole).W.n : ℕ) : ℝ) + t) =
        ((2 * J.whole.m - tpos J.whole (J.m₁ + 2 * J.m₂) : ℕ) : ℝ) + d + t := by
  refine ⟨?_, off_box_posL J hd hA.2.1 hA.2.2.1⟩
  unfold Merge.shoot
  rw [hhit]
  exact attach_box_of_arrivalL J hT2 hv hσ hτ hd hsec hA

end Machine

end Sweep

end

end Chazelle.Core
