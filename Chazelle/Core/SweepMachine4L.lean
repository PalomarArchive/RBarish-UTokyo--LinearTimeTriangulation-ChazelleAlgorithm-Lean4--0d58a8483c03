module

public import Chazelle.Core.SweepMachine3L

/-!
# The sweep (WP-D), mirror of `SweepMachine4`

Mirror (sweep with `i = 1`, generated from `SweepMachine4.lean` by exchanging the roles of `C₁` and
`C₂`).
-/

namespace Chazelle.Core

@[expose] public section

open Set Filter Topology Metric
open Chazelle.Chain (SideAttach sideInArc sidePt sideLeft freeIn regionsIn)
open Chazelle.Visibility (rayPt rayPt_fst rayPt_snd hseg)
open Chazelle.Geometry (lerp point_ext)
open Chazelle.Merge (FreeAt)
open WalkEmbed

namespace Sweep

section Machine

variable (J : Merge.Junction)

/-- The two stretches fill the walk of `C` (the shared vertex is not the top of `C`). -/
theorem rlen_add_llenL (hv : VNotTopM J) : llen J + rlen J = (chainModel J.whole).W.n := by
  have hn : (chainModel J.whole).W.n = 2 * J.whole.m + 7 := J.whole.sideWalk_n J.whole.sideBeta
  have h1 := tpos_lt J.whole (J.m₁ + 2 * J.m₂)
  have hm : J.whole.m = J.m₁ + J.m₂ := rfl
  obtain ⟨hv1, hv2⟩ := hv
  rw [hn]
  unfold llen rlen
  rw [tpos_secondL J]
  rw [hm] at h1 hv2 ⊢
  by_cases hc : tpos J.whole (J.m₁ + 2 * J.m₂) + 2 * J.m₁ < 2 * (J.m₁ + J.m₂)
  · rw [Nat.mod_eq_of_lt hc]
    split_ifs <;> omega
  · rw [show tpos J.whole (J.m₁ + 2 * J.m₂) + 2 * J.m₁ = (tpos J.whole (J.m₁ + 2 * J.m₂) + 2 * J.m₁ - 2 * (J.m₁ + J.m₂)) +
      2 * (J.m₁ + J.m₂) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    split_ifs <;> omega

/-- The left stretch starts where the right stretch ends (the shared vertex is not the top of
`C`). -/
theorem base_leftL (hv : VNotTopM J) :
    (6 + tpos J.whole (J.m₁ + 2 * J.m₂) + llen J) % (chainModel J.whole).W.n =
      6 + tpos J.whole J.m₁ := by
  have hn : (chainModel J.whole).W.n = 2 * J.whole.m + 7 := J.whole.sideWalk_n J.whole.sideBeta
  have h1 := tpos_lt J.whole (J.m₁ + 2 * J.m₂)
  have hm : J.whole.m = J.m₁ + J.m₂ := rfl
  obtain ⟨hv1, hv2⟩ := hv
  rw [hn, tpos_secondL J]
  unfold llen
  rw [hm] at h1 hv2 ⊢
  by_cases hc : tpos J.whole (J.m₁ + 2 * J.m₂) + 2 * J.m₁ < 2 * (J.m₁ + J.m₂)
  · rw [Nat.mod_eq_of_lt hc, ite_eq_right (by omega), Nat.mod_eq_of_lt (by omega)]; ring
  · have hc' : 2 * (J.m₁ + J.m₂) < tpos J.whole (J.m₁ + 2 * J.m₂) + 2 * J.m₁ := by omega
    rw [ite_eq_left (by omega)]
    rw [show tpos J.whole (J.m₁ + 2 * J.m₂) + 2 * J.m₁ = (tpos J.whole (J.m₁ + 2 * J.m₂) + 2 * J.m₁ -
      2 * (J.m₁ + J.m₂)) + 2 * (J.m₁ + J.m₂) by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (show tpos J.whole (J.m₁ + 2 * J.m₂) + 2 * J.m₁ - 2 * (J.m₁ + J.m₂) < 2 * (J.m₁ + J.m₂)
        by omega)]
    rw [show 6 + tpos J.whole (J.m₁ + 2 * J.m₂) + (2 * J.m₁ + 7) = (6 + (tpos J.whole (J.m₁ + 2 * J.m₂) + 2 * J.m₁ -
        2 * (J.m₁ + J.m₂))) + (2 * (J.m₁ + J.m₂) + 7) by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]

/-- **Offsets of the left stretch** (from the base `g` of the right stretch): the position `d` of
the left stretch has offset `L + d`. -/
theorem off_leftL (hv : VNotTopM J) {d : ℕ} (hd : d < rlen J) {t : ℝ} (ht : 0 ≤ t) (ht1 : t < 1) :
    off (chainModel J.whole).W.n ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) : ℕ) : ℝ)
      ((((6 + tpos J.whole J.m₁ + d) % (chainModel J.whole).W.n : ℕ) : ℝ) + t) =
      (llen J : ℝ) + d + t := by
  have hsum := rlen_add_llenL J hv
  have hg : 6 + tpos J.whole (J.m₁ + 2 * J.m₂) < (chainModel J.whole).W.n := by
    have := tpos_lt J.whole (J.m₁ + 2 * J.m₂)
    have hn : (chainModel J.whole).W.n = 2 * J.whole.m + 7 := J.whole.sideWalk_n J.whole.sideBeta
    omega
  have e : (6 + tpos J.whole J.m₁ + d) % (chainModel J.whole).W.n =
      (6 + tpos J.whole (J.m₁ + 2 * J.m₂) + (llen J + d)) % (chainModel J.whole).W.n := by
    rw [← base_leftL J hv, Nat.mod_add_mod, add_assoc]
  rw [e, off_key hg (by omega) ht ht1]
  push_cast; ring

/-! ## Soundness: a genuine hit is a fused chord -/

/-- **A genuine detection hit is the fused chord from the endpoint**: let `a` be an endpoint of a
chord `c ∈ S₁` (not the shared vertex), not above the top of `C₂`, and let the shot from `a` along
`c` (direction `σ`) be genuine in the model of `C₂` at the parameter `τ`, before the far end of
`c` (at the parameter `τc`).  Then the direction is free for `C`, its first hit is at `τ`, and the
piece `shoot J.whole a σ` is in `F₂⁺` and inside `c`. -/
theorem fused_of_genuineL {S₁ : Set (Set Point)} (hS₁ : S₁ ⊆ Merge.augChords J.left)
    {c : Set Point} (hc : c ∈ S₁) {a : Point} {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (ha : (σ = 1 ∧ a = Merge.lend c) ∨ (σ = -1 ∧ a = Merge.rend c)) (hav : a ≠ J.shared)
    (ha₁ : a.2 ≤ J.right.top.2) {τ τc : ℝ} (hg : Genuine J.right a σ τ)
    (hc' : rayPt a σ τc ∈ c) (hcD : rayPt a σ τc ∉ J.left.dom) (hτ : τ < τc) :
    FreeAt J.whole a σ ∧ J.whole.hitParam a σ = τ ∧ Merge.shoot J.whole a σ ∈ F₁plus J S₁ ∧
      Merge.shoot J.whole a σ ⊆ c := by
  obtain ⟨y, l, r, hH, hy, hceq, hl, hr⟩ := Merge.augChords_spec (hS₁ hc)
  have hac : a ∈ c := by
    rcases ha with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · rw [hl, hceq]; exact ⟨rfl, le_rfl, hH.lt.le⟩
    · rw [hr, hceq]; exact ⟨rfl, hH.lt.le, le_rfl⟩
  have haD : a ∉ J.left.dom := by
    rcases ha with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · rw [hl]; exact hH.left_not
    · rw [hr]; exact hH.right_not
  have ha₂ : a.2 ≤ J.left.top.2 := by
    have : a.2 = y := by rw [hceq] at hac; exact hac.1
    rw [this]; exact hy
  have hτ0 := hg.1
  have hg₂ : Genuine J.left a σ τc :=
    genuine_along_chord J.left (hS₁ hc) hac haD hσ (by linarith) hc' hcD
  obtain ⟨hfree, hhit⟩ := whole_of_genuineL J ha₁ ha₂ hσ hg hg₂
  rw [min_eq_left hτ.le] at hhit
  refine ⟨hfree, hhit, ?_, ?_⟩
  · left; left
    rcases ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · left; exact ⟨c, Or.inl hc, hfree, rfl⟩
    · right; exact ⟨c, Or.inl hc, hfree, rfl⟩
  · unfold Merge.shoot
    rw [hhit]
    have hsub : ∀ p q : Point, p ∈ c → q ∈ c → Chazelle.segment p q ⊆ c := by
      intro p q hp hq x hx
      rw [hceq] at hp hq ⊢
      obtain ⟨u, hu0, hu1, rfl⟩ := Geometry.mem_segment_iff_lerp.1 hx
      obtain ⟨hp1, hp2, hp3⟩ := hp
      obtain ⟨hq1, hq2, hq3⟩ := hq
      refine ⟨?_, ?_, ?_⟩ <;> simp only [Geometry.lerp_fst, Geometry.lerp_snd]
      · rw [hp1, hq1]; ring
      · nlinarith
      · nlinarith
    have hwc : rayPt a σ τ ∈ c := by
      have hτc : 0 < τc := by linarith
      have hτc' : τc ≠ 0 := hτc.ne'
      have : rayPt a σ τ = lerp a (rayPt a σ τc) (τ / τc) := by
        apply point_ext <;> simp [rayPt, lerp]; field_simp
      rw [this]
      exact hsub _ _ hac hc' (Geometry.lerp_mem_segment _ _ (div_nonneg hτ0.le hτc.le)
        (by rw [div_le_one hτc]; exact hτ.le))
    exact hsub _ _ hac hwc

/-- **The piece is attached at the corresponding position of `C`** (left correspondence, away from
its base and its split vertex). -/
theorem attach_whole_of_arrivalL (hP : J.P.Simple) {a : Point} {σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) {τ : ℝ} (hτ : 0 < τ) {d : ℕ} (hd : d < rL1 J + rL2 J) {t : ℝ}
    (hsec : t = 0 → d ≠ 0 ∧ d ≠ rL1 J)
    (hA : Arrival (chainModel J.right).W (rayPt a σ τ) σ
      ((6 + tpos J.right 0 + dq (rL1 J) (rδ J) d) % (chainModel J.right).W.n) t) :
    SideAttach (chainModel J.whole).W (Chazelle.segment a (rayPt a σ τ))
      ((6 + tpos J.whole J.m₁ + d) % (chainModel J.whole).W.n) t := by
  have hC := corr_right0 J hP (S₂ := ∅) (empty_subset _) finite_empty
  exact (hC.attach_iff hd hsec _).2 (attach_left_of_arrival hσ hτ hA)

/-! ## Completeness: a fused chord is a genuine hit -/

/-- **A fused chord attached on the left stretch is a genuine detection hit**: if the direction
`σ` is free for `C` at `a` (not above the top of `C₂`) and the chord `shoot J.whole a σ` is attached
at a position of the left stretch of `C` (away from its base and split vertex), then the shot from
`a` in the model of `C₂` is genuine at the first hit of `C`, and arrives at the corresponding
position. -/
theorem genuine_of_attachL (hP : J.P.Simple) {a : Point}
    (ha₁ : a.2 ≤ J.right.top.2) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (hfree : FreeAt J.whole a σ)
    {d : ℕ} (hd : d < rL1 J + rL2 J) {t : ℝ} (hsec : t = 0 → d ≠ 0 ∧ d ≠ rL1 J)
    (hA : SideAttach (chainModel J.whole).W (Merge.shoot J.whole a σ)
      ((6 + tpos J.whole J.m₁ + d) % (chainModel J.whole).W.n) t)
    (hend : sidePt (chainModel J.whole).W
      ((6 + tpos J.whole J.m₁ + d) % (chainModel J.whole).W.n) t =
        rayPt a σ (J.whole.hitParam a σ)) :
    Genuine J.right a σ (J.whole.hitParam a σ) ∧
      Arrival (chainModel J.right).W (rayPt a σ (J.whole.hitParam a σ)) σ
        ((6 + tpos J.right 0 + dq (rL1 J) (rδ J) d) % (chainModel J.right).W.n) t := by
  have hC := corr_right0 J hP (S₂ := ∅) (empty_subset _) finite_empty
  have hM₁ : WalkAx (chainModel J.right) := hC.hM₂
  set T := J.whole.hitParam a σ with hT
  have hz' : a.2 ≤ J.whole.top.2 := ha₁.trans J.right_top_le
  obtain ⟨hT0, hwD, hdom⟩ := Merge.hit_of_freeAt J.whole hz' hσ hfree
  have hA₁ := (hC.attach_iff hd hsec _).1 hA
  have hpt : sidePt (chainModel J.right).W
      ((6 + tpos J.right 0 + dq (rL1 J) (rδ J) d) % (chainModel J.right).W.n) t =
        rayPt a σ T := by
    rw [← hC.sidePt_eq hd t]; exact hend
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
        apply point_ext <;> simp [rayPt, lerp]; field_simp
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
    have h1 : sideLeft (chainModel J.right).W
        ((6 + tpos J.right 0 + dq (rL1 J) (rδ J) d) % (chainModel J.right).W.n) t
        (rayPt (sidePt (chainModel J.right).W
          ((6 + tpos J.right 0 + dq (rL1 J) (rδ J) d) % (chainModel J.right).W.n) t) (-σ) s) := by
      rw [hpt]; exact hl
    have := (sideLeft_rayPt_iff _ _ t (-σ) hs0 one_pos).1 h1
    rwa [hpt] at this

end Machine

end Sweep

end

end Chazelle.Core
