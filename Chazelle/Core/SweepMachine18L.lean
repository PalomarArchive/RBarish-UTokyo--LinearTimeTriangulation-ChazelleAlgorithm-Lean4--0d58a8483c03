module

public import Chazelle.Core.SweepMachine17L

/-!
# The sweep (WP-D), mirror of `SweepMachine18`

Mirror (sweep with `i = 1`, generated from `SweepMachine18.lean` by exchanging the roles of `C₁` and
`C₂`).
-/

namespace Chazelle.Core

@[expose] public section

open Set Filter Topology Metric
open Chazelle.Chain (SideAttach sidePt sideLeft sideLeftOf sideCcw sideCross sideDot)
open Chazelle.Visibility (rayPt rayPt_fst rayPt_snd)
open Chazelle.Merge (FreeAt)
open WalkEmbed

namespace Sweep

section Machine

variable (J : Merge.Junction)

/-- Case G of the left correspondence (a nonempty second piece). -/
theorem left_caseGL (hlt : rL1 J < rL1 J + rL2 J) :
    rL1 J = 2 * J.right.m - tpos J.right 0 ∧ rδ J = 7 ∧ 0 < tpos J.right 0 ∧
      tpos J.right 0 < 2 * J.right.m := by
  have := tpos_lt J.right 0
  have hm1 : J.right.m = J.m₂ := rfl
  unfold rL1 rL2 rδ at *
  split_ifs at hlt ⊢ <;> omega

/-- **The left sector at the split vertex** is the corner `tour(2m₁-1) → top₁ → tour(1)` of `C₂`. -/
theorem sideLeft_splitL (hP : J.P.Simple) (hlt : rL1 J < rL1 J + rL2 J)
    (x : Point) :
    sideLeft (chainModel J.whole).W
        ((6 + tpos J.whole J.m₁ + rL1 J) % (chainModel J.whole).W.n) 0 x ↔
      sideLeftOf (J.right.sideTour J.right.sideBeta (2 * J.right.m - 1)) J.right.top
        (J.right.sideTour J.right.sideBeta 1) x := by
  have hC := corr_right0 J hP (S₂ := ∅) (empty_subset _) finite_empty
  obtain ⟨hL1, hδ, hτ0, hτ⟩ := left_caseGL J hlt
  have hm := J.right.two_m_pos
  have hn₁ : (chainModel J.right).W.n = 2 * J.right.m + 7 := cm_n J.right
  have hm1 : J.right.m = J.m₂ := rfl
  rw [Chazelle.Chain.sideLeft_zero, mod_pred_mod hC.n_pos _ (d := rL1 J) (by omega),
    mod_succ_mod]
  have hprev := hC.A1 (rL1 J - 1) (by omega)
  have hcur := hC.A1 (rL1 J) le_rfl
  have hnext : (chainModel J.whole).W.vtx
      ((6 + tpos J.whole J.m₁ + (rL1 J + 1)) % (chainModel J.whole).W.n) =
      (chainModel J.right).W.vtx ((6 + tpos J.right 0 + rL1 J + rδ J + 1) %
        (chainModel J.right).W.n) := by
    have := hC.A2 1 (by omega)
    rwa [Nat.add_assoc (6 + tpos J.whole J.m₁) (rL1 J) 1] at this
  rw [hprev, hcur, hnext]
  have e1 : (6 + tpos J.right 0 + (rL1 J - 1)) % (chainModel J.right).W.n =
      (2 * J.right.m - 1) + 6 := by
    rw [hn₁, Nat.mod_eq_of_lt (by omega)]; omega
  have e2 : (6 + tpos J.right 0 + rL1 J) % (chainModel J.right).W.n = 2 * J.right.m + 6 := by
    rw [hn₁, Nat.mod_eq_of_lt (by omega)]; omega
  have e3 : (6 + tpos J.right 0 + rL1 J + rδ J + 1) % (chainModel J.right).W.n = 1 + 6 := by
    rw [hn₁, show 6 + tpos J.right 0 + rL1 J + rδ J + 1 = (1 + 6) + (2 * J.right.m + 7) by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  rw [e1, e2, e3, cm_W, J.right.sideWalk_vtx_tour _ (show 2 * J.right.m - 1 ≤ 2 * J.right.m by omega),
    J.right.sideWalk_vtx_tour _ (le_refl (2 * J.right.m)), J.right.sideTour_two_m,
    J.right.sideWalk_vtx_tour _ (show 1 ≤ 2 * J.right.m by omega)]

/-- **An attachment at either copy of the top of `C₂` gives an attachment at the split vertex.** -/
theorem attach_split_of_leftL (hP : J.P.Simple)
    (hlt : rL1 J < rL1 J + rL2 J) {c : Set Point} {k : ℕ} (hk : k = 6 ∨ k = 2 * J.right.m + 6)
    (hA : SideAttach (chainModel J.right).W c k 0) :
    SideAttach (chainModel J.whole).W c
      ((6 + tpos J.whole J.m₁ + rL1 J) % (chainModel J.whole).W.n) 0 := by
  have hC := corr_right0 J hP (S₂ := ∅) (empty_subset _) finite_empty
  have hsplit := sidePt_split J hP (S₂ := ∅) (empty_subset _) finite_empty hlt
  obtain ⟨h6, h2m⟩ := sidePt_top_copies J.right
  refine attach_of_sector hA (Nat.mod_lt _ hC.n_pos) ?_ fun x hx => ?_
  · rw [hsplit]; rcases hk with rfl | rfl
    · exact h6.symm
    · exact h2m.symm
  · rw [sideLeft_splitL J hP hlt]
    rcases hk with rfl | rfl
    · exact (top_corner_sub J.right (show J.right.P.Simple from hP) x).1
        ((sideLeft_top_first J.right x).1 hx)
    · exact (top_corner_sub J.right (show J.right.P.Simple from hP) x).2
        ((sideLeft_top_last J.right x).1 hx)

/-- **Soundness at the split vertex**: a detection hit arriving at a copy of the top of `C₂` gives
the piece attached at the split vertex of `C`. -/
theorem attach_split_of_arrivalL (hP : J.P.Simple)
    (hlt : rL1 J < rL1 J + rL2 J) {a : Point} {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {τ : ℝ} (hτ : 0 < τ)
    {k : ℕ} (hk : k = 6 ∨ k = 2 * J.right.m + 6)
    (hA : Arrival (chainModel J.right).W (rayPt a σ τ) σ k 0) :
    SideAttach (chainModel J.whole).W (Chazelle.segment a (rayPt a σ τ))
      ((6 + tpos J.whole J.m₁ + rL1 J) % (chainModel J.whole).W.n) 0 :=
  attach_split_of_leftL J hP hlt hk (attach_left_of_arrival hσ hτ hA)

/-- **Completeness at the split vertex**: a shot of `C` (free, from a point not above the top of
`C₂`) whose first hit is the top of `C₂` is genuine in the model of `C₂`, arriving at the copy
`2m₁+6` of the top when shot to the east and at the copy `6` when shot to the west. -/
theorem genuine_of_splitL (hP : J.P.Simple) (hT2 : TopStrict J.right) {a : Point}
    (ha₁ : a.2 ≤ J.right.top.2) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (hfree : FreeAt J.whole a σ)
    (hend : rayPt a σ (J.whole.hitParam a σ) = J.right.top) :
    Genuine J.right a σ (J.whole.hitParam a σ) ∧
      (σ = 1 → Arrival (chainModel J.right).W (rayPt a σ (J.whole.hitParam a σ)) σ
        (2 * J.right.m + 6) 0) ∧
      (σ = -1 → Arrival (chainModel J.right).W (rayPt a σ (J.whole.hitParam a σ)) σ 6 0) := by
  have hC := corr_right0 J hP (S₂ := ∅) (empty_subset _) finite_empty
  have hM₁ : WalkAx (chainModel J.right) := hC.hM₂
  have hPl : J.right.P.Simple := hP
  set T := J.whole.hitParam a σ with hT
  have hz' : a.2 ≤ J.whole.top.2 := ha₁.trans J.right_top_le
  obtain ⟨hT0, -, hdom⟩ := Merge.hit_of_freeAt J.whole hz' hσ hfree
  obtain ⟨h6, h2m⟩ := sidePt_top_copies J.right
  have hn₁ : (chainModel J.right).W.n = 2 * J.right.m + 7 := cm_n J.right
  have hm := J.right.two_m_pos
  obtain ⟨hNb, hPb⟩ := tour_nbrs_below J.right hPl hT2 J.right.sideBeta
  set N := J.right.sideTour J.right.sideBeta 1
  set P := J.right.sideTour J.right.sideBeta (2 * J.right.m - 1)
  set t := J.right.top with ht
  have hU1 : (J.right.slitTop - t).1 = 0 := by simp [Chazelle.Chain.slitTop, t]
  have hU2 : 0 < (J.right.slitTop - t).2 := by
    simp only [Chazelle.Chain.slitTop, Prod.snd_sub, t]; linarith [J.right.top_snd_lt_radius]
  have hsub : ∀ s : ℝ, rayPt t s 1 - t = ((s, 0) : Point) := by
    intro s; ext <;> simp [rayPt]
  refine ⟨⟨hT0, fun s h0 h1 => dom_right J (hdom s h0 h1) (by simpa [rayPt] using ha₁), ?_⟩, ?_, ?_⟩
  · rw [hend, ← h6]
    exact hM₁.trace 6 (by omega) 0 le_rfl zero_le_one
  · rintro rfl
    refine ⟨by omega, le_rfl, zero_lt_one, by rw [hend]; exact h2m, ?_⟩
    rw [hend, sideLeft_top_last, ← ht]
    unfold sideLeftOf
    rw [hsub]
    refine Chazelle.Chain.sideCcw_west hU1 hU2 rfl (by norm_num)
      (by simp only [Prod.snd_sub]; linarith) (sub_ne_zero.2 (J.right.sideTour_last_ne_top hPl _))
      ?_
    unfold sideCross; simp only [Prod.snd_sub]; rintro ⟨h1, -⟩; linarith
  · rintro rfl
    refine ⟨by omega, le_rfl, zero_lt_one, by rw [hend]; exact h6, ?_⟩
    rw [hend, sideLeft_top_first, ← ht]
    unfold sideLeftOf
    rw [show -(-1 : ℝ) = 1 by norm_num, hsub]
    refine Chazelle.Chain.sideCcw_east hU1 hU2 rfl one_pos
      (by simp only [Prod.snd_sub]; linarith) (sub_ne_zero.2 (J.right.sideTour_one_ne_top hPl _)) ?_
    unfold sideCross; simp only [Prod.snd_sub]; rintro ⟨h1, -⟩; linarith

end Machine

end Sweep

end

end Chazelle.Core
