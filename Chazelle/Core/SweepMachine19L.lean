module

public import Chazelle.Core.SweepMachine18L

/-!
# The sweep (WP-D), mirror of `SweepMachine19`

Mirror (sweep with `i = 1`, generated from `SweepMachine19.lean` by exchanging the roles of `C₁` and
`C₂`).
-/

namespace Chazelle.Core

@[expose] public section

open Set Filter Topology Metric
open Chazelle.Chain (SideAttach sidePt sideLeft)
open WalkEmbed

namespace Sweep

section Machine

variable (J : Merge.Junction)

/-- Case G of the right correspondence (a nonempty second piece). -/
theorem right_caseGL (hlt : lL1 J < lL1 J + lL2 J) :
    lL1 J = 2 * J.left.m - tpos J.left J.m₁ ∧ lδ J = 7 ∧ 0 < tpos J.left J.m₁ ∧
      tpos J.left J.m₁ < 2 * J.left.m ∧ ¬ 2 * J.whole.m - tpos J.whole (J.m₁ + 2 * J.m₂) < 2 * J.m₁ := by
  have := tpos_lt J.left J.m₁
  have hm2 : J.left.m = J.m₁ := rfl
  unfold lL1 lL2 lδ at *
  split_ifs at hlt ⊢ <;> omega

/-- **The positions of the right stretch in the walk of `C₁`**: tour positions, unless the box of
`C` lies inside the right stretch. -/
theorem right_pos_casesL {d : ℕ} (hd : d < lL1 J + lL2 J) :
    (∃ i, i < 2 * J.m₁ ∧
      (6 + tpos J.left J.m₁ + dq (lL1 J) (lδ J) d) % (chainModel J.left).W.n = i + 6) ∨
    2 * J.whole.m - tpos J.whole (J.m₁ + 2 * J.m₂) < 2 * J.m₁ := by
  have hn₂ : (chainModel J.left).W.n = 2 * J.left.m + 7 := cm_n J.left
  have hτ := tpos_lt J.left J.m₁
  have hm2 : J.left.m = J.m₁ := rfl
  rw [hm2] at hτ hn₂
  unfold lL1 lL2 lδ dq at *
  by_cases hA : 2 * J.whole.m - tpos J.whole (J.m₁ + 2 * J.m₂) < 2 * J.m₁
  · exact Or.inr hA
  · left
    simp only [ite_eq_right hA] at hd ⊢
    rw [hn₂]
    by_cases hN : 2 * J.m₁ ≤ 2 * J.left.m - tpos J.left J.m₁
    · simp only [ite_eq_left hN] at hd ⊢
      rw [hm2] at hN
      have hτ0 : tpos J.left J.m₁ = 0 := by omega
      refine ⟨d, by omega, ?_⟩
      rw [hτ0]
      split_ifs <;> (rw [Nat.mod_eq_of_lt (by omega)]; ring)
    · simp only [ite_eq_right hN] at hd ⊢
      rw [hm2] at hN hd ⊢
      split_ifs with hdl
      · exact ⟨tpos J.left J.m₁ + d, by omega, by rw [Nat.mod_eq_of_lt (by omega)]; ring⟩
      · refine ⟨tpos J.left J.m₁ + d - 2 * J.m₁, by omega, ?_⟩
        rw [show 6 + tpos J.left J.m₁ + (d + 7) = (tpos J.left J.m₁ + d - 2 * J.m₁ + 6) +
          (2 * J.m₁ + 7) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

/-- **The points of the right stretch are points of `C₁`** (the box of `C` not inside it). -/
theorem right_stretch_memL (hP : J.P.Simple) (hT1 : TopStrict J.left) {S₁ : Set (Set Point)}
    (hS₁ : S₁ ⊆ Merge.augChords J.left) (hS₁f : S₁.Finite)
    (hbox : ¬ 2 * J.whole.m - tpos J.whole (J.m₁ + 2 * J.m₂) < 2 * J.m₁) {d : ℕ} (hd : d < lL1 J + lL2 J)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    sidePt (chainModel J.whole).W ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) + d) % (chainModel J.whole).W.n) t ∈
      J.left.set := by
  have hC := corr_left J hP hT1 hS₁ hS₁f
  rw [hC.sidePt_eq hd t]
  rcases right_pos_casesL J hd with ⟨i, hi, hqi⟩ | hA
  · rw [hqi, cm_W]
    exact J.left.sideWalk_tour_pt_mem _ (by rw [show J.left.m = J.m₁ from rfl]; omega)
      (fun h => by rw [show J.left.m = J.m₁ from rfl] at h; omega) ht0 ht1
  · exact absurd hA hbox

/-- **The far end of a chord through the top of `C₁` is off the right stretch** (the box of `C` not
inside it): it is at the height of the top of `C₁`, and the top is the only point of `C₁` there. -/
theorem top_far_outL (hP : J.P.Simple) (hT1 : TopStrict J.left) {S₁ : Set (Set Point)}
    (hS₁ : S₁ ⊆ Merge.augChords J.left) (hS₁f : S₁.Finite)
    (hbox : ¬ 2 * J.whole.m - tpos J.whole (J.m₁ + 2 * J.m₂) < 2 * J.m₁) {e : Set Point}
    (he : e ∈ F₁plus J S₁) (ht : J.left.top ∈ e) {pb : ℕ} {tb : ℝ}
    (hB : SideAttach (chainModel J.whole).W e pb tb)
    (hBne : sidePt (chainModel J.whole).W pb tb ≠ J.left.top) :
    ¬ (0 < off (chainModel J.whole).W.n ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) : ℕ) : ℝ) (pb + tb) ∧
      off (chainModel J.whole).W.n ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) : ℕ) : ℝ) (pb + tb) <
        ((lL1 J + lL2 J : ℕ) : ℝ)) := by
  rintro ⟨h0, hL⟩
  obtain ⟨d, hd, -, hpd⟩ := stretch_decompL J hP hT1 hS₁ hS₁f hB.1 hB.2.1 hB.2.2.1 h0 hL
  have hmem := right_stretch_memL J hP hT1 hS₁ hS₁f hbox hd hB.2.1 hB.2.2.1
  rw [← hpd] at hmem
  obtain ⟨y, l, r, hH, -, heq, -, -⟩ := Merge.augChords_spec (F₁plus_subset J hS₁ he)
  have hw := hB.2.2.2.1
  rw [heq] at hw ht
  exact hBne (hT1 _ hmem (by rw [hw.1, ht.1]))

/-- **The tie at the split vertex**: two chords of `F₂⁺` attached at the split vertex of the right
stretch (case G) leave the stretch, so the region on the same side of both is `TieOutL` and every
label is valid for it. -/
theorem valid_split_tieL (hP : J.P.Simple) (hT1 : TopStrict J.left) {Q : Polygon}
    {S₁ : Set (Set Point)} (hS₁ : (chainModel J.left).ChordFamily Q S₁)
    (hF : (chainModel J.whole).ChordFamily Q (F₁plus J S₁)) (hlt : lL1 J < lL1 J + lL2 J)
    {e e' : Set Point} (he : e ∈ F₁plus J S₁) (he' : e' ∈ F₁plus J S₁) (hne : e' ≠ e)
    (hA : SideAttach (chainModel J.whole).W e
      ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) + lL1 J) % (chainModel J.whole).W.n) 0)
    (hA' : SideAttach (chainModel J.whole).W e'
      ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) + lL1 J) % (chainModel J.whole).W.n) 0)
    {ρ : ℝ} (hρ : ρ = 1 ∨ ρ = -1) {G : Set Point}
    (hG : G ∈ (chainModel J.whole).regions (F₁plus J S₁))
    (hS : SideOf (chainModel J.whole) ρ e G) (hS' : SideOf (chainModel J.whole) ρ e' G)
    (L : Set Point) : ValidL J S₁ G L := by
  have hM : WalkAx (chainModel J.whole) := FactsChain.walkAx J.whole hP
  have hsplit := sidePt_splitL J hP hT1 hS₁.2.1 hS₁.1 hlt
  obtain ⟨hL1, -, hτ0, hτ, hbox⟩ := right_caseGL J hlt
  have hd0 : lL1 J ≠ 0 := by omega
  have ht : J.left.top ∈ e := hsplit ▸ hA.2.2.2.1
  have ht' : J.left.top ∈ e' := hsplit ▸ hA'.2.2.2.1
  obtain ⟨pb, tb, hB, hBne⟩ := far_attach hM (hF.2.1 he) J.left.top
  obtain ⟨pb', tb', hB', hBne'⟩ := far_attach hM (hF.2.1 he') J.left.top
  exact valid_middle_tieOutL J hP hT1 hS₁ hF he he' hne hd0 hlt hA hA' hB hB'
    (by rw [hsplit]; exact hBne) (by rw [hsplit]; exact hBne')
    (top_far_outL J hP hT1 hS₁.2.1 hS₁.1 hbox he ht hB hBne)
    (top_far_outL J hP hT1 hS₁.2.1 hS₁.1 hbox he' ht' hB' hBne') hρ hG hS hS' ht ht' L

/-- **A shared chord in a tie at a stretch vertex, the middle side**: let `f` be a chord of `F₂⁺`
through the shared vertex, horizontal there, attached at the vertex `(g + d, 0)` of the open right
stretch together with a second chord `f'`.  Then `f'` lies in a chord `c ∈ S₁`, and on the middle
side `ρ` of the tie the side labels of `f` are the regions of `S₁` on the side `ρ` of `c`.  (On the
faced side use `sideLabel_faced_tieL`; for a chord alone at its stretch end use `sideLabel_facedL`.) -/
theorem sideLabel_shared_tieL (hP : J.P.Simple) (hT1 : TopStrict J.left) {Q : Polygon}
    {S₁ : Set (Set Point)} (hS₁ : (chainModel J.left).ChordFamily Q S₁)
    (hF : (chainModel J.whole).ChordFamily Q (F₁plus J S₁)) {f f' : Set Point}
    (hf : f ∈ F₁plus J S₁) (hf' : f' ∈ F₁plus J S₁) (hne : f' ≠ f)
    (hv : J.shared ∈ f) (hvy : ∀ z ∈ f, z.2 = J.shared.2) {d : ℕ} (hd : d < lL1 J + lL2 J)
    (hd0 : d ≠ 0)
    (hfA : SideAttach (chainModel J.whole).W f
      ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) + d) % (chainModel J.whole).W.n) 0)
    (hfA' : SideAttach (chainModel J.whole).W f'
      ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) + d) % (chainModel J.whole).W.n) 0)
    {ρ : ℝ}
    (hρ : (((chainModel J.whole).wb ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) + d) % (chainModel J.whole).W.n)).2 <
          ((chainModel J.whole).wa ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) + d) % (chainModel J.whole).W.n)).2 ∧
          ρ = 1) ∨
      (((chainModel J.whole).wa ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) + d) % (chainModel J.whole).W.n)).2 <
          ((chainModel J.whole).wb ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) + d) % (chainModel J.whole).W.n)).2 ∧
          ρ = -1))
    {dir : ℝ}
    (hdir : (dir = 1 ∧ ∀ z ∈ f, (sidePt (chainModel J.whole).W
        ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) + d) % (chainModel J.whole).W.n) 0).1 ≤ z.1) ∨
      (dir = -1 ∧ ∀ z ∈ f, z.1 ≤ (sidePt (chainModel J.whole).W
        ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) + d) % (chainModel J.whole).W.n) 0).1)) :
    ∃ c ∈ S₁, f' ⊆ c ∧ ∀ V ∈ (chainModel J.left).regions S₁,
      SideOf (chainModel J.left) ρ c V → SideLabelL J S₁ f ρ V := by
  have hC := corr_left J hP hT1 hS₁.2.1 hS₁.1
  obtain ⟨c, hc, hfc⟩ := shared_tie_partnerL J hP hT1 hS₁.2.1 hS₁.1 hf hf' hne hv hvy hd hd0 hfA hfA'
  have hρ' : ρ = 1 ∨ ρ = -1 := by rcases hρ with ⟨-, h⟩ | ⟨-, h⟩ <;> simp [h]
  have hoff := hC.off_M hd le_rfl zero_lt_one
  have h1 : (1 : ℝ) ≤ d := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hd0
  have h2 : (d : ℝ) + 1 ≤ ((lL1 J + lL2 J : ℕ) : ℝ) := by exact_mod_cast hd
  have hin : 0 < off (chainModel J.whole).W.n ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) : ℕ) : ℝ)
      ((((6 + tpos J.whole (J.m₁ + 2 * J.m₂) + d) % (chainModel J.whole).W.n : ℕ) : ℝ) + 0) ∧
      off (chainModel J.whole).W.n ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) : ℕ) : ℝ)
        ((((6 + tpos J.whole (J.m₁ + 2 * J.m₂) + d) % (chainModel J.whole).W.n : ℕ) : ℝ) + 0) <
        ((lL1 J + lL2 J : ℕ) : ℝ) := by
    rw [hoff]; constructor <;> linarith
  have hBv : sidePt (chainModel J.whole).W
      ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) + d) % (chainModel J.whole).W.n) 0 ≠ J.shared := fun h =>
    off_shared_outL J hP hT1 hS₁.2.1 hS₁.1 (Nat.mod_lt _ hC.n_pos) le_rfl zero_lt_one h hin
  have hns : (0 : ℝ) = 0 → sidePt (chainModel J.whole).W
      ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) + d) % (chainModel J.whole).W.n) 0 ≠ J.left.top := by
    intro _ htop
    have hy := hvy _ hfA.2.2.2.1
    rw [htop] at hy
    have hvt : J.shared = J.left.top := hT1 _ J.shared_mem_left hy.symm
    exact hBv (htop.trans hvt.symm)
  refine ⟨c, hc, hfc, fun V hV hVs => ?_⟩
  have h' := sideLabel_subL J hP hT1 hS₁ hF hc hf' hfc hfA' hin.1 hin.2 hns hρ' hV hVs
  exact sideLabel_tie_middleL J hP hF hf hf' hne hfA hfA' hρ hdir h'

end Machine

end Sweep

end

end Chazelle.Core
