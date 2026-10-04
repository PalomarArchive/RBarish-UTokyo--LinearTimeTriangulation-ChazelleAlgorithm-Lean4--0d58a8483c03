module

public import Chazelle.Core.SweepMachine18

/-!
# The sweep (WP-D), part 35: the abstract machine, the tie of top chords at the split vertex

In the right case G the walk of `C` passes the top of `C₂` once, at the split vertex (offset `rL1`
of the right stretch); the chords of `F₂⁺` attached there (the top chords of `C` at the top of
`C₂`) are horizontal at the height of the top of `C₂`, so their far ends are not on `C₂`
(`TopStrict`), hence off the right stretch:

* `right_caseG`, `right_pos_cases`, `right_stretch_mem`: in case G the right stretch runs along the
  tour of `C₂` only, so its points are points of `C₂`;
* `top_far_out`: the far attachment of a chord through the top of `C₂` is off the open right
  stretch (when the box of `C` is not inside it);
* `far_attach`: an admissible chord is attached at a position of its other end;
* `valid_split_tie`: the middle region of the tie of two chords at the split vertex is `TieOut`,
  valid for every label.
-/

namespace Chazelle.Core

@[expose] public section

open Set Filter Topology Metric
open Chazelle.Chain (SideAttach sidePt sideLeft)
open WalkEmbed

namespace Sweep

/-- **An admissible chord is attached at a position of its end other than a given point.** -/
theorem far_attach {M : Model} (hM : WalkAx M) {e : Set Point} (he : e ∈ M.Adm) (x : Point) :
    ∃ (p : ℕ) (t : ℝ), SideAttach M.W e p t ∧ sidePt M.W p t ≠ x := by
  obtain ⟨a, b, hab, -, -, -, ⟨⟨pa, ta, hAa, hAa'⟩, -⟩, ⟨⟨pb, tb, hBb, hBb'⟩, -⟩⟩ := hM.ends e he
  by_cases hxa : x = a
  · exact ⟨pb, tb, hBb, by rw [hBb', hxa]; exact Ne.symm hab⟩
  · exact ⟨pa, ta, hAa, by rw [hAa']; exact Ne.symm hxa⟩

section Machine

variable (J : Merge.Junction)

/-- Case G of the right correspondence (a nonempty second piece). -/
theorem right_caseG (hlt : rL1 J < rL1 J + rL2 J) :
    rL1 J = 2 * J.right.m - tpos J.right 0 ∧ rδ J = 7 ∧ 0 < tpos J.right 0 ∧
      tpos J.right 0 < 2 * J.right.m ∧ ¬ 2 * J.whole.m - tpos J.whole J.m₁ < 2 * J.m₂ := by
  have := tpos_lt J.right 0
  have hm2 : J.right.m = J.m₂ := rfl
  unfold rL1 rL2 rδ at *
  split_ifs at hlt ⊢ <;> omega

/-- **The positions of the right stretch in the walk of `C₂`**: tour positions, unless the box of
`C` lies inside the right stretch. -/
theorem right_pos_cases {d : ℕ} (hd : d < rL1 J + rL2 J) :
    (∃ i, i < 2 * J.m₂ ∧
      (6 + tpos J.right 0 + dq (rL1 J) (rδ J) d) % (chainModel J.right).W.n = i + 6) ∨
    2 * J.whole.m - tpos J.whole J.m₁ < 2 * J.m₂ := by
  have hn₂ : (chainModel J.right).W.n = 2 * J.right.m + 7 := cm_n J.right
  have hτ := tpos_lt J.right 0
  have hm2 : J.right.m = J.m₂ := rfl
  rw [hm2] at hτ hn₂
  unfold rL1 rL2 rδ dq at *
  by_cases hA : 2 * J.whole.m - tpos J.whole J.m₁ < 2 * J.m₂
  · exact Or.inr hA
  · left
    simp only [ite_eq_right hA] at hd ⊢
    rw [hn₂]
    by_cases hN : 2 * J.m₂ ≤ 2 * J.right.m - tpos J.right 0
    · simp only [ite_eq_left hN] at hd ⊢
      rw [hm2] at hN
      have hτ0 : tpos J.right 0 = 0 := by omega
      refine ⟨d, by omega, ?_⟩
      rw [hτ0]
      split_ifs <;> (rw [Nat.mod_eq_of_lt (by omega)]; ring)
    · simp only [ite_eq_right hN] at hd ⊢
      rw [hm2] at hN hd ⊢
      split_ifs with hdl
      · exact ⟨tpos J.right 0 + d, by omega, by rw [Nat.mod_eq_of_lt (by omega)]; ring⟩
      · refine ⟨tpos J.right 0 + d - 2 * J.m₂, by omega, ?_⟩
        rw [show 6 + tpos J.right 0 + (d + 7) = (tpos J.right 0 + d - 2 * J.m₂ + 6) +
          (2 * J.m₂ + 7) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

/-- **The points of the right stretch are points of `C₂`** (the box of `C` not inside it). -/
theorem right_stretch_mem (hP : J.P.Simple) {S₂ : Set (Set Point)}
    (hS₂ : S₂ ⊆ Merge.augChords J.right) (hS₂f : S₂.Finite)
    (hbox : ¬ 2 * J.whole.m - tpos J.whole J.m₁ < 2 * J.m₂) {d : ℕ} (hd : d < rL1 J + rL2 J)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    sidePt (chainModel J.whole).W ((6 + tpos J.whole J.m₁ + d) % (chainModel J.whole).W.n) t ∈
      J.right.set := by
  have hC := corr_right0 J hP hS₂ hS₂f
  rw [hC.sidePt_eq hd t]
  rcases right_pos_cases J hd with ⟨i, hi, hqi⟩ | hA
  · rw [hqi, cm_W]
    exact J.right.sideWalk_tour_pt_mem _ (by rw [show J.right.m = J.m₂ from rfl]; omega)
      (fun h => by rw [show J.right.m = J.m₂ from rfl] at h; omega) ht0 ht1
  · exact absurd hA hbox

/-- **The far end of a chord through the top of `C₂` is off the right stretch** (the box of `C` not
inside it): it is at the height of the top of `C₂`, and the top is the only point of `C₂` there. -/
theorem top_far_out (hP : J.P.Simple) (hT2 : TopStrict J.right) {S₂ : Set (Set Point)}
    (hS₂ : S₂ ⊆ Merge.augChords J.right) (hS₂f : S₂.Finite)
    (hbox : ¬ 2 * J.whole.m - tpos J.whole J.m₁ < 2 * J.m₂) {e : Set Point}
    (he : e ∈ F₂plus J S₂) (ht : J.right.top ∈ e) {pb : ℕ} {tb : ℝ}
    (hB : SideAttach (chainModel J.whole).W e pb tb)
    (hBne : sidePt (chainModel J.whole).W pb tb ≠ J.right.top) :
    ¬ (0 < off (chainModel J.whole).W.n ((6 + tpos J.whole J.m₁ : ℕ) : ℝ) (pb + tb) ∧
      off (chainModel J.whole).W.n ((6 + tpos J.whole J.m₁ : ℕ) : ℝ) (pb + tb) <
        ((rL1 J + rL2 J : ℕ) : ℝ)) := by
  rintro ⟨h0, hL⟩
  obtain ⟨d, hd, -, hpd⟩ := stretch_decomp J hP hS₂ hS₂f hB.1 hB.2.1 hB.2.2.1 h0 hL
  have hmem := right_stretch_mem J hP hS₂ hS₂f hbox hd hB.2.1 hB.2.2.1
  rw [← hpd] at hmem
  obtain ⟨y, l, r, hH, -, heq, -, -⟩ := Merge.augChords_spec (F₂plus_subset J hS₂ he)
  have hw := hB.2.2.2.1
  rw [heq] at hw ht
  exact hBne (hT2 _ hmem (by rw [hw.1, ht.1]))

/-- **The tie at the split vertex**: two chords of `F₂⁺` attached at the split vertex of the right
stretch (case G) leave the stretch, so the region on the same side of both is `TieOut` and every
label is valid for it. -/
theorem valid_split_tie (hP : J.P.Simple) (hT2 : TopStrict J.right) {Q : Polygon}
    {S₂ : Set (Set Point)} (hS₂ : (chainModel J.right).ChordFamily Q S₂)
    (hF : (chainModel J.whole).ChordFamily Q (F₂plus J S₂)) (hlt : rL1 J < rL1 J + rL2 J)
    {e e' : Set Point} (he : e ∈ F₂plus J S₂) (he' : e' ∈ F₂plus J S₂) (hne : e' ≠ e)
    (hA : SideAttach (chainModel J.whole).W e
      ((6 + tpos J.whole J.m₁ + rL1 J) % (chainModel J.whole).W.n) 0)
    (hA' : SideAttach (chainModel J.whole).W e'
      ((6 + tpos J.whole J.m₁ + rL1 J) % (chainModel J.whole).W.n) 0)
    {ρ : ℝ} (hρ : ρ = 1 ∨ ρ = -1) {G : Set Point}
    (hG : G ∈ (chainModel J.whole).regions (F₂plus J S₂))
    (hS : SideOf (chainModel J.whole) ρ e G) (hS' : SideOf (chainModel J.whole) ρ e' G)
    (L : Set Point) : Valid J S₂ G L := by
  have hM : WalkAx (chainModel J.whole) := FactsChain.walkAx J.whole hP
  have hsplit := sidePt_split J hP hS₂.2.1 hS₂.1 hlt
  obtain ⟨hL1, -, hτ0, hτ, hbox⟩ := right_caseG J hlt
  have hd0 : rL1 J ≠ 0 := by omega
  have ht : J.right.top ∈ e := hsplit ▸ hA.2.2.2.1
  have ht' : J.right.top ∈ e' := hsplit ▸ hA'.2.2.2.1
  obtain ⟨pb, tb, hB, hBne⟩ := far_attach hM (hF.2.1 he) J.right.top
  obtain ⟨pb', tb', hB', hBne'⟩ := far_attach hM (hF.2.1 he') J.right.top
  exact valid_middle_tieOut J hP hS₂ hF he he' hne hd0 hlt hA hA' hB hB'
    (by rw [hsplit]; exact hBne) (by rw [hsplit]; exact hBne')
    (top_far_out J hP hT2 hS₂.2.1 hS₂.1 hbox he ht hB hBne)
    (top_far_out J hP hT2 hS₂.2.1 hS₂.1 hbox he' ht' hB' hBne') hρ hG hS hS' ht ht' L

/-- **A shared chord in a tie at a stretch vertex, the middle side**: let `f` be a chord of `F₂⁺`
through the shared vertex, horizontal there, attached at the vertex `(g + d, 0)` of the open right
stretch together with a second chord `f'`.  Then `f'` lies in a chord `c ∈ S₂`, and on the middle
side `ρ` of the tie the side labels of `f` are the regions of `S₂` on the side `ρ` of `c`.  (On the
faced side use `sideLabel_faced_tie`; for a chord alone at its stretch end use `sideLabel_faced`.) -/
theorem sideLabel_shared_tie (hP : J.P.Simple) {Q : Polygon}
    {S₂ : Set (Set Point)} (hS₂ : (chainModel J.right).ChordFamily Q S₂)
    (hF : (chainModel J.whole).ChordFamily Q (F₂plus J S₂)) {f f' : Set Point}
    (hf : f ∈ F₂plus J S₂) (hf' : f' ∈ F₂plus J S₂) (hne : f' ≠ f)
    (hv : J.shared ∈ f) (hvy : ∀ z ∈ f, z.2 = J.shared.2) {d : ℕ} (hd : d < rL1 J + rL2 J)
    (hd0 : d ≠ 0)
    (hfA : SideAttach (chainModel J.whole).W f
      ((6 + tpos J.whole J.m₁ + d) % (chainModel J.whole).W.n) 0)
    (hfA' : SideAttach (chainModel J.whole).W f'
      ((6 + tpos J.whole J.m₁ + d) % (chainModel J.whole).W.n) 0)
    {ρ : ℝ}
    (hρ : (((chainModel J.whole).wb ((6 + tpos J.whole J.m₁ + d) % (chainModel J.whole).W.n)).2 <
          ((chainModel J.whole).wa ((6 + tpos J.whole J.m₁ + d) % (chainModel J.whole).W.n)).2 ∧
          ρ = 1) ∨
      (((chainModel J.whole).wa ((6 + tpos J.whole J.m₁ + d) % (chainModel J.whole).W.n)).2 <
          ((chainModel J.whole).wb ((6 + tpos J.whole J.m₁ + d) % (chainModel J.whole).W.n)).2 ∧
          ρ = -1))
    {dir : ℝ}
    (hdir : (dir = 1 ∧ ∀ z ∈ f, (sidePt (chainModel J.whole).W
        ((6 + tpos J.whole J.m₁ + d) % (chainModel J.whole).W.n) 0).1 ≤ z.1) ∨
      (dir = -1 ∧ ∀ z ∈ f, z.1 ≤ (sidePt (chainModel J.whole).W
        ((6 + tpos J.whole J.m₁ + d) % (chainModel J.whole).W.n) 0).1)) :
    ∃ c ∈ S₂, f' ⊆ c ∧ ∀ V ∈ (chainModel J.right).regions S₂,
      SideOf (chainModel J.right) ρ c V → SideLabel J S₂ f ρ V := by
  have hC := corr_right0 J hP hS₂.2.1 hS₂.1
  obtain ⟨c, hc, hfc⟩ := shared_tie_partner J hP hS₂.2.1 hS₂.1 hf hf' hne hv hvy hd hd0 hfA hfA'
  have hρ' : ρ = 1 ∨ ρ = -1 := by rcases hρ with ⟨-, h⟩ | ⟨-, h⟩ <;> simp [h]
  have hoff := hC.off_M hd le_rfl zero_lt_one
  have h1 : (1 : ℝ) ≤ d := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hd0
  have h2 : (d : ℝ) + 1 ≤ ((rL1 J + rL2 J : ℕ) : ℝ) := by exact_mod_cast hd
  have hin : 0 < off (chainModel J.whole).W.n ((6 + tpos J.whole J.m₁ : ℕ) : ℝ)
      ((((6 + tpos J.whole J.m₁ + d) % (chainModel J.whole).W.n : ℕ) : ℝ) + 0) ∧
      off (chainModel J.whole).W.n ((6 + tpos J.whole J.m₁ : ℕ) : ℝ)
        ((((6 + tpos J.whole J.m₁ + d) % (chainModel J.whole).W.n : ℕ) : ℝ) + 0) <
        ((rL1 J + rL2 J : ℕ) : ℝ) := by
    rw [hoff]; constructor <;> linarith
  have hBv : sidePt (chainModel J.whole).W
      ((6 + tpos J.whole J.m₁ + d) % (chainModel J.whole).W.n) 0 ≠ J.shared := fun h =>
    off_shared_out J hP hS₂.2.1 hS₂.1 (Nat.mod_lt _ hC.n_pos) le_rfl zero_lt_one h hin
  have hns : (0 : ℝ) = 0 → sidePt (chainModel J.whole).W
      ((6 + tpos J.whole J.m₁ + d) % (chainModel J.whole).W.n) 0 ≠ J.right.top := by
    intro _ htop
    have hy := hvy _ hfA.2.2.2.1
    rw [htop] at hy
    have hvt : J.shared = J.right.top := shared_eq_top_of_snd J hy.symm.ge
    exact hBv (htop.trans hvt.symm)
  refine ⟨c, hc, hfc, fun V hV hVs => ?_⟩
  have h' := sideLabel_sub J hP hS₂ hF hc hf' hfc hfA' hin.1 hin.2 hns hρ' hV hVs
  exact sideLabel_tie_middle J hP hF hf hf' hne hfA hfA' hρ hdir h'

end Machine

end Sweep

end

end Chazelle.Core
