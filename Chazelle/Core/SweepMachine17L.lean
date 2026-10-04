module

public import Chazelle.Core.SweepMachine15L

/-!
# The sweep (WP-D), mirror of `SweepMachine17`

Mirror (sweep with `i = 1`, generated from `SweepMachine17.lean` by exchanging the roles of `C₁` and
`C₂`).
-/

namespace Chazelle.Core

@[expose] public section

open Set Filter Topology Metric
open Chazelle.Chain (SideAttach sideInArc sidePt sideLeft sideCross freeIn regionsIn)
open Chazelle.Visibility (rayPt rayPt_fst rayPt_snd hseg)
open Chazelle.Merge (FreeAt)
open WalkEmbed

namespace Sweep

section Machine

variable (J : Merge.Junction)

/-- **Offsets of the box positions.** -/
theorem off_boxL {p : ℕ} (hp : p ≤ 5) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    (2 * J.whole.m - tpos J.whole (J.m₁ + 2 * J.m₂) < 2 * J.m₁ →
      0 < off (chainModel J.whole).W.n ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) : ℕ) : ℝ) (p + t) ∧
      off (chainModel J.whole).W.n ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) : ℕ) : ℝ) (p + t) <
        ((lL1 J + lL2 J : ℕ) : ℝ)) ∧
    (¬ 2 * J.whole.m - tpos J.whole (J.m₁ + 2 * J.m₂) < 2 * J.m₁ →
      ((lL1 J + lL2 J : ℕ) : ℝ) ≤
        off (chainModel J.whole).W.n ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) : ℕ) : ℝ) (p + t)) := by
  have hn : (chainModel J.whole).W.n = 2 * J.whole.m + 7 := J.whole.sideWalk_n J.whole.sideBeta
  have hT := tpos_lt J.whole (J.m₁ + 2 * J.m₂)
  have hrl := lL1_add_lL2 J
  have hoff : off (chainModel J.whole).W.n ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) : ℕ) : ℝ) (p + t) =
      (p : ℝ) + t - (6 + tpos J.whole (J.m₁ + 2 * J.m₂) : ℕ) + (2 * J.whole.m + 7 : ℕ) := by
    unfold off
    have : ¬ (((6 + tpos J.whole (J.m₁ + 2 * J.m₂) : ℕ) : ℝ) ≤ (p : ℝ) + t) := by
      push Not
      have : (p : ℝ) + 1 ≤ ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) : ℕ) : ℝ) := by
        push_cast; have : (p : ℝ) ≤ 5 := by exact_mod_cast hp
        have : (0 : ℝ) ≤ (tpos J.whole (J.m₁ + 2 * J.m₂) : ℝ) := Nat.cast_nonneg _
        linarith
      linarith
    rw [ite_eq_right this, hn]
  rw [hoff]
  unfold llen at hrl
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [ite_eq_left h] at hrl
    rw [hrl]
    have h' : (2 * J.whole.m : ℝ) < 2 * J.m₁ + tpos J.whole (J.m₁ + 2 * J.m₂) := by
      have : 2 * J.whole.m < 2 * J.m₁ + tpos J.whole (J.m₁ + 2 * J.m₂) := by omega
      exact_mod_cast this
    have hp' : (p : ℝ) ≤ 5 := by exact_mod_cast hp
    have hT' : (tpos J.whole (J.m₁ + 2 * J.m₂) : ℝ) < 2 * J.whole.m := by exact_mod_cast hT
    push_cast
    constructor <;> linarith
  · rw [ite_eq_right h] at hrl
    rw [hrl]
    have h' : 2 * J.m₁ + tpos J.whole (J.m₁ + 2 * J.m₂) ≤ 2 * J.whole.m := by omega
    have h'' : (2 * J.m₁ : ℝ) + tpos J.whole (J.m₁ + 2 * J.m₂) ≤ 2 * J.whole.m := by exact_mod_cast h'
    push_cast
    linarith

/-- **The rule for a chord inside a chord of `S₁`** (fused chords and wall pieces): let `f ∈ F₂⁺`,
`f ⊆ c ∈ S₁`, be attached at a position `(pB, tB)` of the open right stretch which is not the
split vertex (for instance at a point of `C₁` other than the top of `C₁`, or inside a walk edge);
then its side labels are the regions of `S₁` on the same side of `c`. -/
theorem sideLabel_subL (hP : J.P.Simple) (hT1 : TopStrict J.left) {Q : Polygon}
    {S₁ : Set (Set Point)} (hS₁ : (chainModel J.left).ChordFamily Q S₁)
    (hF : (chainModel J.whole).ChordFamily Q (F₁plus J S₁)) {c f : Set Point} (hc : c ∈ S₁)
    (hf : f ∈ F₁plus J S₁) (hfc : f ⊆ c) {pB : ℕ} {tB : ℝ}
    (hB : SideAttach (chainModel J.whole).W f pB tB)
    (h0 : 0 < off (chainModel J.whole).W.n ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) : ℕ) : ℝ) (pB + tB))
    (hL : off (chainModel J.whole).W.n ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) : ℕ) : ℝ) (pB + tB) <
      ((lL1 J + lL2 J : ℕ) : ℝ))
    (hns : tB = 0 → sidePt (chainModel J.whole).W pB tB ≠ J.left.top)
    {ρ : ℝ} (hρ : ρ = 1 ∨ ρ = -1) {V : Set Point}
    (hV : V ∈ (chainModel J.left).regions S₁) (hVs : SideOf (chainModel J.left) ρ c V) :
    SideLabelL J S₁ f ρ V := by
  have hS₁a : S₁ ⊆ Merge.augChords J.left := hS₁.2.1
  obtain ⟨d, hd, hd0, hpd⟩ := stretch_decompL J hP hT1 hS₁a hS₁.1 hB.1 hB.2.1 hB.2.2.1 h0 hL
  have hns' := hns
  rw [hpd] at hB hns'
  have hsec : tB = 0 → d ≠ 0 ∧ d ≠ lL1 J := by
    intro ht
    refine ⟨hd0 ht, fun hdr => ?_⟩
    have hlt : lL1 J < lL1 J + lL2 J := by omega
    apply hns' ht
    rw [ht, hdr]
    exact sidePt_splitL J hP hT1 hS₁a hS₁.1 hlt
  exact sideLabel_fusedL J hP hT1 hS₁ hF hf hc hfc hd hB.2.1 hB.2.2.1 hsec hB hρ hV hVs

end Machine

end Sweep

end

end Chazelle.Core
