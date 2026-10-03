module

public import Chazelle.Core.SweepMachine12L

/-!
# The sweep (WP-D), mirror of `SweepMachine13`

Mirror (sweep with `i = 1`, generated from `SweepMachine13.lean` by exchanging the roles of `C₁` and
`C₂`).
-/

namespace Chazelle.Core

@[expose] public section

open Set Filter Topology Metric
open Chazelle.Chain (SideAttach sideInArc sidePt sideLeft sideCross freeIn regionsIn)
open Chazelle.Visibility (rayPt rayPt_fst rayPt_snd hseg)
open Chazelle.Geometry (lerp point_ext)
open Chazelle.Merge (FreeAt)
open WalkEmbed

namespace Sweep

section Machine

variable (J : Merge.Junction)

/-- **Two fused chords through a point of the domain of `C₁`** lie in one chord of `S₁`. -/
theorem same_parentL {S₁ : Set (Set Point)} (hS₁ : S₁ ⊆ Merge.augChords J.left)
    {c c' h h' : Set Point} (hc : c ∈ S₁) (hc' : c' ∈ S₁) (hh : h ⊆ c) (hh' : h' ⊆ c')
    {x : Point} (hx : x ∈ h) (hx' : x ∈ h') (hxD : x ∈ J.left.dom) : c = c' := by
  obtain ⟨y, l, r, hH, -, hceq, -, -⟩ := Merge.augChords_spec (hS₁ hc)
  obtain ⟨y', l', r', hH', -, hceq', -, -⟩ := Merge.augChords_spec (hS₁ hc')
  have h1 := hh hx
  have h2 := hh' hx'
  rw [hceq] at h1
  rw [hceq'] at h2
  rcases Chazelle.Chain.hchordIn_inter hH hH' h1 h2 with ⟨rfl, rfl, rfl⟩ | ⟨h3, -⟩
  · rw [hceq, hceq']
  · exfalso
    rcases h3 with h3 | h3
    · exact hH.left_not (h3 ▸ hxD)
    · exact hH.right_not (h3 ▸ hxD)

/-- **The rule at a key carrying one fused chord**: the region after the key has the label of the
region of `S₁` on the side `σ` (the shot direction) of the chord `c ∈ S₁`. -/
theorem afterOK_pieceL (hP : J.P.Simple) (hT2 : TopStrict J.right) (hT1 : TopStrict J.left)
    {Q : Polygon} {S₁ : Set (Set Point)}
    (hS₁ : (chainModel J.left).ChordFamily Q S₁)
    (hF : (chainModel J.whole).ChordFamily Q (F₁plus J S₁)) {c : Set Point} (hc : c ∈ S₁)
    {a : Point} {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (ha : (σ = 1 ∧ a = Merge.lend c) ∨ (σ = -1 ∧ a = Merge.rend c))
    (har : a ∈ J.left.set) (hav : a ≠ J.shared) (hat : a ≠ J.left.top)
    (hfree : FreeAt J.whole a σ) {pK : ℕ} {tK : ℝ}
    (hK : SideAttach (chainModel J.whole).W (Merge.shoot J.whole a σ) pK tK)
    (hKw : sidePt (chainModel J.whole).W pK tK = rayPt a σ (J.whole.hitParam a σ))
    (huniq : ∀ e' ∈ F₁plus J S₁, SideAttach (chainModel J.whole).W e' pK tK →
      e' = Merge.shoot J.whole a σ)
    {V : Set Point} (hV : V ∈ (chainModel J.left).regions S₁)
    (hVs : SideOf (chainModel J.left) σ c V) : AfterOKL J S₁ pK tK V := by
  have hhF : Merge.shoot J.whole a σ ∈ F₁plus J S₁ := by
    left; left
    rcases ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · left; exact ⟨c, Or.inl hc, hfree, rfl⟩
    · right; exact ⟨c, Or.inl hc, hfree, rfl⟩
  have hdir := dir_of_far_end J.whole hσ hKw (Merge.hitParam_nonneg _ _ _)
  refine afterOK_uniqueL J hP hF hhF hK huniq hdir ?_
  rw [neg_neg]
  exact sideLabel_pieceL J hP hT2 hT1 hS₁ hF hc ha har hav hat hfree hσ hV hVs

/-- **The rule at a tie of fused chords at a walk vertex**: the chord bounding the region after the
key (east if the next walk edge descends, west if it ascends) is seen from `a` in the direction
`σ`; the new label is the region of `S₁` on the side `σ` of its chord `c ∈ S₁`. -/
theorem afterOK_piece_tieL (hP : J.P.Simple) (hT2 : TopStrict J.right) (hT1 : TopStrict J.left)
    {Q : Polygon} {S₁ : Set (Set Point)}
    (hS₁ : (chainModel J.left).ChordFamily Q S₁)
    (hF : (chainModel J.whole).ChordFamily Q (F₁plus J S₁)) {ce cw : Set Point}
    (hce : ce ∈ F₁plus J S₁) (hcw : cw ∈ F₁plus J S₁) (hne : cw ≠ ce) {pK : ℕ}
    (hAe : SideAttach (chainModel J.whole).W ce pK 0)
    (hAw : SideAttach (chainModel J.whole).W cw pK 0)
    (hE : ∀ z ∈ ce, (sidePt (chainModel J.whole).W pK 0).1 ≤ z.1)
    (hWd : ∀ z ∈ cw, z.1 ≤ (sidePt (chainModel J.whole).W pK 0).1)
    {c : Set Point} (hc : c ∈ S₁) {a : Point} {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (ha : (σ = 1 ∧ a = Merge.lend c) ∨ (σ = -1 ∧ a = Merge.rend c))
    (har : a ∈ J.left.set) (hav : a ≠ J.shared) (hat : a ≠ J.left.top)
    (hfree : FreeAt J.whole a σ)
    (hafter : (((chainModel J.whole).wb pK).2 < ((chainModel J.whole).wa pK).2 ∧
        Merge.shoot J.whole a σ = ce ∧ σ = -1) ∨
      (((chainModel J.whole).wa pK).2 < ((chainModel J.whole).wb pK).2 ∧
        Merge.shoot J.whole a σ = cw ∧ σ = 1))
    {V : Set Point} (hV : V ∈ (chainModel J.left).regions S₁)
    (hVs : SideOf (chainModel J.left) σ c V) : AfterOKL J S₁ pK 0 V := by
  have hS := sideLabel_pieceL J hP hT2 hT1 hS₁ hF hc ha har hav hat hfree hσ hV hVs
  refine afterOK_tieL J hP hF hce hcw hne hAe hAw hE hWd ?_
  rcases hafter with ⟨h1, h2, rfl⟩ | ⟨h1, h2, rfl⟩
  · left; exact ⟨h1, by rw [← h2]; exact hS⟩
  · right; exact ⟨h1, by rw [← h2]; exact hS⟩

end Machine

end Sweep

end

end Chazelle.Core
