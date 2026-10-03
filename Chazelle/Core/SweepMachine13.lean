module

public import Chazelle.Core.SweepMachine12

/-!
# The sweep (WP-D), part 29: the abstract machine, events at fused chords

At an event key `K` of the `C₁` part carrying the far end of the fused chord seen from an endpoint
`a` of `c ∈ S₂` in the direction `σ` (the shot direction of the detection), the chord leaves `K`
in the direction `-σ`, and the region faced just after `K` is on its side `σ`: **the new label is
the region of `S₂` on the side `σ` of `c`** (`up` for `σ = 1`, `dn` for `σ = -1`).

* `dir_of_far_end`: the chord seen from `a` lies on the side `-σ` of its far end.
* `afterOK_piece`: the rule at a key carrying one chord.
* `afterOK_piece_tie`: the rule at a tie (two chords at a walk vertex): the chord bounding the region
  after the key is the one going east if the next walk edge descends, west if it ascends; its shot
  direction gives the side.
* `same_parent`: two fused chords through a common point of the domain of `C₂` lie in one chord of
  `S₂` (so at a tie on `C₁` the RAM finds both pieces from the two endpoints of one exit chord).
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

/-- **The chord seen from `a` lies behind its far end.** -/
theorem dir_of_far_end (C : Chain) {a : Point} {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {w : Point}
    (hw : w = rayPt a σ (C.hitParam a σ)) (hT : 0 ≤ C.hitParam a σ) :
    ((-σ) = 1 ∧ ∀ z ∈ Merge.shoot C a σ, w.1 ≤ z.1) ∨
      ((-σ) = -1 ∧ ∀ z ∈ Merge.shoot C a σ, z.1 ≤ w.1) := by
  unfold Merge.shoot
  rw [← hw]
  rcases hσ with rfl | rfl
  · right
    refine ⟨rfl, fun z hz => ?_⟩
    obtain ⟨u, hu0, hu1, rfl⟩ := Geometry.mem_segment_iff_lerp.1 hz
    rw [hw]; simp only [Geometry.lerp_fst, rayPt_fst]; nlinarith
  · left
    refine ⟨by norm_num, fun z hz => ?_⟩
    obtain ⟨u, hu0, hu1, rfl⟩ := Geometry.mem_segment_iff_lerp.1 hz
    rw [hw]; simp only [Geometry.lerp_fst, rayPt_fst]; nlinarith

section Machine

variable (J : Merge.Junction)

/-- **Two fused chords through a point of the domain of `C₂`** lie in one chord of `S₂`. -/
theorem same_parent {S₂ : Set (Set Point)} (hS₂ : S₂ ⊆ Merge.augChords J.right)
    {c c' h h' : Set Point} (hc : c ∈ S₂) (hc' : c' ∈ S₂) (hh : h ⊆ c) (hh' : h' ⊆ c')
    {x : Point} (hx : x ∈ h) (hx' : x ∈ h') (hxD : x ∈ J.right.dom) : c = c' := by
  obtain ⟨y, l, r, hH, -, hceq, -, -⟩ := Merge.augChords_spec (hS₂ hc)
  obtain ⟨y', l', r', hH', -, hceq', -, -⟩ := Merge.augChords_spec (hS₂ hc')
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
region of `S₂` on the side `σ` (the shot direction) of the chord `c ∈ S₂`. -/
theorem afterOK_piece (hP : J.P.Simple)
    {Q : Polygon} {S₂ : Set (Set Point)}
    (hS₂ : (chainModel J.right).ChordFamily Q S₂)
    (hF : (chainModel J.whole).ChordFamily Q (F₂plus J S₂)) {c : Set Point} (hc : c ∈ S₂)
    {a : Point} {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (ha : (σ = 1 ∧ a = Merge.lend c) ∨ (σ = -1 ∧ a = Merge.rend c))
    (har : a ∈ J.right.set) (hav : a ≠ J.shared) (hat : a ≠ J.right.top)
    (hfree : FreeAt J.whole a σ) {pK : ℕ} {tK : ℝ}
    (hK : SideAttach (chainModel J.whole).W (Merge.shoot J.whole a σ) pK tK)
    (hKw : sidePt (chainModel J.whole).W pK tK = rayPt a σ (J.whole.hitParam a σ))
    (huniq : ∀ e' ∈ F₂plus J S₂, SideAttach (chainModel J.whole).W e' pK tK →
      e' = Merge.shoot J.whole a σ)
    {V : Set Point} (hV : V ∈ (chainModel J.right).regions S₂)
    (hVs : SideOf (chainModel J.right) σ c V) : AfterOK J S₂ pK tK V := by
  have hhF : Merge.shoot J.whole a σ ∈ F₂plus J S₂ := by
    left; left
    rcases ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · left; exact ⟨c, Or.inr hc, hfree, rfl⟩
    · right; exact ⟨c, Or.inr hc, hfree, rfl⟩
  have hdir := dir_of_far_end J.whole hσ hKw (Merge.hitParam_nonneg _ _ _)
  refine afterOK_unique J hP hF hhF hK huniq hdir ?_
  rw [neg_neg]
  exact sideLabel_piece J hP hS₂ hF hc ha har hav hat hfree hσ hV hVs

/-- **The rule at a tie of fused chords at a walk vertex**: the chord bounding the region after the
key (east if the next walk edge descends, west if it ascends) is seen from `a` in the direction
`σ`; the new label is the region of `S₂` on the side `σ` of its chord `c ∈ S₂`. -/
theorem afterOK_piece_tie (hP : J.P.Simple)
    {Q : Polygon} {S₂ : Set (Set Point)}
    (hS₂ : (chainModel J.right).ChordFamily Q S₂)
    (hF : (chainModel J.whole).ChordFamily Q (F₂plus J S₂)) {ce cw : Set Point}
    (hce : ce ∈ F₂plus J S₂) (hcw : cw ∈ F₂plus J S₂) (hne : cw ≠ ce) {pK : ℕ}
    (hAe : SideAttach (chainModel J.whole).W ce pK 0)
    (hAw : SideAttach (chainModel J.whole).W cw pK 0)
    (hE : ∀ z ∈ ce, (sidePt (chainModel J.whole).W pK 0).1 ≤ z.1)
    (hWd : ∀ z ∈ cw, z.1 ≤ (sidePt (chainModel J.whole).W pK 0).1)
    {c : Set Point} (hc : c ∈ S₂) {a : Point} {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (ha : (σ = 1 ∧ a = Merge.lend c) ∨ (σ = -1 ∧ a = Merge.rend c))
    (har : a ∈ J.right.set) (hav : a ≠ J.shared) (hat : a ≠ J.right.top)
    (hfree : FreeAt J.whole a σ)
    (hafter : (((chainModel J.whole).wb pK).2 < ((chainModel J.whole).wa pK).2 ∧
        Merge.shoot J.whole a σ = ce ∧ σ = -1) ∨
      (((chainModel J.whole).wa pK).2 < ((chainModel J.whole).wb pK).2 ∧
        Merge.shoot J.whole a σ = cw ∧ σ = 1))
    {V : Set Point} (hV : V ∈ (chainModel J.right).regions S₂)
    (hVs : SideOf (chainModel J.right) σ c V) : AfterOK J S₂ pK 0 V := by
  have hS := sideLabel_piece J hP hS₂ hF hc ha har hav hat hfree hσ hV hVs
  refine afterOK_tie J hP hF hce hcw hne hAe hAw hE hWd ?_
  rcases hafter with ⟨h1, h2, rfl⟩ | ⟨h1, h2, rfl⟩
  · left; exact ⟨h1, by rw [← h2]; exact hS⟩
  · right; exact ⟨h1, by rw [← h2]; exact hS⟩

end Machine

end Sweep

end

end Chazelle.Core
