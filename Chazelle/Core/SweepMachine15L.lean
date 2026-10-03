module

public import Chazelle.Core.SweepMachine14L

/-!
# The sweep (WP-D), mirror of `SweepMachine15`

Mirror (sweep with `i = 1`, generated from `SweepMachine15.lean` by exchanging the roles of `C₁` and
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

/-- **The faced side at a tie of the stretch**: `e`, `e'` attached at the stretch vertex `(g + d, 0)`
(`1 ≤ d`), `e` leaving it in the direction `dir`; if the region on the side `ρ` of `e` is the one
faced at the vertex (`ρ = -1` when the next walk edge descends, `ρ = 1` when it ascends), its label
is the region of `S₁` faced in the model of `C₁` just after (`ρ dir = -1`) or just before
(`ρ dir = 1`) the counterpart position. -/
theorem sideLabel_faced_tieL (hP : J.P.Simple) (hT1 : TopStrict J.left) {Q : Polygon}
    {S₁ : Set (Set Point)} (hS₁ : (chainModel J.left).ChordFamily Q S₁)
    (hF : (chainModel J.whole).ChordFamily Q (F₁plus J S₁)) {e e' : Set Point}
    (he : e ∈ F₁plus J S₁) (he' : e' ∈ F₁plus J S₁) (hne : e' ≠ e) {d : ℕ}
    (hd : d < lL1 J + lL2 J) (hd1 : 1 ≤ d)
    (hA : SideAttach (chainModel J.whole).W e
      ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) + d) % (chainModel J.whole).W.n) 0)
    (hA' : SideAttach (chainModel J.whole).W e'
      ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) + d) % (chainModel J.whole).W.n) 0)
    {dir : ℝ}
    (hdir : (dir = 1 ∧ ∀ z ∈ e, (sidePt (chainModel J.whole).W
        ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) + d) % (chainModel J.whole).W.n) 0).1 ≤ z.1) ∨
      (dir = -1 ∧ ∀ z ∈ e, z.1 ≤ (sidePt (chainModel J.whole).W
        ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) + d) % (chainModel J.whole).W.n) 0).1))
    {ρ : ℝ}
    (hρ : (((chainModel J.whole).wb ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) + d) % (chainModel J.whole).W.n)).2 <
          ((chainModel J.whole).wa ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) + d) % (chainModel J.whole).W.n)).2 ∧
          ρ = -1) ∨
      (((chainModel J.whole).wa ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) + d) % (chainModel J.whole).W.n)).2 <
          ((chainModel J.whole).wb ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) + d) % (chainModel J.whole).W.n)).2 ∧
          ρ = 1))
    {V : Set Point} (hV : V ∈ (chainModel J.left).regions S₁)
    (hVf : (ρ * dir = -1 → AfterFaces (chainModel J.left)
        ((6 + tpos J.left J.m₁ + dq (lL1 J) (lδ J) d) % (chainModel J.left).W.n) 0 V) ∧
      (ρ * dir = 1 → BeforeFaces (chainModel J.left)
        ((6 + tpos J.left J.m₁ + (dq (lL1 J) (lδ J) (d - 1) + 1)) % (chainModel J.left).W.n) 0 V)) :
    SideLabelL J S₁ e ρ V := by
  intro G hG hS
  have hρ' : ρ = 1 ∨ ρ = -1 := by rcases hρ with ⟨-, h⟩ | ⟨-, h⟩ <;> simp [h]
  have ht := label_faced_tieL J hP hF he he' hne hA hA' hρ' hG hS hdir
  have hfac : FacedSide (chainModel J.whole)
      ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) + d) % (chainModel J.whole).W.n) 0 ρ dir G := by
    rcases hρ with ⟨h1, rfl⟩ | ⟨h1, rfl⟩
    · exact ht.2.1 h1 rfl
    · exact ht.2.2.1 h1 rfl
  obtain ⟨hR1, hR2⟩ := rlabel_of_facedL J hP hT1 hS₁.2.1 hS₁.1 hd le_rfl one_pos hfac
  have hdir' : dir = 1 ∨ dir = -1 := by rcases hdir with ⟨h, -⟩ | ⟨h, -⟩ <;> simp [h]
  have hcase : ρ * dir = -1 ∨ ρ * dir = 1 := by
    rcases hρ' with rfl | rfl <;> rcases hdir' with rfl | rfl <;> norm_num
  refine valid_of_rlabelL J hP hT1 hS₁.2.1 hS₁.1 hG hV ?_
  rcases hcase with h | h
  · exact hR1 h V (hVf.1 h)
  · exact (hR2 h V).2 rfl hd1 (hVf.2 h)

/-- **The middle region of a tie at the top of `C₁` whose chords leave the stretch** accepts every
label. -/
theorem valid_middle_tieOutL (hP : J.P.Simple) (hT1 : TopStrict J.left) {Q : Polygon}
    {S₁ : Set (Set Point)} (hS₁ : (chainModel J.left).ChordFamily Q S₁)
    (hF : (chainModel J.whole).ChordFamily Q (F₁plus J S₁)) {e e' : Set Point}
    (he : e ∈ F₁plus J S₁) (he' : e' ∈ F₁plus J S₁) (hne : e' ≠ e) {d : ℕ} (hd0 : d ≠ 0)
    (hd : d < lL1 J + lL2 J)
    (hA : SideAttach (chainModel J.whole).W e
      ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) + d) % (chainModel J.whole).W.n) 0)
    (hA' : SideAttach (chainModel J.whole).W e'
      ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) + d) % (chainModel J.whole).W.n) 0)
    {pb pb' : ℕ} {tb tb' : ℝ} (hB : SideAttach (chainModel J.whole).W e pb tb)
    (hB' : SideAttach (chainModel J.whole).W e' pb' tb')
    (hBne : sidePt (chainModel J.whole).W pb tb ≠ sidePt (chainModel J.whole).W
      ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) + d) % (chainModel J.whole).W.n) 0)
    (hBne' : sidePt (chainModel J.whole).W pb' tb' ≠ sidePt (chainModel J.whole).W
      ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) + d) % (chainModel J.whole).W.n) 0)
    (hout : ¬ (0 < off (chainModel J.whole).W.n ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) : ℕ) : ℝ) (pb + tb) ∧
      off (chainModel J.whole).W.n ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) : ℕ) : ℝ) (pb + tb) <
        ((lL1 J + lL2 J : ℕ) : ℝ)))
    (hout' : ¬ (0 < off (chainModel J.whole).W.n ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) : ℕ) : ℝ) (pb' + tb') ∧
      off (chainModel J.whole).W.n ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) : ℕ) : ℝ) (pb' + tb') <
        ((lL1 J + lL2 J : ℕ) : ℝ)))
    {ρ : ℝ} (hρ : ρ = 1 ∨ ρ = -1) {G : Set Point}
    (hG : G ∈ (chainModel J.whole).regions (F₁plus J S₁))
    (hS : SideOf (chainModel J.whole) ρ e G) (hS' : SideOf (chainModel J.whole) ρ e' G)
    (ht : J.left.top ∈ e) (ht' : J.left.top ∈ e') (L : Set Point) : ValidL J S₁ G L :=
  valid_of_tieOutL J hP hT1 hS₁ hF hG ⟨e, e', d, pb, pb', tb, tb', ρ, he, he', hne, hd0, hd, hA, hA',
    hB, hB', hBne, hBne', hout, hout', hρ, hS, hS', ht, ht'⟩ L

end Machine

end Sweep

end

end Chazelle.Core
