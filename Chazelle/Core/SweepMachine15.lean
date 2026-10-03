module

public import Chazelle.Core.SweepMachine14

/-!
# The sweep (WP-D), part 31: the abstract machine, chords at a tie of the stretch

Rules for a chord `e` of `F₂⁺` crossed on the `C₁` part whose stretch attachment `B` (a walk vertex
`(g + d, 0)` of the stretch) is a tie with a second chord `e'` (top chords, shared chords at the
start):

* `sideLabel_faced_tie`: on the side on which the region is faced at `B` (by the direction of the
  walk edge after `B`), the side label is the region faced in the model of `C₂` there;
* `valid_middle_tieOut`: the middle region of a tie at the top of `C₂` whose chords both leave the
  stretch accepts every label (`TieOut`);
* `sideLabel_shared_start`: a shared chord in a tie at a stretch vertex: its partner is a fused
  chord (`shared_tie_partner`), which gives the middle region its label.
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
is the region of `S₂` faced in the model of `C₂` just after (`ρ dir = -1`) or just before
(`ρ dir = 1`) the counterpart position. -/
theorem sideLabel_faced_tie (hP : J.P.Simple) {Q : Polygon}
    {S₂ : Set (Set Point)} (hS₂ : (chainModel J.right).ChordFamily Q S₂)
    (hF : (chainModel J.whole).ChordFamily Q (F₂plus J S₂)) {e e' : Set Point}
    (he : e ∈ F₂plus J S₂) (he' : e' ∈ F₂plus J S₂) (hne : e' ≠ e) {d : ℕ}
    (hd : d < rL1 J + rL2 J) (hd1 : 1 ≤ d)
    (hA : SideAttach (chainModel J.whole).W e
      ((6 + tpos J.whole J.m₁ + d) % (chainModel J.whole).W.n) 0)
    (hA' : SideAttach (chainModel J.whole).W e'
      ((6 + tpos J.whole J.m₁ + d) % (chainModel J.whole).W.n) 0)
    {dir : ℝ}
    (hdir : (dir = 1 ∧ ∀ z ∈ e, (sidePt (chainModel J.whole).W
        ((6 + tpos J.whole J.m₁ + d) % (chainModel J.whole).W.n) 0).1 ≤ z.1) ∨
      (dir = -1 ∧ ∀ z ∈ e, z.1 ≤ (sidePt (chainModel J.whole).W
        ((6 + tpos J.whole J.m₁ + d) % (chainModel J.whole).W.n) 0).1))
    {ρ : ℝ}
    (hρ : (((chainModel J.whole).wb ((6 + tpos J.whole J.m₁ + d) % (chainModel J.whole).W.n)).2 <
          ((chainModel J.whole).wa ((6 + tpos J.whole J.m₁ + d) % (chainModel J.whole).W.n)).2 ∧
          ρ = -1) ∨
      (((chainModel J.whole).wa ((6 + tpos J.whole J.m₁ + d) % (chainModel J.whole).W.n)).2 <
          ((chainModel J.whole).wb ((6 + tpos J.whole J.m₁ + d) % (chainModel J.whole).W.n)).2 ∧
          ρ = 1))
    {V : Set Point} (hV : V ∈ (chainModel J.right).regions S₂)
    (hVf : (ρ * dir = -1 → AfterFaces (chainModel J.right)
        ((6 + tpos J.right 0 + dq (rL1 J) (rδ J) d) % (chainModel J.right).W.n) 0 V) ∧
      (ρ * dir = 1 → BeforeFaces (chainModel J.right)
        ((6 + tpos J.right 0 + (dq (rL1 J) (rδ J) (d - 1) + 1)) % (chainModel J.right).W.n) 0 V)) :
    SideLabel J S₂ e ρ V := by
  intro G hG hS
  have hρ' : ρ = 1 ∨ ρ = -1 := by rcases hρ with ⟨-, h⟩ | ⟨-, h⟩ <;> simp [h]
  have ht := label_faced_tie J hP hF he he' hne hA hA' hρ' hG hS hdir
  have hfac : FacedSide (chainModel J.whole)
      ((6 + tpos J.whole J.m₁ + d) % (chainModel J.whole).W.n) 0 ρ dir G := by
    rcases hρ with ⟨h1, rfl⟩ | ⟨h1, rfl⟩
    · exact ht.2.1 h1 rfl
    · exact ht.2.2.1 h1 rfl
  obtain ⟨hR1, hR2⟩ := rlabel_of_faced J hP hS₂.2.1 hS₂.1 hd le_rfl one_pos hfac
  have hdir' : dir = 1 ∨ dir = -1 := by rcases hdir with ⟨h, -⟩ | ⟨h, -⟩ <;> simp [h]
  have hcase : ρ * dir = -1 ∨ ρ * dir = 1 := by
    rcases hρ' with rfl | rfl <;> rcases hdir' with rfl | rfl <;> norm_num
  refine valid_of_rlabel J hP hS₂.2.1 hS₂.1 hG hV ?_
  rcases hcase with h | h
  · exact hR1 h V (hVf.1 h)
  · exact (hR2 h V).2 rfl hd1 (hVf.2 h)

/-- **The middle region of a tie at the top of `C₂` whose chords leave the stretch** accepts every
label. -/
theorem valid_middle_tieOut (hP : J.P.Simple) {Q : Polygon}
    {S₂ : Set (Set Point)} (hS₂ : (chainModel J.right).ChordFamily Q S₂)
    (hF : (chainModel J.whole).ChordFamily Q (F₂plus J S₂)) {e e' : Set Point}
    (he : e ∈ F₂plus J S₂) (he' : e' ∈ F₂plus J S₂) (hne : e' ≠ e) {d : ℕ} (hd0 : d ≠ 0)
    (hd : d < rL1 J + rL2 J)
    (hA : SideAttach (chainModel J.whole).W e
      ((6 + tpos J.whole J.m₁ + d) % (chainModel J.whole).W.n) 0)
    (hA' : SideAttach (chainModel J.whole).W e'
      ((6 + tpos J.whole J.m₁ + d) % (chainModel J.whole).W.n) 0)
    {pb pb' : ℕ} {tb tb' : ℝ} (hB : SideAttach (chainModel J.whole).W e pb tb)
    (hB' : SideAttach (chainModel J.whole).W e' pb' tb')
    (hBne : sidePt (chainModel J.whole).W pb tb ≠ sidePt (chainModel J.whole).W
      ((6 + tpos J.whole J.m₁ + d) % (chainModel J.whole).W.n) 0)
    (hBne' : sidePt (chainModel J.whole).W pb' tb' ≠ sidePt (chainModel J.whole).W
      ((6 + tpos J.whole J.m₁ + d) % (chainModel J.whole).W.n) 0)
    (hout : ¬ (0 < off (chainModel J.whole).W.n ((6 + tpos J.whole J.m₁ : ℕ) : ℝ) (pb + tb) ∧
      off (chainModel J.whole).W.n ((6 + tpos J.whole J.m₁ : ℕ) : ℝ) (pb + tb) <
        ((rL1 J + rL2 J : ℕ) : ℝ)))
    (hout' : ¬ (0 < off (chainModel J.whole).W.n ((6 + tpos J.whole J.m₁ : ℕ) : ℝ) (pb' + tb') ∧
      off (chainModel J.whole).W.n ((6 + tpos J.whole J.m₁ : ℕ) : ℝ) (pb' + tb') <
        ((rL1 J + rL2 J : ℕ) : ℝ)))
    {ρ : ℝ} (hρ : ρ = 1 ∨ ρ = -1) {G : Set Point}
    (hG : G ∈ (chainModel J.whole).regions (F₂plus J S₂))
    (hS : SideOf (chainModel J.whole) ρ e G) (hS' : SideOf (chainModel J.whole) ρ e' G)
    (ht : J.right.top ∈ e) (ht' : J.right.top ∈ e') (L : Set Point) : Valid J S₂ G L :=
  valid_of_tieOut J hP hS₂ hF hG ⟨e, e', d, pb, pb', tb, tb', ρ, he, he', hne, hd0, hd, hA, hA',
    hB, hB', hBne, hBne', hout, hout', hρ, hS, hS', ht, ht'⟩ L

end Machine

end Sweep

end

end Chazelle.Core
