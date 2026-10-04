module

public import Chazelle.Core.SweepMachine1

/-!
# The sweep (WP-D), part 18: the abstract machine, labels across chords

The machine processes the chords attached at an event key one by one, in the order in which the
walk turns around the key (a tie at a walk vertex has two chords: the one bounding the region before
the key, then the one bounding the region after it).  Its label is attached to **the side of the
last crossed chord**: `SideLabel J S₂ e ρ λ` says that `λ` is a valid label (`Valid`) of every
region of `F₂⁺` on the side `ρ` of the chord `e` (there is exactly one).

* `sideLabel_of_valid`: a valid label of a region on a side of a chord is a side label.
* `sideLabel_fused` (rule for a fused chord `e ⊆ c ∈ S₂` attached in the stretch away from the
  base and the split vertex): the region of `S₂` on the same side of `c`.
* `sideLabel_faced` (rule for a chord attached alone at a stretch position): the region of `S₂`
  faced in the model of `C₂` just after or just before the counterpart position
  (`rlabel_of_faced`).
* `sideLabel_tie_middle`: at a tie at a walk vertex the middle region is on the same side of both
  chords, so a side label passes from one chord to the other.
* `AfterOK`: the label is valid for the region faced just after an event key;
  `afterOK_unique`, `afterOK_tie`: it is the side label of the chord bounding that region;
  `valid_of_afterOK`: it is valid for every non-cut position up to the next cut (the queries).
-/

namespace Chazelle.Core

@[expose] public section

open Set Filter Topology Metric
open Chazelle.Chain (SideAttach sideInArc sidePt sideLeft freeIn regionsIn)
open WalkEmbed

namespace Sweep

section Machine

variable (J : Merge.Junction)

/-- `λ` is a valid label of every region of `F₂⁺` on the side `ρ` of the chord `e`. -/
def SideLabel (S₂ : Set (Set Point)) (e : Set Point) (ρ : ℝ) (L : Set Point) : Prop :=
  ∀ G ∈ (chainModel J.whole).regions (F₂plus J S₂), SideOf (chainModel J.whole) ρ e G →
    Valid J S₂ G L

/-- `λ` is a valid label of the region faced just after the position `(p, t)`. -/
def AfterOK (S₂ : Set (Set Point)) (p : ℕ) (t : ℝ) (L : Set Point) : Prop :=
  ∀ G ∈ (chainModel J.whole).regions (F₂plus J S₂), AfterFaces (chainModel J.whole) p t G →
    Valid J S₂ G L

/-- **A valid label of a region on a side of an attached chord is a side label** (the region on a
side is unique). -/
theorem sideLabel_of_valid (hP : J.P.Simple) {S₂ : Set (Set Point)}
    (hS₂ : S₂ ⊆ Merge.augChords J.right) (_hS₂f : S₂.Finite) {e : Set Point}
    (he : e ∈ F₂plus J S₂) {p : ℕ} {t : ℝ} (hA : SideAttach (chainModel J.whole).W e p t)
    {ρ : ℝ} {G : Set Point} (hG : G ∈ (chainModel J.whole).regions (F₂plus J S₂))
    (hS : SideOf (chainModel J.whole) ρ e G) {L : Set Point} (hV : Valid J S₂ G L) :
    SideLabel J S₂ e ρ L := by
  have hM : WalkAx (chainModel J.whole) := FactsChain.walkAx J.whole hP
  have heA : e ∈ (chainModel J.whole).Adm := F₂plus_subset J hS₂ he
  obtain ⟨z, hz, hzD⟩ := exists_mem_dom hM heA hA
  intro G' hG' hS'
  rw [← sideOf_eq hG hG' hS hS' hz hzD]
  exact hV

/-- **Rule for a fused chord**: `e ⊆ c ∈ S₂` attached at the stretch position `d` (not the base,
not the split vertex): the side labels of `e` are the regions of `S₂` on the same side of `c`. -/
theorem sideLabel_fused (hP : J.P.Simple) {Q : Polygon}
    {S₂ : Set (Set Point)} (hS₂ : (chainModel J.right).ChordFamily Q S₂)
    (hF : (chainModel J.whole).ChordFamily Q (F₂plus J S₂)) {e c : Set Point}
    (he : e ∈ F₂plus J S₂) (hc : c ∈ S₂) (hec : e ⊆ c) {d : ℕ} (hd : d < rL1 J + rL2 J)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) (hsec : t = 0 → d ≠ 0 ∧ d ≠ rL1 J)
    (hA : SideAttach (chainModel J.whole).W e
      ((6 + tpos J.whole J.m₁ + d) % (chainModel J.whole).W.n) t)
    {ρ : ℝ} (hρ : ρ = 1 ∨ ρ = -1) {V : Set Point} (hV : V ∈ (chainModel J.right).regions S₂)
    (hVs : SideOf (chainModel J.right) ρ c V) : SideLabel J S₂ e ρ V :=
  fun _G hG hS => valid_of_vlabel J hP hS₂ hF hG hV
    ⟨e, c, ρ, d, t, he, hc, hec, hρ, hd, ht0, ht1, hsec, hA, hS, hVs⟩

/-- **Rule for a chord attached alone at a stretch position** `d` (the top chords and the shared
chords): the side label on the side `ρ` is the region of `S₂` faced in the model of `C₂` just after
(if `ρ dir = -1`) or just before (if `ρ dir = 1`) the counterpart position, `dir` the direction
of the chord from the position. -/
theorem sideLabel_faced (hP : J.P.Simple) {Q : Polygon}
    {S₂ : Set (Set Point)} (hS₂ : (chainModel J.right).ChordFamily Q S₂)
    (hF : (chainModel J.whole).ChordFamily Q (F₂plus J S₂)) {e : Set Point}
    (he : e ∈ F₂plus J S₂) {d : ℕ} (hd : d < rL1 J + rL2 J) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1)
    (hA : SideAttach (chainModel J.whole).W e
      ((6 + tpos J.whole J.m₁ + d) % (chainModel J.whole).W.n) t)
    (huniq : ∀ e' ∈ F₂plus J S₂, SideAttach (chainModel J.whole).W e'
      ((6 + tpos J.whole J.m₁ + d) % (chainModel J.whole).W.n) t → e' = e)
    {dir : ℝ}
    (hdir : (dir = 1 ∧ ∀ z ∈ e, (sidePt (chainModel J.whole).W
        ((6 + tpos J.whole J.m₁ + d) % (chainModel J.whole).W.n) t).1 ≤ z.1) ∨
      (dir = -1 ∧ ∀ z ∈ e, z.1 ≤ (sidePt (chainModel J.whole).W
        ((6 + tpos J.whole J.m₁ + d) % (chainModel J.whole).W.n) t).1))
    {ρ : ℝ} (hρ : ρ = 1 ∨ ρ = -1) {V : Set Point} (hV : V ∈ (chainModel J.right).regions S₂)
    (hVf : (ρ * dir = -1 → AfterFaces (chainModel J.right)
        ((6 + tpos J.right 0 + dq (rL1 J) (rδ J) d) % (chainModel J.right).W.n) t V) ∧
      (ρ * dir = 1 → 0 < t → BeforeFaces (chainModel J.right)
        ((6 + tpos J.right 0 + dq (rL1 J) (rδ J) d) % (chainModel J.right).W.n) t V) ∧
      (ρ * dir = 1 → t = 0 → BeforeFaces (chainModel J.right)
        ((6 + tpos J.right 0 + (dq (rL1 J) (rδ J) (d - 1) + 1)) % (chainModel J.right).W.n) 0 V))
    (hd1 : ρ * dir = 1 → t = 0 → 1 ≤ d) : SideLabel J S₂ e ρ V := by
  intro G hG hS
  have hfac := label_faced J hP hF he hA huniq hρ hG hS hdir
  obtain ⟨hR1, hR2⟩ := rlabel_of_faced J hP hS₂.2.1 hS₂.1 hd ht0 ht1 hfac
  have hdir' : dir = 1 ∨ dir = -1 := by rcases hdir with ⟨h, -⟩ | ⟨h, -⟩ <;> simp [h]
  have hcase : ρ * dir = -1 ∨ ρ * dir = 1 := by
    rcases hρ with rfl | rfl <;> rcases hdir' with rfl | rfl <;> norm_num
  refine valid_of_rlabel J hP hS₂.2.1 hS₂.1 hG hV ?_
  rcases hcase with h | h
  · exact hR1 h V (hVf.1 h)
  · rcases ht0.lt_or_eq with ht | ht
    · exact (hR2 h V).1 ht (hVf.2.1 h ht)
    · exact (hR2 h V).2 ht.symm (hd1 h ht.symm) (hVf.2.2 h ht.symm)

/-- **The middle region of a tie at a walk vertex** lies on the same side of both chords: a side
label on that side passes from one chord to the other.  (`ρ = 1` if the walk edge after the vertex
descends, `ρ = -1` if it ascends.) -/
theorem sideLabel_tie_middle (hP : J.P.Simple) {Q : Polygon} {S₂ : Set (Set Point)}
    (hF : (chainModel J.whole).ChordFamily Q (F₂plus J S₂)) {e e' : Set Point}
    (he : e ∈ F₂plus J S₂) (he' : e' ∈ F₂plus J S₂) (hne : e' ≠ e) {p : ℕ} {t : ℝ}
    (hA : SideAttach (chainModel J.whole).W e p t) (hA' : SideAttach (chainModel J.whole).W e' p t)
    {ρ : ℝ}
    (hρ : (((chainModel J.whole).wb p).2 < ((chainModel J.whole).wa p).2 ∧ ρ = 1) ∨
      (((chainModel J.whole).wa p).2 < ((chainModel J.whole).wb p).2 ∧ ρ = -1))
    {dir : ℝ}
    (hdir : (dir = 1 ∧ ∀ z ∈ e, (sidePt (chainModel J.whole).W p t).1 ≤ z.1) ∨
      (dir = -1 ∧ ∀ z ∈ e, z.1 ≤ (sidePt (chainModel J.whole).W p t).1))
    {L : Set Point} (h : SideLabel J S₂ e' ρ L) : SideLabel J S₂ e ρ L := by
  have hρ' : ρ = 1 ∨ ρ = -1 := by rcases hρ with ⟨-, h⟩ | ⟨-, h⟩ <;> simp [h]
  intro G hG hS
  have ht := label_faced_tie J hP hF he he' hne hA hA' hρ' hG hS hdir
  rcases hρ with ⟨h1, rfl⟩ | ⟨h1, rfl⟩
  · exact h G hG (ht.2.2.2.1 h1 rfl)
  · exact h G hG (ht.2.2.2.2 h1 rfl)

/-- **The region after a key attached by one chord**: it is on the side `-dir` of the chord. -/
theorem afterOK_unique (hP : J.P.Simple) {Q : Polygon} {S₂ : Set (Set Point)}
    (hF : (chainModel J.whole).ChordFamily Q (F₂plus J S₂)) {e : Set Point}
    (he : e ∈ F₂plus J S₂) {p : ℕ} {t : ℝ} (hA : SideAttach (chainModel J.whole).W e p t)
    (huniq : ∀ e' ∈ F₂plus J S₂, SideAttach (chainModel J.whole).W e' p t → e' = e) {dir : ℝ}
    (hdir : (dir = 1 ∧ ∀ z ∈ e, (sidePt (chainModel J.whole).W p t).1 ≤ z.1) ∨
      (dir = -1 ∧ ∀ z ∈ e, z.1 ≤ (sidePt (chainModel J.whole).W p t).1))
    {L : Set Point} (h : SideLabel J S₂ e (-dir) L) : AfterOK J S₂ p t L := by
  have hGM : GoodModel (chainModel J.whole) := Or.inl ⟨J.whole, hP, rfl⟩
  intro G hG hW
  exact h G hG (after_side hGM hF he hA huniq hdir hG hW)

/-- **The region before a key attached by one chord**: it is on the side `dir` of the chord. -/
theorem sideLabel_before_unique (hP : J.P.Simple) {Q : Polygon} {S₂ : Set (Set Point)}
    (hS₂ : S₂ ⊆ Merge.augChords J.right) (hS₂f : S₂.Finite)
    (hF : (chainModel J.whole).ChordFamily Q (F₂plus J S₂)) {e : Set Point}
    (he : e ∈ F₂plus J S₂) {p : ℕ} {t : ℝ} (hA : SideAttach (chainModel J.whole).W e p t)
    (huniq : ∀ e' ∈ F₂plus J S₂, SideAttach (chainModel J.whole).W e' p t → e' = e) {dir : ℝ}
    (hdir : (dir = 1 ∧ ∀ z ∈ e, (sidePt (chainModel J.whole).W p t).1 ≤ z.1) ∨
      (dir = -1 ∧ ∀ z ∈ e, z.1 ≤ (sidePt (chainModel J.whole).W p t).1))
    {G : Set Point} (hG : G ∈ (chainModel J.whole).regions (F₂plus J S₂))
    (hW : BeforeFaces (chainModel J.whole) p t G) {L : Set Point} (hV : Valid J S₂ G L) :
    SideLabel J S₂ e dir L := by
  have hGM : GoodModel (chainModel J.whole) := Or.inl ⟨J.whole, hP, rfl⟩
  exact sideLabel_of_valid J hP hS₂ hS₂f he hA hG (before_side hGM hF he hA huniq hdir hG hW) hV

/-- **The region after a tie at a walk vertex**: below the chord going east if the next walk edge
descends, above the chord going west if it ascends. -/
theorem afterOK_tie (hP : J.P.Simple) {Q : Polygon} {S₂ : Set (Set Point)}
    (hF : (chainModel J.whole).ChordFamily Q (F₂plus J S₂)) {ce cw : Set Point}
    (hce : ce ∈ F₂plus J S₂) (hcw : cw ∈ F₂plus J S₂) (hne : cw ≠ ce) {p : ℕ} {t : ℝ}
    (hAe : SideAttach (chainModel J.whole).W ce p t)
    (hAw : SideAttach (chainModel J.whole).W cw p t)
    (hE : ∀ z ∈ ce, (sidePt (chainModel J.whole).W p t).1 ≤ z.1)
    (hWd : ∀ z ∈ cw, z.1 ≤ (sidePt (chainModel J.whole).W p t).1) {L : Set Point}
    (h : (((chainModel J.whole).wb p).2 < ((chainModel J.whole).wa p).2 ∧
        SideLabel J S₂ ce (-1) L) ∨
      (((chainModel J.whole).wa p).2 < ((chainModel J.whole).wb p).2 ∧ SideLabel J S₂ cw 1 L)) :
    AfterOK J S₂ p t L := by
  have hGM : GoodModel (chainModel J.whole) := Or.inl ⟨J.whole, hP, rfl⟩
  intro G hG hW
  have hT := after_side_tie hGM hF hce hcw hne hAe hAw hE hWd hG
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact h2 G hG (hT.1 h1 hW)
  · exact h2 G hG (hT.2.2.1 h1 hW)

/-- **The region before a tie at a walk vertex**: below the chord going west if the next walk edge
descends, above the chord going east if it ascends. -/
theorem sideLabel_before_tie (hP : J.P.Simple) {Q : Polygon} {S₂ : Set (Set Point)}
    (hS₂ : S₂ ⊆ Merge.augChords J.right) (hS₂f : S₂.Finite)
    (hF : (chainModel J.whole).ChordFamily Q (F₂plus J S₂)) {ce cw : Set Point}
    (hce : ce ∈ F₂plus J S₂) (hcw : cw ∈ F₂plus J S₂) (hne : cw ≠ ce) {p : ℕ} {t : ℝ}
    (hAe : SideAttach (chainModel J.whole).W ce p t)
    (hAw : SideAttach (chainModel J.whole).W cw p t)
    (hE : ∀ z ∈ ce, (sidePt (chainModel J.whole).W p t).1 ≤ z.1)
    (hWd : ∀ z ∈ cw, z.1 ≤ (sidePt (chainModel J.whole).W p t).1)
    {G : Set Point} (hG : G ∈ (chainModel J.whole).regions (F₂plus J S₂))
    (hW : BeforeFaces (chainModel J.whole) p t G) {L : Set Point} (hV : Valid J S₂ G L) :
    (((chainModel J.whole).wb p).2 < ((chainModel J.whole).wa p).2 → SideLabel J S₂ cw (-1) L) ∧
      (((chainModel J.whole).wa p).2 < ((chainModel J.whole).wb p).2 → SideLabel J S₂ ce 1 L) := by
  have hGM : GoodModel (chainModel J.whole) := Or.inl ⟨J.whole, hP, rfl⟩
  have hT := after_side_tie hGM hF hce hcw hne hAe hAw hE hWd hG
  exact ⟨fun h1 => sideLabel_of_valid J hP hS₂ hS₂f hcw hAw hG (hT.2.1 h1 hW) hV,
    fun h1 => sideLabel_of_valid J hP hS₂ hS₂f hce hAe hG (hT.2.2.2 h1 hW) hV⟩

/-- **The label is valid up to the next cut**: from `AfterOK` at an event key, the label is valid
for the region faced at every later non-cut position with no cut in between. -/
theorem valid_of_afterOK (hP : J.P.Simple) {S₂ : Set (Set Point)}
    (hS₂ : S₂ ⊆ Merge.augChords J.right) (hS₂f : S₂.Finite) {pK : ℕ} {tK : ℝ}
    (hpK : pK < (chainModel J.whole).W.n) (htK0 : 0 ≤ tK) (htK1 : tK < 1) {L : Set Point}
    (hOK : AfterOK J S₂ pK tK L) {p : ℕ} {t : ℝ} (hp : p < (chainModel J.whole).W.n)
    (ht : t ∈ Ioo (0 : ℝ) 1) (hnc : ¬ (chainModel J.whole).IsCut (F₂plus J S₂) ((p : ℝ) + t))
    {G' : Set Point} (hG' : G' ∈ (chainModel J.whole).regions (F₂plus J S₂))
    (hf : (chainModel J.whole).Faces p t G')
    (hlt : off (chainModel J.whole).W.n ((6 + tpos J.whole J.m₁ : ℕ) : ℝ) ((pK : ℝ) + tK) <
      off (chainModel J.whole).W.n ((6 + tpos J.whole J.m₁ : ℕ) : ℝ) ((p : ℝ) + t))
    (hgap : ∀ x, (chainModel J.whole).IsCut (F₂plus J S₂) x → 0 ≤ x →
      x < (chainModel J.whole).W.n →
      ¬ (off (chainModel J.whole).W.n ((6 + tpos J.whole J.m₁ : ℕ) : ℝ) ((pK : ℝ) + tK) <
          off (chainModel J.whole).W.n ((6 + tpos J.whole J.m₁ : ℕ) : ℝ) x ∧
        off (chainModel J.whole).W.n ((6 + tpos J.whole J.m₁ : ℕ) : ℝ) x <
          off (chainModel J.whole).W.n ((6 + tpos J.whole J.m₁ : ℕ) : ℝ) ((p : ℝ) + t))) :
    Valid J S₂ G' L := by
  have hC := corr_right0 J hP hS₂ hS₂f
  have hM := hC.hM
  obtain ⟨-, -, -, -, G₀, hG₀, hW₀⟩ := after_region_exists hM hC.hF hC.hfin hC.hg hpK htK0 htK1
  rw [faces_after_gap hM hC.hF hC.hfin hC.hg hpK htK0 htK1 hG₀ hW₀ hp ht hnc hG' hf hlt hgap]
  exact hOK G₀ hG₀ hW₀

end Machine

end Sweep

end

end Chazelle.Core
