module

public import Chazelle.Core.SweepMachine0L

/-!
# The sweep (WP-D), mirror of `SweepMachine2`

Mirror (sweep with `i = 1`, generated from `SweepMachine2.lean` by exchanging the roles of `C₁` and
`C₂`).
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
def SideLabelL (S₁ : Set (Set Point)) (e : Set Point) (ρ : ℝ) (L : Set Point) : Prop :=
  ∀ G ∈ (chainModel J.whole).regions (F₁plus J S₁), SideOf (chainModel J.whole) ρ e G →
    ValidL J S₁ G L

/-- `λ` is a valid label of the region faced just after the position `(p, t)`. -/
def AfterOKL (S₁ : Set (Set Point)) (p : ℕ) (t : ℝ) (L : Set Point) : Prop :=
  ∀ G ∈ (chainModel J.whole).regions (F₁plus J S₁), AfterFaces (chainModel J.whole) p t G →
    ValidL J S₁ G L

/-- **A valid label of a region on a side of an attached chord is a side label** (the region on a
side is unique). -/
theorem sideLabel_of_validL (hP : J.P.Simple) {S₁ : Set (Set Point)}
    (hS₁ : S₁ ⊆ Merge.augChords J.left) (_hS₁f : S₁.Finite) {e : Set Point}
    (he : e ∈ F₁plus J S₁) {p : ℕ} {t : ℝ} (hA : SideAttach (chainModel J.whole).W e p t)
    {ρ : ℝ} {G : Set Point} (hG : G ∈ (chainModel J.whole).regions (F₁plus J S₁))
    (hS : SideOf (chainModel J.whole) ρ e G) {L : Set Point} (hV : ValidL J S₁ G L) :
    SideLabelL J S₁ e ρ L := by
  have hM : WalkAx (chainModel J.whole) := FactsChain.walkAx J.whole hP
  have heA : e ∈ (chainModel J.whole).Adm := F₁plus_subset J hS₁ he
  obtain ⟨z, hz, hzD⟩ := exists_mem_dom hM heA hA
  intro G' hG' hS'
  rw [← sideOf_eq hG hG' hS hS' hz hzD]
  exact hV

/-- **Rule for a fused chord**: `e ⊆ c ∈ S₁` attached at the stretch position `d` (not the base,
not the split vertex): the side labels of `e` are the regions of `S₁` on the same side of `c`. -/
theorem sideLabel_fusedL (hP : J.P.Simple) (hT1 : TopStrict J.left) {Q : Polygon}
    {S₁ : Set (Set Point)} (hS₁ : (chainModel J.left).ChordFamily Q S₁)
    (hF : (chainModel J.whole).ChordFamily Q (F₁plus J S₁)) {e c : Set Point}
    (he : e ∈ F₁plus J S₁) (hc : c ∈ S₁) (hec : e ⊆ c) {d : ℕ} (hd : d < lL1 J + lL2 J)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) (hsec : t = 0 → d ≠ 0 ∧ d ≠ lL1 J)
    (hA : SideAttach (chainModel J.whole).W e
      ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) + d) % (chainModel J.whole).W.n) t)
    {ρ : ℝ} (hρ : ρ = 1 ∨ ρ = -1) {V : Set Point} (hV : V ∈ (chainModel J.left).regions S₁)
    (hVs : SideOf (chainModel J.left) ρ c V) : SideLabelL J S₁ e ρ V :=
  fun _G hG hS => valid_of_vlabelL J hP hT1 hS₁ hF hG hV
    ⟨e, c, ρ, d, t, he, hc, hec, hρ, hd, ht0, ht1, hsec, hA, hS, hVs⟩

/-- **Rule for a chord attached alone at a stretch position** `d` (the top chords and the shared
chords): the side label on the side `ρ` is the region of `S₁` faced in the model of `C₁` just after
(if `ρ dir = -1`) or just before (if `ρ dir = 1`) the counterpart position, `dir` the direction
of the chord from the position. -/
theorem sideLabel_facedL (hP : J.P.Simple) (hT1 : TopStrict J.left) {Q : Polygon}
    {S₁ : Set (Set Point)} (hS₁ : (chainModel J.left).ChordFamily Q S₁)
    (hF : (chainModel J.whole).ChordFamily Q (F₁plus J S₁)) {e : Set Point}
    (he : e ∈ F₁plus J S₁) {d : ℕ} (hd : d < lL1 J + lL2 J) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1)
    (hA : SideAttach (chainModel J.whole).W e
      ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) + d) % (chainModel J.whole).W.n) t)
    (huniq : ∀ e' ∈ F₁plus J S₁, SideAttach (chainModel J.whole).W e'
      ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) + d) % (chainModel J.whole).W.n) t → e' = e)
    {dir : ℝ}
    (hdir : (dir = 1 ∧ ∀ z ∈ e, (sidePt (chainModel J.whole).W
        ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) + d) % (chainModel J.whole).W.n) t).1 ≤ z.1) ∨
      (dir = -1 ∧ ∀ z ∈ e, z.1 ≤ (sidePt (chainModel J.whole).W
        ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) + d) % (chainModel J.whole).W.n) t).1))
    {ρ : ℝ} (hρ : ρ = 1 ∨ ρ = -1) {V : Set Point} (hV : V ∈ (chainModel J.left).regions S₁)
    (hVf : (ρ * dir = -1 → AfterFaces (chainModel J.left)
        ((6 + tpos J.left J.m₁ + dq (lL1 J) (lδ J) d) % (chainModel J.left).W.n) t V) ∧
      (ρ * dir = 1 → 0 < t → BeforeFaces (chainModel J.left)
        ((6 + tpos J.left J.m₁ + dq (lL1 J) (lδ J) d) % (chainModel J.left).W.n) t V) ∧
      (ρ * dir = 1 → t = 0 → BeforeFaces (chainModel J.left)
        ((6 + tpos J.left J.m₁ + (dq (lL1 J) (lδ J) (d - 1) + 1)) % (chainModel J.left).W.n) 0 V))
    (hd1 : ρ * dir = 1 → t = 0 → 1 ≤ d) : SideLabelL J S₁ e ρ V := by
  intro G hG hS
  have hfac := label_facedL J hP hF he hA huniq hρ hG hS hdir
  obtain ⟨hR1, hR2⟩ := rlabel_of_facedL J hP hT1 hS₁.2.1 hS₁.1 hd ht0 ht1 hfac
  have hdir' : dir = 1 ∨ dir = -1 := by rcases hdir with ⟨h, -⟩ | ⟨h, -⟩ <;> simp [h]
  have hcase : ρ * dir = -1 ∨ ρ * dir = 1 := by
    rcases hρ with rfl | rfl <;> rcases hdir' with rfl | rfl <;> norm_num
  refine valid_of_rlabelL J hP hT1 hS₁.2.1 hS₁.1 hG hV ?_
  rcases hcase with h | h
  · exact hR1 h V (hVf.1 h)
  · rcases ht0.lt_or_eq with ht | ht
    · exact (hR2 h V).1 ht (hVf.2.1 h ht)
    · exact (hR2 h V).2 ht.symm (hd1 h ht.symm) (hVf.2.2 h ht.symm)

/-- **The middle region of a tie at a walk vertex** lies on the same side of both chords: a side
label on that side passes from one chord to the other.  (`ρ = 1` if the walk edge after the vertex
descends, `ρ = -1` if it ascends.) -/
theorem sideLabel_tie_middleL (hP : J.P.Simple) {Q : Polygon} {S₁ : Set (Set Point)}
    (hF : (chainModel J.whole).ChordFamily Q (F₁plus J S₁)) {e e' : Set Point}
    (he : e ∈ F₁plus J S₁) (he' : e' ∈ F₁plus J S₁) (hne : e' ≠ e) {p : ℕ} {t : ℝ}
    (hA : SideAttach (chainModel J.whole).W e p t) (hA' : SideAttach (chainModel J.whole).W e' p t)
    {ρ : ℝ}
    (hρ : (((chainModel J.whole).wb p).2 < ((chainModel J.whole).wa p).2 ∧ ρ = 1) ∨
      (((chainModel J.whole).wa p).2 < ((chainModel J.whole).wb p).2 ∧ ρ = -1))
    {dir : ℝ}
    (hdir : (dir = 1 ∧ ∀ z ∈ e, (sidePt (chainModel J.whole).W p t).1 ≤ z.1) ∨
      (dir = -1 ∧ ∀ z ∈ e, z.1 ≤ (sidePt (chainModel J.whole).W p t).1))
    {L : Set Point} (h : SideLabelL J S₁ e' ρ L) : SideLabelL J S₁ e ρ L := by
  have hρ' : ρ = 1 ∨ ρ = -1 := by rcases hρ with ⟨-, h⟩ | ⟨-, h⟩ <;> simp [h]
  intro G hG hS
  have ht := label_faced_tieL J hP hF he he' hne hA hA' hρ' hG hS hdir
  rcases hρ with ⟨h1, rfl⟩ | ⟨h1, rfl⟩
  · exact h G hG (ht.2.2.2.1 h1 rfl)
  · exact h G hG (ht.2.2.2.2 h1 rfl)

/-- **The region after a key attached by one chord**: it is on the side `-dir` of the chord. -/
theorem afterOK_uniqueL (hP : J.P.Simple) {Q : Polygon} {S₁ : Set (Set Point)}
    (hF : (chainModel J.whole).ChordFamily Q (F₁plus J S₁)) {e : Set Point}
    (he : e ∈ F₁plus J S₁) {p : ℕ} {t : ℝ} (hA : SideAttach (chainModel J.whole).W e p t)
    (huniq : ∀ e' ∈ F₁plus J S₁, SideAttach (chainModel J.whole).W e' p t → e' = e) {dir : ℝ}
    (hdir : (dir = 1 ∧ ∀ z ∈ e, (sidePt (chainModel J.whole).W p t).1 ≤ z.1) ∨
      (dir = -1 ∧ ∀ z ∈ e, z.1 ≤ (sidePt (chainModel J.whole).W p t).1))
    {L : Set Point} (h : SideLabelL J S₁ e (-dir) L) : AfterOKL J S₁ p t L := by
  have hGM : GoodModel (chainModel J.whole) := Or.inl ⟨J.whole, hP, rfl⟩
  intro G hG hW
  exact h G hG (after_side hGM hF he hA huniq hdir hG hW)

/-- **The region before a key attached by one chord**: it is on the side `dir` of the chord. -/
theorem sideLabel_before_uniqueL (hP : J.P.Simple) {Q : Polygon} {S₁ : Set (Set Point)}
    (hS₁ : S₁ ⊆ Merge.augChords J.left) (hS₁f : S₁.Finite)
    (hF : (chainModel J.whole).ChordFamily Q (F₁plus J S₁)) {e : Set Point}
    (he : e ∈ F₁plus J S₁) {p : ℕ} {t : ℝ} (hA : SideAttach (chainModel J.whole).W e p t)
    (huniq : ∀ e' ∈ F₁plus J S₁, SideAttach (chainModel J.whole).W e' p t → e' = e) {dir : ℝ}
    (hdir : (dir = 1 ∧ ∀ z ∈ e, (sidePt (chainModel J.whole).W p t).1 ≤ z.1) ∨
      (dir = -1 ∧ ∀ z ∈ e, z.1 ≤ (sidePt (chainModel J.whole).W p t).1))
    {G : Set Point} (hG : G ∈ (chainModel J.whole).regions (F₁plus J S₁))
    (hW : BeforeFaces (chainModel J.whole) p t G) {L : Set Point} (hV : ValidL J S₁ G L) :
    SideLabelL J S₁ e dir L := by
  have hGM : GoodModel (chainModel J.whole) := Or.inl ⟨J.whole, hP, rfl⟩
  exact sideLabel_of_validL J hP hS₁ hS₁f he hA hG (before_side hGM hF he hA huniq hdir hG hW) hV

/-- **The region after a tie at a walk vertex**: below the chord going east if the next walk edge
descends, above the chord going west if it ascends. -/
theorem afterOK_tieL (hP : J.P.Simple) {Q : Polygon} {S₁ : Set (Set Point)}
    (hF : (chainModel J.whole).ChordFamily Q (F₁plus J S₁)) {ce cw : Set Point}
    (hce : ce ∈ F₁plus J S₁) (hcw : cw ∈ F₁plus J S₁) (hne : cw ≠ ce) {p : ℕ} {t : ℝ}
    (hAe : SideAttach (chainModel J.whole).W ce p t)
    (hAw : SideAttach (chainModel J.whole).W cw p t)
    (hE : ∀ z ∈ ce, (sidePt (chainModel J.whole).W p t).1 ≤ z.1)
    (hWd : ∀ z ∈ cw, z.1 ≤ (sidePt (chainModel J.whole).W p t).1) {L : Set Point}
    (h : (((chainModel J.whole).wb p).2 < ((chainModel J.whole).wa p).2 ∧
        SideLabelL J S₁ ce (-1) L) ∨
      (((chainModel J.whole).wa p).2 < ((chainModel J.whole).wb p).2 ∧ SideLabelL J S₁ cw 1 L)) :
    AfterOKL J S₁ p t L := by
  have hGM : GoodModel (chainModel J.whole) := Or.inl ⟨J.whole, hP, rfl⟩
  intro G hG hW
  have hT := after_side_tie hGM hF hce hcw hne hAe hAw hE hWd hG
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact h2 G hG (hT.1 h1 hW)
  · exact h2 G hG (hT.2.2.1 h1 hW)

/-- **The region before a tie at a walk vertex**: below the chord going west if the next walk edge
descends, above the chord going east if it ascends. -/
theorem sideLabel_before_tieL (hP : J.P.Simple) {Q : Polygon} {S₁ : Set (Set Point)}
    (hS₁ : S₁ ⊆ Merge.augChords J.left) (hS₁f : S₁.Finite)
    (hF : (chainModel J.whole).ChordFamily Q (F₁plus J S₁)) {ce cw : Set Point}
    (hce : ce ∈ F₁plus J S₁) (hcw : cw ∈ F₁plus J S₁) (hne : cw ≠ ce) {p : ℕ} {t : ℝ}
    (hAe : SideAttach (chainModel J.whole).W ce p t)
    (hAw : SideAttach (chainModel J.whole).W cw p t)
    (hE : ∀ z ∈ ce, (sidePt (chainModel J.whole).W p t).1 ≤ z.1)
    (hWd : ∀ z ∈ cw, z.1 ≤ (sidePt (chainModel J.whole).W p t).1)
    {G : Set Point} (hG : G ∈ (chainModel J.whole).regions (F₁plus J S₁))
    (hW : BeforeFaces (chainModel J.whole) p t G) {L : Set Point} (hV : ValidL J S₁ G L) :
    (((chainModel J.whole).wb p).2 < ((chainModel J.whole).wa p).2 → SideLabelL J S₁ cw (-1) L) ∧
      (((chainModel J.whole).wa p).2 < ((chainModel J.whole).wb p).2 → SideLabelL J S₁ ce 1 L) := by
  have hGM : GoodModel (chainModel J.whole) := Or.inl ⟨J.whole, hP, rfl⟩
  have hT := after_side_tie hGM hF hce hcw hne hAe hAw hE hWd hG
  exact ⟨fun h1 => sideLabel_of_validL J hP hS₁ hS₁f hcw hAw hG (hT.2.1 h1 hW) hV,
    fun h1 => sideLabel_of_validL J hP hS₁ hS₁f hce hAe hG (hT.2.2.2 h1 hW) hV⟩

/-- **The label is valid up to the next cut**: from `AfterOKL` at an event key, the label is valid
for the region faced at every later non-cut position with no cut in between. -/
theorem valid_of_afterOKL (hP : J.P.Simple) (hT1 : TopStrict J.left) {S₁ : Set (Set Point)}
    (hS₁ : S₁ ⊆ Merge.augChords J.left) (hS₁f : S₁.Finite) {pK : ℕ} {tK : ℝ}
    (hpK : pK < (chainModel J.whole).W.n) (htK0 : 0 ≤ tK) (htK1 : tK < 1) {L : Set Point}
    (hOK : AfterOKL J S₁ pK tK L) {p : ℕ} {t : ℝ} (hp : p < (chainModel J.whole).W.n)
    (ht : t ∈ Ioo (0 : ℝ) 1) (hnc : ¬ (chainModel J.whole).IsCut (F₁plus J S₁) ((p : ℝ) + t))
    {G' : Set Point} (hG' : G' ∈ (chainModel J.whole).regions (F₁plus J S₁))
    (hf : (chainModel J.whole).Faces p t G')
    (hlt : off (chainModel J.whole).W.n ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) : ℕ) : ℝ) ((pK : ℝ) + tK) <
      off (chainModel J.whole).W.n ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) : ℕ) : ℝ) ((p : ℝ) + t))
    (hgap : ∀ x, (chainModel J.whole).IsCut (F₁plus J S₁) x → 0 ≤ x →
      x < (chainModel J.whole).W.n →
      ¬ (off (chainModel J.whole).W.n ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) : ℕ) : ℝ) ((pK : ℝ) + tK) <
          off (chainModel J.whole).W.n ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) : ℕ) : ℝ) x ∧
        off (chainModel J.whole).W.n ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) : ℕ) : ℝ) x <
          off (chainModel J.whole).W.n ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) : ℕ) : ℝ) ((p : ℝ) + t))) :
    ValidL J S₁ G' L := by
  have hC := corr_left J hP hT1 hS₁ hS₁f
  have hM := hC.hM
  obtain ⟨-, -, -, -, G₀, hG₀, hW₀⟩ := after_region_exists hM hC.hF hC.hfin hC.hg hpK htK0 htK1
  rw [faces_after_gap hM hC.hF hC.hfin hC.hg hpK htK0 htK1 hG₀ hW₀ hp ht hnc hG' hf hlt hgap]
  exact hOK G₀ hG₀ hW₀

end Machine

end Sweep

end

end Chazelle.Core
