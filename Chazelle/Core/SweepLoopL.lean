module

public import Chazelle.Core.SweepTopL
public import Chazelle.Core.SweepLoop

/-!
# The sweep (WP-D), mirror part 11: the event-loop invariant (left side)

Mirror (sweep with `i = 1`, generated from `SweepLoop.lean` by exchanging the roles of `C₁` and `C₂`).
-/

namespace Chazelle.Core

@[expose] public section

open Set Filter Topology Metric
open Chazelle.Chain (SideAttach sideInArc sidePt sideLeft sideKey_inj)
open WalkEmbed

namespace Sweep

/-! ## The invariant -/

section Inv

variable (J : Merge.Junction)

/-- **The middle region of a tie of top chords leaving the stretch** (case G, above the two top
chords at the split vertex): two distinct chords of `F₂⁺` through the top of `C₁` attached at a
vertex position inside the right stretch (not its base), with far attachments off the stretch,
and `G` on the same side of both. -/
def TieOutL (S₁ : Set (Set Point)) (G : Set Point) : Prop :=
  ∃ (e e' : Set Point) (d : ℕ) (pb pb' : ℕ) (tb tb' : ℝ) (ρ : ℝ),
    e ∈ F₁plus J S₁ ∧ e' ∈ F₁plus J S₁ ∧ e' ≠ e ∧ d ≠ 0 ∧ d < lL1 J + lL2 J ∧
    SideAttach (chainModel J.whole).W e ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) + d) % (chainModel J.whole).W.n) 0 ∧
    SideAttach (chainModel J.whole).W e'
      ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) + d) % (chainModel J.whole).W.n) 0 ∧
    SideAttach (chainModel J.whole).W e pb tb ∧ SideAttach (chainModel J.whole).W e' pb' tb' ∧
    sidePt (chainModel J.whole).W pb tb ≠ sidePt (chainModel J.whole).W
      ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) + d) % (chainModel J.whole).W.n) 0 ∧
    sidePt (chainModel J.whole).W pb' tb' ≠ sidePt (chainModel J.whole).W
      ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) + d) % (chainModel J.whole).W.n) 0 ∧
    ¬ (0 < off (chainModel J.whole).W.n ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) : ℕ) : ℝ) (pb + tb) ∧
      off (chainModel J.whole).W.n ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) : ℕ) : ℝ) (pb + tb) <
        ((lL1 J + lL2 J : ℕ) : ℝ)) ∧
    ¬ (0 < off (chainModel J.whole).W.n ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) : ℕ) : ℝ) (pb' + tb') ∧
      off (chainModel J.whole).W.n ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) : ℕ) : ℝ) (pb' + tb') <
        ((lL1 J + lL2 J : ℕ) : ℝ)) ∧
    (ρ = 1 ∨ ρ = -1) ∧ SideOf (chainModel J.whole) ρ e G ∧ SideOf (chainModel J.whole) ρ e' G ∧
    J.left.top ∈ e ∧ J.left.top ∈ e'

/-- **The invariant of the sweep's label** `λ` for the current region `G`: every label of `G` is
`λ`; if `G` has no label, `λ` is a virtual label of `G` or `G` is the middle region of a tie
leaving the stretch (the cases in which the next stretch-anchored cut is found). -/
def ValidL (S₁ : Set (Set Point)) (G L : Set Point) : Prop :=
  (∀ V ∈ (chainModel J.left).regions S₁, LLabel J S₁ G V → V = L) ∧
    ((∀ V, ¬ LLabel J S₁ G V) → VLabelL J S₁ G L ∨ TieOutL J S₁ G)

/-- **Rule for fused chords, events after the stack pops of tie partners** (λ := the recorded side
of the chord of `S₁`): a virtual label is valid. -/
theorem valid_of_vlabelL (hP : J.P.Simple) (hT1 : TopStrict J.left) {Q : Polygon}
    {S₁ : Set (Set Point)} (hS₁ : (chainModel J.left).ChordFamily Q S₁)
    (hF : (chainModel J.whole).ChordFamily Q (F₁plus J S₁)) {G L : Set Point}
    (hG : G ∈ (chainModel J.whole).regions (F₁plus J S₁))
    (hL : L ∈ (chainModel J.left).regions S₁) (hVL : VLabelL J S₁ G L) : ValidL J S₁ G L :=
  ⟨fun _V hV hR => label_of_vlabelL J hP hT1 hS₁ hF hG hL hV hVL hR, fun _ => Or.inl hVL⟩

/-- **Rule for faced sides** (top chords, shared chords, the start; λ := the region located in
`N₂`): a label is valid. -/
theorem valid_of_rlabelL (hP : J.P.Simple) (hT1 : TopStrict J.left) {S₁ : Set (Set Point)}
    (hS₁ : S₁ ⊆ Merge.augChords J.left) (hS₁f : S₁.Finite) {G L : Set Point}
    (hG : G ∈ (chainModel J.whole).regions (F₁plus J S₁))
    (hL : L ∈ (chainModel J.left).regions S₁) (hR : LLabel J S₁ G L) : ValidL J S₁ G L :=
  ⟨fun _V hV hR' => label_left J hP hT1 hS₁ hS₁f hG hV hL hR' hR,
    fun hU => absurd hR (hU L)⟩

/-- **The middle region of a tie leaving the stretch** is valid for every `λ`. -/
theorem valid_of_tieOutL (hP : J.P.Simple) (hT1 : TopStrict J.left) {Q : Polygon}
    {S₁ : Set (Set Point)} (hS₁ : (chainModel J.left).ChordFamily Q S₁)
    (hF : (chainModel J.whole).ChordFamily Q (F₁plus J S₁)) {G : Set Point}
    (hG : G ∈ (chainModel J.whole).regions (F₁plus J S₁)) (hT : TieOutL J S₁ G) (L : Set Point) :
    ValidL J S₁ G L := by
  obtain ⟨e, e', d, pb, pb', tb, tb', ρ, he, he', hne, hd0, hd, hA, hA', hB, hB', hBne, hBne',
    hout, hout', hρ, hS, hS', ht, ht'⟩ := hT
  have hU := tie_unlabelledL J hP hT1 hS₁ hF he he' hne hd0 hd hA hA' hB hB' hBne hBne' hout hout'
    hρ hG hS hS'
  exact ⟨fun V _ hR => absurd hR (hU V), fun _ => Or.inr ⟨e, e', d, pb, pb', tb, tb', ρ, he, he',
    hne, hd0, hd, hA, hA', hB, hB', hBne, hBne', hout, hout', hρ, hS, hS', ht, ht'⟩⟩

/-- **Queries**: in a valid state the label `λ` answers every query of the region
(`answer_of_label` needs exactly the first half of `ValidL`). -/
theorem valid_labelL {S₁ : Set (Set Point)} {G L : Set Point} (h : ValidL J S₁ G L) :
    ∀ V ∈ (chainModel J.left).regions S₁, LLabel J S₁ G V → V = L := h.1

/-- **Detection from a valid state.**  Let the sweep be at a non-cut position of the `C₂` part
facing `G` with a valid label `λ`.  Then:
* if `G` has a label, every fused chord `h ⊆ c'` attached at a stretch position (not the base or
  the split vertex) with `G` on its side has `c'` touching `λ` (so `h` is a candidate);
* if `G` has no label, either the bracketL conclusion holds with `λ` (the next stretch-anchored
  cut is made by a chord of a chord of `S₁` touching `λ`, or at the shared vertex), or `G` is the
  middle of a tie leaving the stretch (the next stretch-anchored cut is made by one of its two
  chords, a top chord in the case of the top of `C₁`). -/
theorem detect_validL (hP : J.P.Simple) (hT1 : TopStrict J.left) {Q : Polygon}
    {S₁ : Set (Set Point)} (hS₁ : (chainModel J.left).ChordFamily Q S₁)
    (hF : (chainModel J.whole).ChordFamily Q (F₁plus J S₁)) {G L : Set Point}
    (hG : G ∈ (chainModel J.whole).regions (F₁plus J S₁))
    (hL : L ∈ (chainModel J.left).regions S₁) (hvalid : ValidL J S₁ G L)
    {p₀ : ℕ} {t₀ : ℝ} (hp₀ : p₀ < (chainModel J.whole).W.n) (ht₀ : t₀ ∈ Ioo (0 : ℝ) 1)
    (hnc₀ : ¬ (chainModel J.whole).IsCut (F₁plus J S₁) (p₀ + t₀))
    (hfG₀ : (chainModel J.whole).Faces p₀ t₀ G)
    (ho₀ : ((lL1 J + lL2 J : ℕ) : ℝ) <
      off (chainModel J.whole).W.n ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) : ℕ) : ℝ) (p₀ + t₀)) :
    ((∃ V₀ ∈ (chainModel J.left).regions S₁, LLabel J S₁ G V₀) →
      ∀ (h c' V' : Set Point) (ρ' : ℝ) (d : ℕ) (t : ℝ), (ρ' = 1 ∨ ρ' = -1) →
        h ∈ F₁plus J S₁ → c' ∈ S₁ → h ⊆ c' → d < lL1 J + lL2 J → 0 ≤ t → t < 1 →
        (t = 0 → d ≠ 0 ∧ d ≠ lL1 J) →
        SideAttach (chainModel J.whole).W h
          ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) + d) % (chainModel J.whole).W.n) t →
        SideOf (chainModel J.whole) ρ' h G → V' ∈ (chainModel J.left).regions S₁ →
        SideOf (chainModel J.left) ρ' c' V' →
        V' = L ∧ Chazelle.Chain.TouchesIn (chainModel J.left).D c' L) ∧
    ((∀ V, ¬ LLabel J S₁ G V) →
      (∃ ρ : ℝ, (ρ = 1 ∨ ρ = -1) ∧ BracketConclL J S₁ ρ L
        (off (chainModel J.whole).W.n ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) : ℕ) : ℝ) (p₀ + t₀))) ∨
      TieOutL J S₁ G) := by
  refine ⟨fun ⟨V₀, hV₀, hR⟩ h c' V' ρ' d t hρ' hh hc' hhc hd ht0 ht1 hsec hhA hGs hV' hVs => ?_,
    fun hU => ?_⟩
  · have h1 : V₀ = L := hvalid.1 V₀ hV₀ hR
    have h2 : V₀ = V' := label_side_genL J hP hT1 hS₁ hF hd ht0 ht1 hsec hh hc' hhc hhA hρ' hG
      hV' hV₀ hGs hVs hR
    have hVV : V' = L := h2.symm.trans h1
    refine ⟨hVV, ?_⟩
    rw [← hVV]
    exact touches_of_sideOfL J hS₁.2.1 hc' hVs
  · rcases hvalid.2 hU with h1 | h1
    · exact Or.inl (detect_unlabelledL J hP hT1 hS₁ hF hG hL hU h1 hp₀ ht₀ hnc₀ hfG₀ ho₀)
    · exact Or.inr h1

/-! ## Item (b): the partner at a tie of a shared-vertex chord -/

/-- **The kinds of chords of `F₂⁺`**: contained in a chord of `S₁`, horizontal through the shared
vertex (the shared chords), or horizontal through the top of `C₁` (the top chords). -/
theorem F₁plus_cases {S₁ : Set (Set Point)} (hS₁ : S₁ ⊆ Merge.augChords J.left) {e : Set Point}
    (he : e ∈ F₁plus J S₁) :
    (∃ c ∈ S₁, e ⊆ c) ∨ (J.shared ∈ e ∧ ∀ z ∈ e, z.2 = J.shared.2) ∨
      (J.left.top ∈ e ∧ ∀ z ∈ e, z.2 = J.left.top.2) := by
  have hvert : ∀ (k : ℕ) (σ : ℝ), J.whole.vertex k ∈ J.whole.chordSet k σ ∧
      ∀ z ∈ J.whole.chordSet k σ, z.2 = (J.whole.vertex k).2 := by
    intro k σ
    refine ⟨Geometry.left_mem_segment _ _, fun z hz => ?_⟩
    rw [Chain.chordSet_eq_hseg] at hz
    exact hz.1
  rcases he with he | ⟨σ, -, -, rfl⟩
  · rcases J.fusion_subset_image S₁ ∅ he with (⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩) | hsh
    · rw [union_empty] at hc
      left
      refine ⟨c, hc, ?_⟩
      obtain ⟨y, a, b, hH, -, hcdef, hl, hr⟩ := Merge.augChords_spec (hS₁ hc)
      obtain ⟨-, -, -, hrd⟩ := J.ends_left (hS₁ hc)
      show Merge.shoot J.whole (Merge.lend c) 1 ⊆ c
      rw [hl, hcdef]
      rw [hr] at hrd
      exact Merge.shoot_subset_pos J.whole hH.lt hrd
    · rw [union_empty] at hc
      left
      refine ⟨c, hc, ?_⟩
      obtain ⟨y, a, b, hH, -, hcdef, hl, hr⟩ := Merge.augChords_spec (hS₁ hc)
      obtain ⟨-, hld, -, -⟩ := J.ends_left (hS₁ hc)
      show Merge.shoot J.whole (Merge.rend c) (-1) ⊆ c
      rw [hr, hcdef]
      rw [hl] at hld
      exact Merge.shoot_subset_neg J.whole hH.lt hld
    · obtain ⟨σ, -, -, rfl⟩ := hsh
      right; left
      obtain ⟨h1, h2⟩ := hvert J.m₁ σ
      have hv : J.whole.vertex J.m₁ = J.shared := rfl
      rw [hv] at h1 h2
      exact ⟨h1, h2⟩
  · right; right
    obtain ⟨h1, h2⟩ := hvert (J.left.topIdx) σ
    have hv : J.whole.vertex (J.left.topIdx) = J.left.top := by
      rw [Merge.Junction.whole_vertex]; rfl
    rw [hv] at h1 h2
    exact ⟨h1, h2⟩


/-- **Item (b), the tie case.**  Let `f` be a chord of `F₂⁺` through the shared vertex,
horizontal there (a shared chord, or a piece through the shared vertex), attached at a vertex
position of the right stretch (not its base or the split vertex) where a second chord `f'` of
`F₂⁺` is attached.  Then `f'` is contained in a chord of `S₁`: the middle region of the tie then
has a virtual label through `f'`. -/
theorem shared_tie_partnerL (hP : J.P.Simple) (hT1 : TopStrict J.left) {S₁ : Set (Set Point)}
    (hS₁ : S₁ ⊆ Merge.augChords J.left) (hS₁f : S₁.Finite) {f f' : Set Point}
    (hf : f ∈ F₁plus J S₁) (hf' : f' ∈ F₁plus J S₁) (hne : f' ≠ f)
    (hv : J.shared ∈ f) (hvy : ∀ z ∈ f, z.2 = J.shared.2) {d : ℕ} (hd : d < lL1 J + lL2 J)
    (hd0 : d ≠ 0)
    (hfA : SideAttach (chainModel J.whole).W f
      ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) + d) % (chainModel J.whole).W.n) 0)
    (hfA' : SideAttach (chainModel J.whole).W f'
      ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) + d) % (chainModel J.whole).W.n) 0) :
    ∃ c ∈ S₁, f' ⊆ c := by
  have hC := corr_left J hP hT1 hS₁ hS₁f
  have hM := hC.hM
  set B := sidePt (chainModel J.whole).W
    ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) + d) % (chainModel J.whole).W.n) 0 with hBdef
  have hBD : B ∉ (chainModel J.whole).D :=
    hM.trace _ (Nat.mod_lt _ hC.n_pos) 0 le_rfl zero_le_one
  have hBv : B ≠ J.shared := by
    intro h
    apply off_shared_outL J hP hT1 hS₁ hS₁f (Nat.mod_lt _ hC.n_pos) le_rfl zero_lt_one h
    rw [hC.off_M hd le_rfl zero_lt_one]
    have : (1 : ℝ) ≤ d := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hd0
    have : (d : ℝ) + 1 ≤ ((lL1 J + lL2 J : ℕ) : ℝ) := by exact_mod_cast hd
    constructor <;> linarith
  have hvD : J.shared ∉ (chainModel J.whole).D := by
    show J.shared ∉ J.whole.dom
    refine J.not_mem_whole_dom_of_left (J.left.vertex_snd_le_top (le_refl J.left.m)) ?_
    exact fun h => J.left.not_mem_set_of_mem_dom h J.shared_mem_left
  have hBf : B ∈ f := hfA.2.2.2.1
  have hBf' : B ∈ f' := hfA'.2.2.2.1
  have hsame : J.shared ∈ f' → False := fun hv' =>
    hne (eq_of_two_ends hM (hC.hF hf') (hC.hF hf) (Ne.symm hBv) hv' hBf' hv hBf hvD hBD)
  rcases F₁plus_cases J hS₁ hf' with h | ⟨hv', -⟩ | ⟨htop, hty⟩
  · exact h
  · exact (hsame hv').elim
  · exfalso
    have h1 : B.2 = J.shared.2 := hvy B hBf
    have h2 : B.2 = J.left.top.2 := hty B hBf'
    have htv : J.shared = J.left.top := hT1 _ J.shared_mem_left (by rw [← h1, h2])
    exact hsame (htv ▸ htop)

end Inv

end Sweep

end

end Chazelle.Core
