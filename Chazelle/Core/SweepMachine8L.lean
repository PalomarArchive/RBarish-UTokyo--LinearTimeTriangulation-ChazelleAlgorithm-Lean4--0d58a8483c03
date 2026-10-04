module

public import Chazelle.Core.SweepMachine7L

/-!
# The sweep (WP-D), mirror of `SweepMachine8`

Mirror (sweep with `i = 1`, generated from `SweepMachine8.lean` by exchanging the roles of `C₁` and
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

/-- **The stop chords** (precomputed by the RAM, design §9.2): the shared chords, and the chords
seen from an endpoint of a chord of `S₁` that is not on `C₁` (a box-wall endpoint). -/
def StopChordL (S₁ : Set (Set Point)) (e : Set Point) : Prop :=
  (∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ FreeAt J.whole J.shared σ ∧ e = Merge.shoot J.whole J.shared σ) ∨
  (∃ c ∈ S₁, ∃ (a : Point) (σ : ℝ), ((σ = 1 ∧ a = Merge.lend c) ∨ (σ = -1 ∧ a = Merge.rend c)) ∧
    a ∉ J.left.set ∧ FreeAt J.whole a σ ∧ e = Merge.shoot J.whole a σ)

/-- The origin of a chord seen from a point off the domain is an end of it, off the domain. -/
theorem origin_memL {a : Point} {σ : ℝ} : a ∈ Merge.shoot J.whole a σ :=
  Geometry.left_mem_segment _ _

/-- An endpoint of a chord of `S₁` is off the domain of `C`. -/
theorem end_not_mem_domL {S₁ : Set (Set Point)} (hS₁ : S₁ ⊆ Merge.augChords J.left)
    {c : Set Point} (hc : c ∈ S₁) :
    Merge.lend c ∉ J.whole.dom ∧ Merge.rend c ∉ J.whole.dom := by
  obtain ⟨y, l, r, hH, hy, -, hl, hr⟩ := Merge.augChords_spec (hS₁ hc)
  rw [hl, hr]
  exact ⟨fun hd => hH.left_not (dom_left J hd hy), fun hd => hH.right_not (dom_left J hd hy)⟩

/-- **A non-stop chord has an attachment on the open right stretch.** -/
theorem stretch_endL (hP : J.P.Simple) (_hT2 : TopStrict J.right) (hT1 : TopStrict J.left)
    {S₁ : Set (Set Point)} (hS₁ : S₁ ⊆ Merge.augChords J.left)
    (hS₁f : S₁.Finite) {e : Set Point} (he : e ∈ F₁plus J S₁) (hns : ¬ StopChordL J S₁ e) :
    ∃ (pB : ℕ) (tB : ℝ), SideAttach (chainModel J.whole).W e pB tB ∧
      0 < off (chainModel J.whole).W.n ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) : ℕ) : ℝ) (pB + tB) ∧
      off (chainModel J.whole).W.n ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) : ℕ) : ℝ) (pB + tB) <
        ((lL1 J + lL2 J : ℕ) : ℝ) ∧
      sidePt (chainModel J.whole).W pB tB ∈ J.left.set ∧
      sidePt (chainModel J.whole).W pB tB ≠ J.shared := by
  have hM : WalkAx (chainModel J.whole) := FactsChain.walkAx J.whole hP
  have hA : e ∈ Merge.augChords J.whole := F₁plus_subset J hS₁ he
  have hvD : J.shared ∉ J.whole.dom := fun hd =>
    J.whole.not_mem_set_of_mem_dom hd (J.right_set_subset J.shared_mem_right)
  -- an end of `e` on `C₁` other than the shared vertex gives the attachment
  have key : ∀ x, x ∈ e → x ∈ J.left.set → x ≠ J.shared → ∃ (pB : ℕ) (tB : ℝ),
      SideAttach (chainModel J.whole).W e pB tB ∧
      0 < off (chainModel J.whole).W.n ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) : ℕ) : ℝ) (pB + tB) ∧
      off (chainModel J.whole).W.n ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) : ℕ) : ℝ) (pB + tB) <
        ((lL1 J + lL2 J : ℕ) : ℝ) ∧
      sidePt (chainModel J.whole).W pB tB ∈ J.left.set ∧
      sidePt (chainModel J.whole).W pB tB ≠ J.shared := by
    intro x hxe hx hxv
    have hxD : x ∉ J.whole.dom := fun hd =>
      J.whole.not_mem_set_of_mem_dom hd (J.left_set_subset hx)
    obtain ⟨a, b, -, hcab, -, hopen, ⟨⟨pa, ta, hAa, hAa'⟩, -⟩, ⟨⟨pb, tb, hBb, hBb'⟩, -⟩⟩ :=
      hM.ends e hA
    have hxab : x = a ∨ x = b := by
      by_cases hxa : x = a
      · exact Or.inl hxa
      · right
        rw [hcab] at hxe
        exact seg_end hxe hxD hopen hxa
    rcases hxab with rfl | rfl
    · refine ⟨pa, ta, hAa, ?_⟩
      have := off_right_ptL J hP hT1 hS₁ hS₁f hAa.1 hAa.2.1 hAa.2.2.1 (by rw [hAa']; exact hx)
        (by rw [hAa']; exact hxv)
      exact ⟨this.1, this.2, by rw [hAa']; exact hx, by rw [hAa']; exact hxv⟩
    · refine ⟨pb, tb, hBb, ?_⟩
      have := off_right_ptL J hP hT1 hS₁ hS₁f hBb.1 hBb.2.1 hBb.2.2.1 (by rw [hBb']; exact hx)
        (by rw [hBb']; exact hxv)
      exact ⟨this.1, this.2, by rw [hBb']; exact hx, by rw [hBb']; exact hxv⟩
  -- a chord through the shared vertex is a shared chord, a stop chord
  have hshared : J.shared ∉ e := by
    intro hv'
    obtain ⟨σ, hσ, hfree, heq⟩ := chord_eq_shoot_of_end J.whole hA hv' hvD
    exact hns (Or.inl ⟨σ, hσ, hfree, heq⟩)
  rcases he with ((⟨c', hc', hfree, rfl⟩ | ⟨c', hc', hfree, rfl⟩) | hsh) | htop
  · have hc'S : c' ∈ S₁ := by simpa using hc'
    by_cases hr : Merge.lend c' ∈ J.left.set
    · exact key _ (origin_memL J) hr (fun h => hshared (h ▸ origin_memL J))
    · exact absurd (Or.inr ⟨c', hc'S, _, 1, Or.inl ⟨rfl, rfl⟩, hr, hfree, rfl⟩) hns
  · have hc'S : c' ∈ S₁ := by simpa using hc'
    by_cases hr : Merge.rend c' ∈ J.left.set
    · exact key _ (origin_memL J) hr (fun h => hshared (h ▸ origin_memL J))
    · exact absurd (Or.inr ⟨c', hc'S, _, -1, Or.inr ⟨rfl, rfl⟩, hr, hfree, rfl⟩) hns
  · obtain ⟨σ, hσ, hfree, rfl⟩ := hsh
    exact absurd (Or.inl ⟨σ, hσ, (Merge.freeAt_vertex _ _ _).2 hfree, rfl⟩) hns
  · obtain ⟨σ, hσ, hfree, rfl⟩ := htop
    have hv' : J.whole.vertex (J.left.topIdx) = J.left.top := by
      rw [Merge.Junction.whole_vertex]; rfl
    have hmem : J.left.top ∈ J.whole.chordSet (J.left.topIdx) σ := by
      rw [← hv']; exact Geometry.left_mem_segment _ _
    exact key _ hmem J.left.top_mem_set (fun h => hshared (h ▸ hmem))

/-- **Completeness of the detection**: from a valid label `λ` of the region faced at a non-cut
position of the `C₂` part, the next cut key `K` without stop chords carries a chord seen from an
endpoint (on `C₁`, not the shared vertex) of an exit chord of `λ`, or from the top of `C₁`. -/
theorem next_event_originL (hP : J.P.Simple) (hT2 : TopStrict J.right) (hT1 : TopStrict J.left)
    {Q : Polygon} {S₁ : Set (Set Point)}
    (hS₁ : (chainModel J.left).ChordFamily Q S₁)
    (hF : (chainModel J.whole).ChordFamily Q (F₁plus J S₁)) {G L : Set Point}
    (hG : G ∈ (chainModel J.whole).regions (F₁plus J S₁))
    (hL : L ∈ (chainModel J.left).regions S₁) (hvalid : ValidL J S₁ G L)
    {p₀ : ℕ} {t₀ : ℝ} (hp₀ : p₀ < (chainModel J.whole).W.n) (ht₀ : t₀ ∈ Ioo (0 : ℝ) 1)
    (hnc₀ : ¬ (chainModel J.whole).IsCut (F₁plus J S₁) (p₀ + t₀))
    (hfG₀ : (chainModel J.whole).Faces p₀ t₀ G)
    (ho₀ : ((lL1 J + lL2 J : ℕ) : ℝ) <
      off (chainModel J.whole).W.n ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) : ℕ) : ℝ) (p₀ + t₀))
    {pK : ℕ} {tK : ℝ} (hpK : pK < (chainModel J.whole).W.n) (htK0 : 0 ≤ tK) (htK1 : tK < 1)
    (hoK : off (chainModel J.whole).W.n ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) : ℕ) : ℝ) (p₀ + t₀) <
      off (chainModel J.whole).W.n ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) : ℕ) : ℝ) (pK + tK))
    (hgap : ∀ x, (chainModel J.whole).IsCut (F₁plus J S₁) x → 0 ≤ x →
      x < (chainModel J.whole).W.n →
      ¬ (off (chainModel J.whole).W.n ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) : ℕ) : ℝ) (p₀ + t₀) <
          off (chainModel J.whole).W.n ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) : ℕ) : ℝ) x ∧
        off (chainModel J.whole).W.n ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) : ℕ) : ℝ) x <
          off (chainModel J.whole).W.n ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) : ℕ) : ℝ) (pK + tK)))
    {e : Set Point} (he : e ∈ F₁plus J S₁) (heK : SideAttach (chainModel J.whole).W e pK tK)
    (hstop : ∀ e' ∈ F₁plus J S₁, SideAttach (chainModel J.whole).W e' pK tK →
      ¬ StopChordL J S₁ e') :
    ∃ h ∈ F₁plus J S₁, SideAttach (chainModel J.whole).W h pK tK ∧
      ∃ (a : Point) (σ : ℝ), (σ = 1 ∨ σ = -1) ∧ FreeAt J.whole a σ ∧
        h = Merge.shoot J.whole a σ ∧
        ((∃ c ∈ S₁, Chazelle.Chain.TouchesIn (chainModel J.left).D c L ∧
          ((σ = 1 ∧ a = Merge.lend c) ∨ (σ = -1 ∧ a = Merge.rend c)) ∧
          a ∈ J.left.set ∧ a ≠ J.shared) ∨ a = J.left.top) := by
  have hM : WalkAx (chainModel J.whole) := FactsChain.walkAx J.whole hP
  have hFs : F₁plus J S₁ ⊆ (chainModel J.whole).Adm := hF.2.1
  have hvD : J.shared ∉ J.whole.dom := fun hd =>
    J.whole.not_mem_set_of_mem_dom hd (J.right_set_subset J.shared_mem_right)
  -- the stretch attachment of `e`
  obtain ⟨pB, tB, heB, hB0, hBL, hBr, hBv⟩ :=
    stretch_endL J hP hT2 hT1 hS₁.2.1 hS₁.1 he (hstop e he heK)
  have hLK : ((lL1 J + lL2 J : ℕ) : ℝ) <
      off (chainModel J.whole).W.n ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) : ℕ) : ℝ) (pK + tK) := by linarith
  have heKB : sidePt (chainModel J.whole).W pK tK ≠ sidePt (chainModel J.whole).W pB tB := by
    intro h
    have := off_right_ptL J hP hT1 hS₁.2.1 hS₁.1 hpK htK0 htK1 (by rw [h]; exact hBr)
      (by rw [h]; exact hBv)
    linarith [this.2]
  have hnobr : ∀ e' ∈ F₁plus J S₁, SideAttach (chainModel J.whole).W e' pK tK →
      ∃ (pb : ℕ) (tb : ℝ), SideAttach (chainModel J.whole).W e' pb tb ∧
        off (chainModel J.whole).W.n ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) : ℕ) : ℝ) (pb + tb) <
          ((lL1 J + lL2 J : ℕ) : ℝ) := by
    intro e' he' heK'
    obtain ⟨pb, tb, hb, -, hbL, -⟩ :=
      stretch_endL J hP hT2 hT1 hS₁.2.1 hS₁.1 he' (hstop e' he' heK')
    exact ⟨pb, tb, hb, hbL⟩
  obtain ⟨h, hh, hhK⟩ := next_event_detectedL J hP hT1 hS₁ hF hG hL hvalid hp₀ ht₀ hnc₀ hfG₀ ho₀
    hpK htK0 htK1 hoK hgap he heK heB heKB hB0 hBL hnobr
  have hhF : h ∈ F₁plus J S₁ := hh.1
  refine ⟨h, hhF, hhK, ?_⟩
  have hns := hstop h hhF hhK
  rcases cand_casesL J hS₁.2.1 hh with ⟨c, hc, htouch, hcase⟩ | ⟨σ, hσ, hfree, rfl⟩ |
      ⟨σ, hσ, hfree, rfl⟩
  · rcases hcase with ⟨hfree, rfl⟩ | ⟨hfree, rfl⟩
    · refine ⟨_, 1, Or.inl rfl, hfree, rfl, Or.inl ⟨c, hc, htouch, Or.inl ⟨rfl, rfl⟩, ?_, ?_⟩⟩
      · by_contra hr
        exact hns (Or.inr ⟨c, hc, _, 1, Or.inl ⟨rfl, rfl⟩, hr, hfree, rfl⟩)
      · intro hlv
        exact hns (Or.inl ⟨1, Or.inl rfl, by rw [← hlv]; exact hfree, by rw [hlv]⟩)
    · refine ⟨_, -1, Or.inr rfl, hfree, rfl, Or.inl ⟨c, hc, htouch, Or.inr ⟨rfl, rfl⟩, ?_, ?_⟩⟩
      · by_contra hr
        exact hns (Or.inr ⟨c, hc, _, -1, Or.inr ⟨rfl, rfl⟩, hr, hfree, rfl⟩)
      · intro hlv
        exact hns (Or.inl ⟨-1, Or.inr rfl, by rw [← hlv]; exact hfree, by rw [hlv]⟩)
  · exact absurd (Or.inl ⟨σ, hσ, hfree, rfl⟩) hns
  · exact ⟨_, σ, hσ, hfree, rfl, Or.inr rfl⟩

/-- **A genuine hit from the top of `C₁`** (in the model of `C₂`) is the first hit in `C`: the top
chord ends there. -/
theorem top_of_genuineL (hT1 : TopStrict J.left) (ht₁ : J.left.top.2 ≤ J.right.top.2) {σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) {τ : ℝ} (hg : Genuine J.right J.left.top σ τ) :
    FreeAt J.whole J.left.top σ ∧ J.whole.hitParam J.left.top σ = τ := by
  obtain ⟨hτ, hdom, hout⟩ := hg
  have hR : J.right.radius = J.left.radius := by
    rw [FuseMath.radius_of_P J (C' := J.right) rfl, FuseMath.radius_of_P J (C' := J.left) rfl]
  -- the ray points of `C₂`'s domain at the height of the top of `C₁` are in `C₁`'s domain
  have hin : ∀ s, 0 < s → rayPt J.left.top σ s ∈ Chain.box J.right.radius →
      rayPt J.left.top σ s ∈ J.left.dom := by
    intro s hs hb
    rw [J.left.mem_dom_iff]
    refine ⟨by rw [← hR]; exact hb, fun hm => ?_, fun hm => ?_⟩
    · have := hT1 _ hm (by simp [rayPt])
      have h1 := congrArg Prod.fst this
      simp only [rayPt_fst] at h1
      rcases hσ with rfl | rfl <;> linarith
    · have := (J.left.mem_slit_iff.1 hm).1
      simp only [rayPt_fst] at this
      rcases hσ with rfl | rfl <;> linarith
  have hfree₂ : FreeAt J.left J.left.top σ := by
    filter_upwards [Ioo_mem_nhdsGT hτ] with s hs
    exact hin s hs.1 (J.right.dom_subset_box (hdom s hs.1 hs.2))
  have hz₂ : J.left.top.2 ≤ J.left.top.2 := le_rfl
  obtain ⟨hT₂, hT₂D, -⟩ := Merge.hit_of_freeAt J.left hz₂ hσ hfree₂
  have hle : τ ≤ J.left.hitParam J.left.top σ := by
    by_contra hlt
    push Not at hlt
    exact hT₂D (hin _ hT₂ (J.right.dom_subset_box (hdom _ hT₂ hlt)))
  have hg₁ : Genuine J.right J.left.top σ τ := ⟨hτ, hdom, hout⟩
  have hg₂ : Genuine J.left J.left.top σ (J.left.hitParam J.left.top σ) :=
    (genuine_iff J.left hz₂ hσ).2 ⟨hfree₂, rfl⟩
  obtain ⟨hf, hh⟩ := whole_of_genuineL J ht₁ hz₂ hσ hg₁ hg₂
  exact ⟨hf, by rw [hh, min_eq_left hle]⟩

/-- **Soundness of the detection**: a genuine hit of a shot (from a point `a` whose first hit in `C`
is the hit, e.g. by `fused_of_genuineL` or `top_of_genuineL`), arriving at a position of the left
stretch of the model of `C₂`, is the attachment of `shoot J.whole a σ` at the corresponding
position of `C`, at the offset `L + d + t`. -/
theorem cut_of_genuineL (hP : J.P.Simple) (hv : VNotTopM J) {a : Point}
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {τ : ℝ} (hτ : 0 < τ) (hhit : J.whole.hitParam a σ = τ)
    {d : ℕ} (hd : d < rL1 J + rL2 J) {t : ℝ} (hsec : t = 0 → d ≠ 0 ∧ d ≠ rL1 J)
    (hA : Arrival (chainModel J.right).W (rayPt a σ τ) σ
      ((6 + tpos J.right 0 + dq (rL1 J) (rδ J) d) % (chainModel J.right).W.n) t) :
    SideAttach (chainModel J.whole).W (Merge.shoot J.whole a σ)
        ((6 + tpos J.whole J.m₁ + d) % (chainModel J.whole).W.n) t ∧
      off (chainModel J.whole).W.n ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) : ℕ) : ℝ)
        ((((6 + tpos J.whole J.m₁ + d) % (chainModel J.whole).W.n : ℕ) : ℝ) + t) =
        ((lL1 J + lL2 J : ℕ) : ℝ) + d + t := by
  refine ⟨?_, ?_⟩
  · unfold Merge.shoot
    rw [hhit]
    exact attach_whole_of_arrivalL J hP hσ hτ hd hsec hA
  · rw [off_leftL J hv (by rw [← rL1_add_rL2 J]; exact hd) hA.2.1 hA.2.2.1, lL1_add_lL2 J]

end Machine

end Sweep

end

end Chazelle.Core
