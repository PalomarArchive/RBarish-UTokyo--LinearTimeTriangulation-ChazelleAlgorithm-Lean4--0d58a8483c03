module

public import Chazelle.Core.SweepLoopL
public import Chazelle.Core.SweepWalk

/-!
# The sweep (WP-D), mirror part 12: the walk along the C₂ part (left side)

Mirror (sweep with `i = 1`, generated from `SweepWalk.lean` by exchanging the roles of `C₁` and `C₂`).
-/

namespace Chazelle.Core

@[expose] public section

open Set Filter Topology Metric
open Chazelle.Chain (SideAttach sideInArc sidePt sideLeft sideKey_inj)
open WalkEmbed

namespace Sweep

section CandL

variable (J : Merge.Junction)

/-- **The candidate chords** of the sweep for the label `λ`: pieces of chords of `S₁` touching `λ`
(the pieces seen from the endpoints of the exit chords of `λ`), the chords through the shared
vertex (the shared chords), and the chords through the top of `C₁` (the top chords). -/
def CandL (S₁ : Set (Set Point)) (L : Set Point) : Set (Set Point) :=
  {h | h ∈ F₁plus J S₁ ∧ ((∃ c ∈ S₁, h ⊆ c ∧ Chazelle.Chain.TouchesIn (chainModel J.left).D c L) ∨
    J.shared ∈ h ∨ J.left.top ∈ h)}

/-- The attachment at offset `0` of the stretch is the shared vertex. -/
theorem sidePt_off_zeroL (hP : J.P.Simple) (hT1 : TopStrict J.left) {S₁ : Set (Set Point)}
    (hS₁ : S₁ ⊆ Merge.augChords J.left) (hS₁f : S₁.Finite) {p : ℕ} {t : ℝ}
    (hp : p < (chainModel J.whole).W.n) (ht0 : 0 ≤ t) (ht1 : t < 1)
    (h0 : off (chainModel J.whole).W.n ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) : ℕ) : ℝ) (p + t) = 0) :
    sidePt (chainModel J.whole).W p t = J.shared := by
  have hC := corr_left J hP hT1 hS₁ hS₁f
  have hg0 : (0 : ℝ) ≤ ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) : ℕ) : ℝ) := Nat.cast_nonneg _
  have hgn : ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) : ℕ) : ℝ) < (chainModel J.whole).W.n := by
    exact_mod_cast hC.hg
  obtain ⟨k0, k1⟩ := Corr.key_mem hp ht0 ht1
  have hk := off_inj hg0 hgn k0 k1 hg0 hgn (by rw [h0, off_self])
  obtain ⟨rfl, rfl⟩ := sideKey_inj ht0 ht1 le_rfl zero_lt_one
    (show (p : ℝ) + t = ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) : ℕ) : ℝ) + 0 by rw [add_zero]; exact hk)
  rw [Chazelle.Chain.sidePt_zero]
  have := hC.A1 0 (Nat.zero_le _)
  rw [add_zero, add_zero, Nat.mod_eq_of_lt hC.hg, Nat.mod_eq_of_lt hC.hg'] at this
  rw [this]
  exact left_vtx0 J

/-- The split vertex (offset `lL1` inside the stretch, case G) is the top of `C₁`. -/
theorem sidePt_splitL (hP : J.P.Simple) (hT1 : TopStrict J.left) {S₁ : Set (Set Point)}
    (hS₁ : S₁ ⊆ Merge.augChords J.left) (hS₁f : S₁.Finite) (hlt : lL1 J < lL1 J + lL2 J) :
    sidePt (chainModel J.whole).W
      ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) + lL1 J) % (chainModel J.whole).W.n) 0 = J.left.top := by
  have hC := corr_left J hP hT1 hS₁ hS₁f
  have hδ : 0 < lδ J := by
    by_contra h0
    have := hC.hδ (by omega)
    omega
  rw [Chazelle.Chain.sidePt_zero]
  have := hC.A2 0 (Nat.zero_le _)
  rw [add_zero, add_zero] at this
  rw [this, show 6 + tpos J.left J.m₁ + lL1 J + lδ J = 6 + tpos J.left J.m₁ + (lL1 J + lδ J) by ring]
  exact left_split_top J hδ

/-- **A chord of `F₂⁺` bounding a labelled region, with an attachment in the stretch, is a
candidate**: if `G` has a label and is on the side `σ` of `h`, and `h` has an attachment at an
offset below the length of the stretch, then `h ∈ CandL λ` for a valid `λ`. -/
theorem cand_of_sideL (hP : J.P.Simple) (hT1 : TopStrict J.left) {Q : Polygon}
    {S₁ : Set (Set Point)} (hS₁ : (chainModel J.left).ChordFamily Q S₁)
    (hF : (chainModel J.whole).ChordFamily Q (F₁plus J S₁)) {G L : Set Point}
    (hG : G ∈ (chainModel J.whole).regions (F₁plus J S₁))
    (_hL : L ∈ (chainModel J.left).regions S₁) (hvalid : ValidL J S₁ G L)
    (hlab : ∃ V₀ ∈ (chainModel J.left).regions S₁, LLabel J S₁ G V₀)
    {h : Set Point} (hh : h ∈ F₁plus J S₁) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hS : SideOf (chainModel J.whole) σ h G) {pB : ℕ} {tB : ℝ}
    (hB : SideAttach (chainModel J.whole).W h pB tB)
    (hBL : off (chainModel J.whole).W.n ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) : ℕ) : ℝ) (pB + tB) <
      ((lL1 J + lL2 J : ℕ) : ℝ)) : h ∈ CandL J S₁ L := by
  have hC := corr_left J hP hT1 hS₁.2.1 hS₁.1
  have hg0 : (0 : ℝ) ≤ ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) : ℕ) : ℝ) := Nat.cast_nonneg _
  have hgn : ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) : ℕ) : ℝ) < (chainModel J.whole).W.n := by
    exact_mod_cast hC.hg
  obtain ⟨k0, k1⟩ := Corr.key_mem hB.1 hB.2.1 hB.2.2.1
  have hBpt : sidePt (chainModel J.whole).W pB tB ∈ h := hB.2.2.2.1
  rcases F₁plus_cases J hS₁.2.1 hh with ⟨c, hc, hhc⟩ | ⟨hv, -⟩ | ⟨ht, -⟩
  · rcases (off_nonneg k0 hgn).lt_or_eq with hpos | hzero
    · -- a proper position of the stretch, or the split vertex
      obtain ⟨hpd, hoff⟩ := hC.decomp hB.1 hB.2.1 hB.2.2.1
      set dB := dOf (chainModel J.whole).W.n (6 + tpos J.whole (J.m₁ + 2 * J.m₂)) pB with hdB
      rw [hoff] at hpos hBL
      have hdL : dB < lL1 J + lL2 J := by
        have : (dB : ℝ) < ((lL1 J + lL2 J : ℕ) : ℝ) := by linarith [hB.2.1]
        exact_mod_cast this
      rw [← hpd] at hB hBpt
      by_cases hsplit : tB = 0 ∧ dB = lL1 J
      · obtain ⟨rfl, hdr⟩ := hsplit
        rw [hdr] at hB hBpt hdL
        refine ⟨hh, Or.inr (Or.inr ?_)⟩
        rw [← sidePt_splitL J hP hT1 hS₁.2.1 hS₁.1 hdL]
        exact hBpt
      · have hsec : tB = 0 → dB ≠ 0 ∧ dB ≠ lL1 J := by
          intro ht0
          refine ⟨fun h0 => ?_, fun h1 => hsplit ⟨ht0, h1⟩⟩
          rw [h0, ht0] at hpos; simp at hpos
        obtain ⟨V', hV', hVs'⟩ := side_region_exists hC.hM₂ hC.hS hC.hSfin hc hσ
        obtain ⟨V₀, hV₀, hR⟩ := hlab
        have h1 : V₀ = L := hvalid.1 V₀ hV₀ hR
        have h2 : V₀ = V' := label_side_genL J hP hT1 hS₁ hF hdL hB.2.1 hB.2.2.1 hsec hh hc hhc hB
          hσ hG hV' hV₀ hS hVs' hR
        have hVV : V' = L := h2.symm.trans h1
        rw [hVV] at hVs'
        exact ⟨hh, Or.inl ⟨c, hc, hhc, touches_of_sideOfL J hS₁.2.1 hc hVs'⟩⟩
    · refine ⟨hh, Or.inr (Or.inl ?_)⟩
      rw [← sidePt_off_zeroL J hP hT1 hS₁.2.1 hS₁.1 hB.1 hB.2.1 hB.2.2.1 hzero.symm]
      exact hBpt
  · exact ⟨hh, Or.inr (Or.inl hv)⟩
  · exact ⟨hh, Or.inr (Or.inr ht)⟩

/-- **A labelled region has a label among the regions of `S₁`.** -/
theorem rlabel_regionL (hP : J.P.Simple) (hT1 : TopStrict J.left) {S₁ : Set (Set Point)}
    (hS₁ : S₁ ⊆ Merge.augChords J.left) (hS₁f : S₁.Finite) {G V : Set Point}
    (hR : LLabel J S₁ G V) : ∃ V' ∈ (chainModel J.left).regions S₁, LLabel J S₁ G V' := by
  have hC := corr_left J hP hT1 hS₁ hS₁f
  obtain ⟨d, hd, t, ht, hnc, hfG, -⟩ := hR
  set P₂ := (6 + tpos J.left J.m₁ + dq (lL1 J) (lδ J) d) % (chainModel J.left).W.n with hP₂
  have hP₂n : P₂ < (chainModel J.left).W.n := Nat.mod_lt _ hC.n₂_pos
  have hnc₂ : ¬ (chainModel J.left).IsCut S₁ ((P₂ : ℝ) + t) := by
    rintro ⟨c, hc, q, u, hA, hk⟩
    obtain ⟨rfl, rfl⟩ := sideKey_inj hA.2.1 hA.2.2.1 ht.1.le ht.2 hk.symm
    obtain ⟨e, he, -, -, heA⟩ := hC.transfer hd ht.1.le ht.2 (fun h => absurd h ht.1.ne') hc hA
    exact hnc ⟨e, he, _, _, heA, rfl⟩
  obtain ⟨V', hV', hf⟩ := hC.hM₂.exists_faces_of_not_cut hC.hS hC.hSfin hP₂n ht hnc₂
  exact ⟨V', hV', d, hd, t, ht, hnc, hfG, hf⟩

/-- **Detection of the next event** (the loop over the walk).  Let the sweep be at a non-cut
position `x₀` of the `C₂` part facing `G`, with a valid label `λ`, and let `K` be the next cut key
(no cut strictly between), at which no bracketL chord is attached (every chord at `K` has an
attachment inside the stretch) and some chord has an attachment strictly inside the stretch at
positive offset.  Then a candidate chord of `λ` is attached at `K`: the sweep's lazy test finds
the event. -/
theorem next_event_detectedL (hP : J.P.Simple) (hT1 : TopStrict J.left) {Q : Polygon}
    {S₁ : Set (Set Point)} (hS₁ : (chainModel J.left).ChordFamily Q S₁)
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
    {pB : ℕ} {tB : ℝ} (heB : SideAttach (chainModel J.whole).W e pB tB)
    (heKB : sidePt (chainModel J.whole).W pK tK ≠ sidePt (chainModel J.whole).W pB tB)
    (hB0 : 0 < off (chainModel J.whole).W.n ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) : ℕ) : ℝ) (pB + tB))
    (hBL : off (chainModel J.whole).W.n ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) : ℕ) : ℝ) (pB + tB) <
      ((lL1 J + lL2 J : ℕ) : ℝ))
    (hnobr : ∀ e' ∈ F₁plus J S₁, SideAttach (chainModel J.whole).W e' pK tK →
      ∃ (pb : ℕ) (tb : ℝ), SideAttach (chainModel J.whole).W e' pb tb ∧
        off (chainModel J.whole).W.n ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) : ℕ) : ℝ) (pb + tb) <
          ((lL1 J + lL2 J : ℕ) : ℝ)) :
    ∃ h ∈ CandL J S₁ L, SideAttach (chainModel J.whole).W h pK tK := by
  have hC := corr_left J hP hT1 hS₁.2.1 hS₁.1
  have hM := hC.hM
  have hFs : F₁plus J S₁ ⊆ (chainModel J.whole).Adm := hC.hF
  have hGM : GoodModel (chainModel J.whole) := Or.inl ⟨J.whole, hP, rfl⟩
  have hg0 : (0 : ℝ) ≤ ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) : ℕ) : ℝ) := Nat.cast_nonneg _
  have hgn : ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) : ℕ) : ℝ) < (chainModel J.whole).W.n := by
    exact_mod_cast hC.hg
  set o := off (chainModel J.whole).W.n ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) : ℕ) : ℝ) with hodef
  obtain ⟨kK0, kK1⟩ := Corr.key_mem hpK htK0 htK1
  -- a chord of `F₂⁺` attached at a cut key of the `C₂` part after `x₀` is attached at `K`
  have hatK : ∀ {h : Set Point} {pz : ℕ} {tz : ℝ}, h ∈ F₁plus J S₁ →
      SideAttach (chainModel J.whole).W h pz tz → o (p₀ + t₀) < o (pz + tz) →
      o (pz + tz) ≤ o (pK + tK) → SideAttach (chainModel J.whole).W h pK tK := by
    intro h pz tz hh hZ h1 h2
    obtain ⟨z0, z1⟩ := Corr.key_mem hZ.1 hZ.2.1 hZ.2.2.1
    rcases h2.lt_or_eq with h2 | h2
    · exact absurd ⟨h1, h2⟩ (hgap _ ⟨h, hh, pz, tz, hZ, rfl⟩ z0 z1)
    · have hk := off_inj hg0 hgn z0 z1 kK0 kK1 h2
      obtain ⟨rfl, rfl⟩ := sideKey_inj hZ.2.1 hZ.2.2.1 htK0 htK1 hk
      exact hZ
  by_cases hlab : ∃ V₀ ∈ (chainModel J.left).regions S₁, LLabel J S₁ G V₀
  · -- a labelled region: the chord at `K` on the side of `G`
    have hW := before_faces_of_gap hM hFs hF.1 hg0 hgn hG hp₀ ht₀ hnc₀ hfG₀ hpK htK0 htK1 hoK
      hgap
    by_cases htie : ∃ e' ∈ F₁plus J S₁, e' ≠ e ∧ SideAttach (chainModel J.whole).W e' pK tK
    · obtain ⟨e', he', hne, hA'⟩ := htie
      have hside : ∃ h ∈ F₁plus J S₁, SideAttach (chainModel J.whole).W h pK tK ∧
          ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ SideOf (chainModel J.whole) σ h G := by
        rcases hM.tie_pair hFs he he' (Ne.symm hne) heK hA' with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · obtain ⟨-, hhor, -⟩ := hM.tie_shape hFs he he' heK hA' h1 h2
          have hs := after_side_tie hGM hF he he' hne heK hA' h1 h2 hG
          rcases lt_or_gt_of_ne hhor with hdn | hup
          · exact ⟨e', he', hA', -1, Or.inr rfl, hs.2.1 hdn hW⟩
          · exact ⟨e, he, heK, 1, Or.inl rfl, hs.2.2.2 hup hW⟩
        · obtain ⟨-, hhor, -⟩ := hM.tie_shape hFs he' he hA' heK h2 h1
          have hs := after_side_tie hGM hF he' he (Ne.symm hne) hA' heK h2 h1 hG
          rcases lt_or_gt_of_ne hhor with hdn | hup
          · exact ⟨e, he, heK, -1, Or.inr rfl, hs.2.1 hdn hW⟩
          · exact ⟨e', he', hA', 1, Or.inl rfl, hs.2.2.2 hup hW⟩
      obtain ⟨h, hh, hhK, σ, hσ, hS⟩ := hside
      obtain ⟨pb, tb, hb, hbL⟩ := hnobr h hh hhK
      exact ⟨h, cand_of_sideL J hP hT1 hS₁ hF hG hL hvalid hlab hh hσ hS hb hbL, hhK⟩
    · push Not at htie
      have huniq : ∀ e' ∈ F₁plus J S₁, SideAttach (chainModel J.whole).W e' pK tK → e' = e := by
        intro e' he' hA'
        by_contra hne
        exact htie e' he' hne hA'
      have hS : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ SideOf (chainModel J.whole) σ e G := by
        rcases hM.attach_dir (hFs he) heK with hd | hd
        · exact ⟨1, Or.inl rfl, before_side hGM hF he heK huniq (Or.inl ⟨rfl, hd⟩) hG hW⟩
        · exact ⟨-1, Or.inr rfl, before_side hGM hF he heK huniq (Or.inr ⟨rfl, hd⟩) hG hW⟩
      obtain ⟨σ, hσ, hS⟩ := hS
      exact ⟨e, cand_of_sideL J hP hT1 hS₁ hF hG hL hvalid hlab he hσ hS heB hBL, heK⟩
  · -- an unlabelled region
    have hU : ∀ V, ¬ LLabel J S₁ G V := by
      intro V hR
      exact hlab (rlabel_regionL J hP hT1 hS₁.2.1 hS₁.1 hR)
    rcases (detect_validL J hP hT1 hS₁ hF hG hL hvalid hp₀ ht₀ hnc₀ hfG₀ ho₀).2 hU with
      ⟨ρ, -, hZ, hhZ, pz, tz, hZA, htrack, hzpos, hfinal⟩ | hT
    · have hnot : ¬ (o (pz + tz) = 0 ∨ o (pK + tK) < o (pz + tz)) := fun h =>
        hfinal e he pK tK pB tB heK heB heKB hoK h hBL hB0.ne'
      push Not at hnot
      obtain ⟨hz0, hzK⟩ := hnot
      rcases hzpos with h | ⟨-, hz⟩
      · exact absurd h hz0
      have hZK := hatK hhZ hZA hz hzK
      refine ⟨hZ, ⟨hhZ, ?_⟩, hZK⟩
      rcases htrack with ⟨c, hc, hZc, hVs⟩ | hsh
      · exact Or.inl ⟨c, hc, hZc, touches_of_sideOfL J hS₁.2.1 hc hVs⟩
      · exact Or.inr (Or.inl (hsh ▸ hZA.2.2.2.1))
    · obtain ⟨e₁, e₂, d, pb, pb', tb, tb', ρ, he₁, he₂, hne, hd0, hd, hA₁, hA₂, hB₁, hB₂, hBne₁,
        hBne₂, hout₁, hout₂, hρ, hS₂, hS₁', ht₁, ht₂⟩ := hT
      set W := (chainModel J.whole).W with hWdef
      set A := (6 + tpos J.whole (J.m₁ + 2 * J.m₂) + d) % W.n with hAdef
      obtain ⟨-, hy₁, -⟩ := hM.attach_seg (hFs he₁) hA₁ hB₁ (Ne.symm hBne₁)
      obtain ⟨-, hy₂, -⟩ := hM.attach_seg (hFs he₂) hA₂ hB₂ (Ne.symm hBne₂)
      have hx₁ : (sidePt W pb tb).1 ≠ (sidePt W A 0).1 :=
        fun h => hBne₁ (Geometry.point_ext h hy₁.symm)
      have hx₂ : (sidePt W pb' tb').1 ≠ (sidePt W A 0).1 :=
        fun h => hBne₂ (Geometry.point_ext h hy₂.symm)
      have hopp := tie_opposite hM hFs he₁ he₂ hne hA₁ hA₂ hB₁.2.2.2.1 hB₂.2.2.2.1 hx₁ hx₂
      obtain ⟨θ, hθ, hori⟩ := exists_sign hρ (sub_ne_zero.2 (Ne.symm hx₁))
      have hθρ : θ * ρ * (θ * ρ) = 1 := by
        rcases hθ with rfl | rfl <;> rcases hρ with rfl | rfl <;> norm_num
      have hori' : 0 < -θ * ρ * ((sidePt W A 0).1 - (sidePt W pb' tb').1) := by
        have e1 : -θ * ρ * ((sidePt W A 0).1 - (sidePt W pb' tb').1) =
            θ * ρ * ((sidePt W pb' tb').1 - (sidePt W A 0).1) := by ring
        rw [e1]
        have hprod : 0 < (θ * ρ * ((sidePt W A 0).1 - (sidePt W pb tb).1)) *
            (θ * ρ * ((sidePt W pb' tb').1 - (sidePt W A 0).1)) := by
          have e2 : (θ * ρ * ((sidePt W A 0).1 - (sidePt W pb tb).1)) *
              (θ * ρ * ((sidePt W pb' tb').1 - (sidePt W A 0).1)) =
              (θ * ρ * (θ * ρ)) * (-(((sidePt W pb tb).1 - (sidePt W A 0).1) *
                ((sidePt W pb' tb').1 - (sidePt W A 0).1))) := by ring
          rw [e2, hθρ, one_mul]
          linarith
        exact pos_of_mul_pos_right hprod hori.le
      have hAL : o ((A : ℝ) + 0) < ((lL1 J + lL2 J : ℕ) : ℝ) := by
        have hoA : o ((A : ℝ) + 0) = d + 0 := hC.off_M hd le_rfl zero_lt_one
        rw [hoA]
        have : (d : ℝ) + 1 ≤ ((lL1 J + lL2 J : ℕ) : ℝ) := by exact_mod_cast hd
        linarith
      -- the forward chord of the tie and its far attachment
      obtain ⟨ff, hff, pf, tf, hfF, htf, hfe, hclear⟩ : ∃ ff ∈ F₁plus J S₁, ∃ (pf : ℕ) (tf : ℝ),
          SideAttach W ff pf tf ∧ J.left.top ∈ ff ∧
          (o (pf + tf) = 0 ∨ (((lL1 J + lL2 J : ℕ) : ℝ) ≤ o (pf + tf) ∧
            o (p₀ + t₀) < o (pf + tf))) ∧
          ∀ e ∈ F₁plus J S₁, ∀ (pw : ℕ) (tw : ℝ) (pb : ℕ) (tb : ℝ),
            SideAttach W e pw tw → SideAttach W e pb tb → sidePt W pw tw ≠ sidePt W pb tb →
            o (p₀ + t₀) < o (pw + tw) → (o (pf + tf) = 0 ∨ o (pw + tw) < o (pf + tf)) →
            o (pb + tb) < ((lL1 J + lL2 J : ℕ) : ℝ) → o (pb + tb) ≠ 0 → False := by
        rcases hθ with rfl | rfl
        · obtain ⟨h1, h2⟩ := bracket_tieL J hP hT1 hS₁ hF hρ hG he₂ he₁ hne hAL hA₂ hA₁ hB₂ hB₁
            (Ne.symm hBne₂) (Ne.symm hBne₁) hS₁' hS₂ (by linarith) hori hout₂ hout₁ hp₀ ht₀ hnc₀
            hfG₀ ho₀
          exact ⟨e₁, he₁, pb, tb, hB₁, ht₁, h1, h2⟩
        · obtain ⟨h1, h2⟩ := bracket_tieL J hP hT1 hS₁ hF hρ hG he₁ he₂ (Ne.symm hne) hAL hA₁ hA₂
            hB₁ hB₂ (Ne.symm hBne₁) (Ne.symm hBne₂) hS₂ hS₁' hori (by linarith) hout₁ hout₂ hp₀
            ht₀ hnc₀ hfG₀ ho₀
          exact ⟨e₂, he₂, pb', tb', hB₂, ht₂, h1, h2⟩
      have hnot : ¬ (o (pf + tf) = 0 ∨ o (pK + tK) < o (pf + tf)) := fun h =>
        hclear e he pK tK pB tB heK heB heKB hoK h hBL hB0.ne'
      push Not at hnot
      obtain ⟨hz0, hzK⟩ := hnot
      rcases hfe with h | ⟨-, hz⟩
      · exact absurd h hz0
      exact ⟨ff, ⟨hff, Or.inr (Or.inr htf)⟩, hatK hff hfF hz hzK⟩


/-- **The label stays valid up to the next event**: every non-cut position between the sweep's
position and the next cut key faces the same region, so a valid label is valid there too (the
queries between two events are answered with the current label). -/
theorem valid_betweenL (hP : J.P.Simple) (hT1 : TopStrict J.left) {S₁ : Set (Set Point)}
    (hS₁ : S₁ ⊆ Merge.augChords J.left) (hS₁f : S₁.Finite) {G G' L : Set Point}
    (hG : G ∈ (chainModel J.whole).regions (F₁plus J S₁))
    (hG' : G' ∈ (chainModel J.whole).regions (F₁plus J S₁)) (hvalid : ValidL J S₁ G L)
    {p₀ p₁ : ℕ} {t₀ t₁ : ℝ} (hp₀ : p₀ < (chainModel J.whole).W.n)
    (hp₁ : p₁ < (chainModel J.whole).W.n) (ht₀ : t₀ ∈ Ioo (0 : ℝ) 1) (ht₁ : t₁ ∈ Ioo (0 : ℝ) 1)
    (hnc₀ : ¬ (chainModel J.whole).IsCut (F₁plus J S₁) (p₀ + t₀))
    (hnc₁ : ¬ (chainModel J.whole).IsCut (F₁plus J S₁) (p₁ + t₁))
    (hf₀ : (chainModel J.whole).Faces p₀ t₀ G) (hf₁ : (chainModel J.whole).Faces p₁ t₁ G')
    (hlt : off (chainModel J.whole).W.n ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) : ℕ) : ℝ) (p₀ + t₀) <
      off (chainModel J.whole).W.n ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) : ℕ) : ℝ) (p₁ + t₁))
    (hgap : ∀ x, (chainModel J.whole).IsCut (F₁plus J S₁) x → 0 ≤ x →
      x < (chainModel J.whole).W.n →
      ¬ (off (chainModel J.whole).W.n ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) : ℕ) : ℝ) (p₀ + t₀) <
          off (chainModel J.whole).W.n ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) : ℕ) : ℝ) x ∧
        off (chainModel J.whole).W.n ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) : ℕ) : ℝ) x <
          off (chainModel J.whole).W.n ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) : ℕ) : ℝ) (p₁ + t₁))) :
    ValidL J S₁ G' L := by
  have hC := corr_left J hP hT1 hS₁ hS₁f
  have hg0 : (0 : ℝ) ≤ ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) : ℕ) : ℝ) := Nat.cast_nonneg _
  have hgn : ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) : ℕ) : ℝ) < (chainModel J.whole).W.n := by
    exact_mod_cast hC.hg
  rw [← same_region_of_gap hC.hM hC.hF hC.hfin hg0 hgn hG hG' hp₀ hp₁ ht₀ ht₁ hnc₀ hnc₁ hf₀ hf₁
    hlt hgap]
  exact hvalid

/-- **Queries inside a bracketL** (strictly between the two attachments, on the `C₂` part, of a
chord of `F₂⁺` with both attachments there — the wall pieces, and chords from the end of the
stretch into the `C₂` part): the region has no label, so any label answers the query
(`answer_of_label`). -/
theorem label_free_in_bracketL (hP : J.P.Simple) (hT1 : TopStrict J.left) {S₁ : Set (Set Point)}
    (hS₁ : S₁ ⊆ Merge.augChords J.left) (hS₁f : S₁.Finite) {G : Set Point}
    (hG : G ∈ (chainModel J.whole).regions (F₁plus J S₁)) {e : Set Point}
    (he : e ∈ F₁plus J S₁) {pa pb : ℕ} {ta tb : ℝ}
    (hA : SideAttach (chainModel J.whole).W e pa ta) (hB : SideAttach (chainModel J.whole).W e pb tb)
    (hAB : sidePt (chainModel J.whole).W pa ta ≠ sidePt (chainModel J.whole).W pb tb)
    (hAo : ((lL1 J + lL2 J : ℕ) : ℝ) ≤
      off (chainModel J.whole).W.n ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) : ℕ) : ℝ) (pa + ta))
    (hBo : ((lL1 J + lL2 J : ℕ) : ℝ) ≤
      off (chainModel J.whole).W.n ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) : ℕ) : ℝ) (pb + tb))
    {px : ℕ} {tx : ℝ} (hpx : px < (chainModel J.whole).W.n) (htx : tx ∈ Ioo (0 : ℝ) 1)
    (hcx : ¬ (chainModel J.whole).IsCut (F₁plus J S₁) (px + tx))
    (hfx : (chainModel J.whole).Faces px tx G)
    (hbtw : Btw (off (chainModel J.whole).W.n ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) : ℕ) : ℝ) (pa + ta))
      (off (chainModel J.whole).W.n ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) : ℕ) : ℝ) (pb + tb))
      (off (chainModel J.whole).W.n ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) : ℕ) : ℝ) (px + tx)))
    (L : Set Point) : ∀ V ∈ (chainModel J.left).regions S₁, LLabel J S₁ G V → V = L :=
  fun V _ hR => absurd hR (no_label_of_bracketL J hP hT1 hS₁ hS₁f hG he hA hB hAB hAo hBo hpx htx
    hcx hfx hbtw V)

/-- **The next event is the first candidate** (the RAM's minimum over candidate attachments): at
the next cut key `K` after the sweep's position a candidate is attached
(`next_event_detectedL`), and no cut lies strictly between, so the minimum over the attachments
of the candidates after the position is `K`. -/
theorem first_candidateL {S₁ : Set (Set Point)} {x₀ oK : ℝ} (hgap : ∀ x, (chainModel J.whole).IsCut (F₁plus J S₁) x → 0 ≤ x →
      x < (chainModel J.whole).W.n →
      ¬ (off (chainModel J.whole).W.n ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) : ℕ) : ℝ) x₀ <
          off (chainModel J.whole).W.n ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) : ℕ) : ℝ) x ∧
        off (chainModel J.whole).W.n ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) : ℕ) : ℝ) x < oK))
    {h : Set Point} (hh : h ∈ F₁plus J S₁) {q : ℕ} {u : ℝ}
    (hq : SideAttach (chainModel J.whole).W h q u)
    (hlo : off (chainModel J.whole).W.n ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) : ℕ) : ℝ) x₀ <
      off (chainModel J.whole).W.n ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) : ℕ) : ℝ) (q + u)) :
    oK ≤ off (chainModel J.whole).W.n ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) : ℕ) : ℝ) (q + u) := by
  obtain ⟨k0, k1⟩ := Corr.key_mem hq.1 hq.2.1 hq.2.2.1
  by_contra hc
  push Not at hc
  exact hgap _ ⟨h, hh, q, u, hq, rfl⟩ k0 k1 ⟨hlo, hc⟩

end CandL

end Sweep

end

end Chazelle.Core
