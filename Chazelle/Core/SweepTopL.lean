module

public import Chazelle.Core.SweepBracketL
public import Chazelle.Core.SweepTop

/-!
# The sweep (WP-D), mirror part 10: labels from faced sides (left side)

Mirror (sweep with `i = 1`, generated from `SweepTop.lean` by exchanging the roles of `C₁` and `C₂`).
-/

namespace Chazelle.Core

@[expose] public section

open Set Filter Topology Metric
open Chazelle.Chain (SideAttach sideInArc sidePt sideLeft sideKey_inj)
open Chazelle.Jordan (offset)
open Chazelle.Geometry (lerp)
open WalkEmbed

namespace Sweep

section Top

variable (J : Merge.Junction)

/-- **`LLabel` from the positions just before a vertex position of the stretch** (offset
`1 ≤ d ≤ lL1 + lL2`): the corresponding positions of the walk of `C₁` are those just before the
position following the counterpart of `d - 1`.  This covers the split vertex (`d = lL1`, case G)
and the end of the stretch (`d = lL1 + lL2`). -/
theorem rlabel_before0L (hP : J.P.Simple) (hT1 : TopStrict J.left) {S₁ : Set (Set Point)}
    (hS₁ : S₁ ⊆ Merge.augChords J.left) (hS₁f : S₁.Finite) {d : ℕ} (hd1 : 1 ≤ d)
    (hd : d ≤ lL1 J + lL2 J) {G V : Set Point}
    (hW : BeforeFaces (chainModel J.whole)
      ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) + d) % (chainModel J.whole).W.n) 0 G)
    (hW₂ : BeforeFaces (chainModel J.left)
      ((6 + tpos J.left J.m₁ + (dq (lL1 J) (lδ J) (d - 1) + 1)) % (chainModel J.left).W.n) 0 V) :
    LLabel J S₁ G V := by
  have hC := corr_left J hP hT1 hS₁ hS₁f
  obtain ⟨δ, hδ, -, h1b⟩ := hW
  obtain ⟨δ₂, hδ₂, -, h2b⟩ := hW₂
  have hn0 : 0 < (chainModel J.whole).W.n := hC.n_pos
  have hn₂ : 0 < (chainModel J.left).W.n := hC.n₂_pos
  set P := (6 + tpos J.whole (J.m₁ + 2 * J.m₂) + d) % (chainModel J.whole).W.n with hPdef
  set P' := (P + (chainModel J.whole).W.n - 1) % (chainModel J.whole).W.n with hP'def
  have hPm : (6 + tpos J.whole (J.m₁ + 2 * J.m₂) + (d - 1)) % (chainModel J.whole).W.n = P' := by
    rw [hP'def, hPdef, mod_pred_mod hn0 _ hd1]
  have hPm₂ : (6 + tpos J.left J.m₁ + dq (lL1 J) (lδ J) (d - 1)) % (chainModel J.left).W.n =
      ((6 + tpos J.left J.m₁ + (dq (lL1 J) (lδ J) (d - 1) + 1)) % (chainModel J.left).W.n +
        (chainModel J.left).W.n - 1) % (chainModel J.left).W.n := by
    rw [mod_pred_mod hn₂ _ (by omega)]
    rfl
  obtain ⟨s, hnc, hs⟩ := ((eventually_not_cut_before hC.hM hC.hF hC.hfin
    (((P' : ℕ) : ℝ) + 1)).and
    (Ioo_mem_nhdsGT (show (0 : ℝ) < min (min δ δ₂) 1 from
      lt_min (lt_min hδ hδ₂) one_pos))).exists
  have hs1 : s < δ := lt_of_lt_of_le hs.2 ((min_le_left _ _).trans (min_le_left _ _))
  have hs2 : s < δ₂ := lt_of_lt_of_le hs.2 ((min_le_left _ _).trans (min_le_right _ _))
  have hs3 : s < 1 := lt_of_lt_of_le hs.2 (min_le_right _ _)
  refine ⟨d - 1, by omega, 1 - s, ⟨by linarith, by linarith [hs.1]⟩, ?_, ?_, ?_⟩
  · rw [hPm, show ((P' : ℕ) : ℝ) + (1 - s) = ((P' : ℕ) : ℝ) + 1 - s by ring]; exact hnc
  · rw [hPm]; exact h1b rfl s hs.1 hs1
  · rw [hPm₂]; exact h2b rfl s hs.1 hs2

/-- **The label of a faced side.**  If the region `G` is the faced side `ρ` of a chord going in
direction `dir` at a position of the right stretch, its label is the region of `S₁` faced on the
same side of the corresponding position of the walk of `C₁` (just after it if `ρ · dir = -1`,
just before it if `ρ · dir = 1`; at a vertex position, just before the position following the
counterpart of the predecessor). -/
theorem rlabel_of_facedL (hP : J.P.Simple) (hT1 : TopStrict J.left) {S₁ : Set (Set Point)}
    (hS₁ : S₁ ⊆ Merge.augChords J.left) (hS₁f : S₁.Finite) {d : ℕ}
    (hd : d < lL1 J + lL2 J) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) {ρ dir : ℝ} {G : Set Point}
    (hfac : FacedSide (chainModel J.whole)
      ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) + d) % (chainModel J.whole).W.n) t ρ dir G) :
    (ρ * dir = -1 → ∀ V, AfterFaces (chainModel J.left)
      ((6 + tpos J.left J.m₁ + dq (lL1 J) (lδ J) d) % (chainModel J.left).W.n) t V →
        LLabel J S₁ G V) ∧
    (ρ * dir = 1 → ∀ V,
      (0 < t → BeforeFaces (chainModel J.left)
        ((6 + tpos J.left J.m₁ + dq (lL1 J) (lδ J) d) % (chainModel J.left).W.n) t V →
          LLabel J S₁ G V) ∧
      (t = 0 → 1 ≤ d → BeforeFaces (chainModel J.left)
        ((6 + tpos J.left J.m₁ + (dq (lL1 J) (lδ J) (d - 1) + 1)) % (chainModel J.left).W.n) 0 V →
          LLabel J S₁ G V)) := by
  refine ⟨fun h V hV => rlabel_afterL J hP hT1 hS₁ hS₁f hd ht0 ht1 (hfac.1 h) hV,
    fun h V => ⟨fun htp hV => ?_, fun ht hd1 hV => ?_⟩⟩
  · exact rlabel_beforeL J hP hT1 hS₁ hS₁f hd ht0 ht1 (fun h0 => absurd h0 htp.ne') (hfac.2 h) hV
  · subst ht
    exact rlabel_before0L J hP hT1 hS₁ hS₁f hd1 hd.le (hfac.2 h) hV

/-- **The label of the faced side of a uniquely attached chord** (the top chords at a regular
position of the top of `C₁`, the shared chords at the base of the stretch, and every other
uniquely attached chord of `F₂⁺`). -/
theorem label_facedL (hP : J.P.Simple) {Q : Polygon} {S₁ : Set (Set Point)}
    (hF : (chainModel J.whole).ChordFamily Q (F₁plus J S₁)) {e : Set Point}
    (he : e ∈ F₁plus J S₁) {d : ℕ} {t : ℝ}
    (heA : SideAttach (chainModel J.whole).W e
      ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) + d) % (chainModel J.whole).W.n) t)
    (huniq : ∀ e' ∈ F₁plus J S₁, SideAttach (chainModel J.whole).W e'
      ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) + d) % (chainModel J.whole).W.n) t → e' = e)
    {ρ : ℝ} (hρ : ρ = 1 ∨ ρ = -1) {G : Set Point}
    (hG : G ∈ (chainModel J.whole).regions (F₁plus J S₁))
    (hS : SideOf (chainModel J.whole) ρ e G) {dir : ℝ}
    (hdir : (dir = 1 ∧ ∀ z ∈ e, (sidePt (chainModel J.whole).W
        ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) + d) % (chainModel J.whole).W.n) t).1 ≤ z.1) ∨
      (dir = -1 ∧ ∀ z ∈ e, z.1 ≤ (sidePt (chainModel J.whole).W
        ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) + d) % (chainModel J.whole).W.n) t).1)) :
    FacedSide (chainModel J.whole)
      ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) + d) % (chainModel J.whole).W.n) t ρ dir G := by
  have hGM : GoodModel (chainModel J.whole) := Or.inl ⟨J.whole, hP, rfl⟩
  exact (faced_or_middle hGM hF he heA hρ hG hS hdir).1 huniq

/-- **The faced side at a tie**: at a tie whose leaving walk edge goes down (up), the regions
below (above) the two chords are faced. -/
theorem label_faced_tieL (hP : J.P.Simple) {Q : Polygon} {S₁ : Set (Set Point)}
    (hF : (chainModel J.whole).ChordFamily Q (F₁plus J S₁)) {e e' : Set Point}
    (he : e ∈ F₁plus J S₁) (he' : e' ∈ F₁plus J S₁) (hne : e' ≠ e) {p : ℕ} {t : ℝ}
    (heA : SideAttach (chainModel J.whole).W e p t)
    (heA' : SideAttach (chainModel J.whole).W e' p t) {ρ : ℝ} (hρ : ρ = 1 ∨ ρ = -1)
    {G : Set Point} (hG : G ∈ (chainModel J.whole).regions (F₁plus J S₁))
    (hS : SideOf (chainModel J.whole) ρ e G) {dir : ℝ}
    (hdir : (dir = 1 ∧ ∀ z ∈ e, (sidePt (chainModel J.whole).W p t).1 ≤ z.1) ∨
      (dir = -1 ∧ ∀ z ∈ e, z.1 ≤ (sidePt (chainModel J.whole).W p t).1)) :
    t = 0 ∧ (((chainModel J.whole).wb p).2 < ((chainModel J.whole).wa p).2 → ρ = -1 →
        FacedSide (chainModel J.whole) p t ρ dir G) ∧
      (((chainModel J.whole).wa p).2 < ((chainModel J.whole).wb p).2 → ρ = 1 →
        FacedSide (chainModel J.whole) p t ρ dir G) ∧
      (((chainModel J.whole).wb p).2 < ((chainModel J.whole).wa p).2 → ρ = 1 →
        SideOf (chainModel J.whole) ρ e' G) ∧
      (((chainModel J.whole).wa p).2 < ((chainModel J.whole).wb p).2 → ρ = -1 →
        SideOf (chainModel J.whole) ρ e' G) := by
  have hGM : GoodModel (chainModel J.whole) := Or.inl ⟨J.whole, hP, rfl⟩
  obtain ⟨ht, -, hdn, hup⟩ := (faced_or_middle hGM hF he heA hρ hG hS hdir).2 e' he' hne heA'
  exact ⟨ht, fun h1 h2 => (hdn h1).2 h2, fun h1 h2 => (hup h1).2 h2, fun h1 h2 => (hdn h1).1 h2,
    fun h1 h2 => (hup h1).1 h2⟩

/-- **The middle region of a tie leaving the stretch has no label.**  Let two distinct chords of
`F₂⁺` be attached at a vertex position inside the right stretch (not its base), with far
attachments off the stretch, and let `G` be on the same side `ρ` of both.  Then `G` has no
label. -/
theorem tie_unlabelledL (hP : J.P.Simple) (hT1 : TopStrict J.left) {Q : Polygon}
    {S₁ : Set (Set Point)} (hS₁ : (chainModel J.left).ChordFamily Q S₁)
    (_hF : (chainModel J.whole).ChordFamily Q (F₁plus J S₁)) {e e' : Set Point}
    (he : e ∈ F₁plus J S₁) (he' : e' ∈ F₁plus J S₁) (hne : e' ≠ e) {d : ℕ}
    (hd0 : d ≠ 0) (hd : d < lL1 J + lL2 J)
    (heA : SideAttach (chainModel J.whole).W e
      ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) + d) % (chainModel J.whole).W.n) 0)
    (heA' : SideAttach (chainModel J.whole).W e'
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
    (hS : SideOf (chainModel J.whole) ρ e G) (hS' : SideOf (chainModel J.whole) ρ e' G) :
    ∀ V, ¬ LLabel J S₁ G V := by
  rintro V ⟨d'', hd'', t'', ht'', hnc, hfG, -⟩
  have hC := corr_left J hP hT1 hS₁.2.1 hS₁.1
  have hM := hC.hM
  have hFs : F₁plus J S₁ ⊆ (chainModel J.whole).Adm := hC.hF
  set W := (chainModel J.whole).W with hWdef
  set g := 6 + tpos J.whole (J.m₁ + 2 * J.m₂) with hgdef
  set A := (g + d) % W.n with hAdef
  have hg0 : (0 : ℝ) ≤ (g : ℝ) := Nat.cast_nonneg _
  have hgn : (g : ℝ) < W.n := by exact_mod_cast hC.hg
  obtain ⟨-, hy, -⟩ := hM.attach_seg (hFs he) heA hB (Ne.symm hBne)
  obtain ⟨-, hy', -⟩ := hM.attach_seg (hFs he') heA' hB' (Ne.symm hBne')
  have h1 : (sidePt W pb tb).1 ≠ (sidePt W A 0).1 :=
    fun h => hBne (Geometry.point_ext h hy.symm)
  have h1' : (sidePt W pb' tb').1 ≠ (sidePt W A 0).1 :=
    fun h => hBne' (Geometry.point_ext h hy'.symm)
  have hopp := tie_opposite hM hFs he he' hne heA heA' hB.2.2.2.1 hB'.2.2.2.1 h1 h1'
  obtain ⟨θ, hθ, hori⟩ := exists_sign hρ (sub_ne_zero.2 (Ne.symm h1))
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
  have hθ' : -θ = 1 ∨ -θ = -1 := by rcases hθ with rfl | rfl <;> norm_num
  have hoA := hC.off_M hd (t := 0) le_rfl zero_lt_one
  have hA0 : 0 < off W.n (g : ℝ) ((A : ℝ) + 0) := by
    rw [hoA]
    have : (1 : ℝ) ≤ d := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hd0
    linarith
  have hAL : off W.n (g : ℝ) ((A : ℝ) + 0) < ((lL1 J + lL2 J : ℕ) : ℝ) := by
    rw [hoA]
    have : (d : ℝ) + 1 ≤ ((lL1 J + lL2 J : ℕ) : ℝ) := by exact_mod_cast hd
    linarith
  have hpre : ∀ {q : ℕ} {s : ℝ}, ¬ (0 < off W.n (g : ℝ) (q + s) ∧
      off W.n (g : ℝ) (q + s) < ((lL1 J + lL2 J : ℕ) : ℝ)) →
      ((lL1 J + lL2 J : ℕ) : ℝ) ≤ off W.n (g : ℝ) (q + s) ∨ off W.n (g : ℝ) (q + s) ≤ 0 := by
    intro q s h
    by_contra hc
    push Not at hc
    exact h ⟨hc.2, hc.1⟩
  have hb1 := chord_bound hM hFs he heA hB (Ne.symm hBne) hρ hG hS hθ hori hg0 hgn hA0 hAL
    (fun _ _ _ _ _ _ _ _ => Or.inr (hpre hout))
  have hb2 := chord_bound hM hFs he' heA' hB' (Ne.symm hBne') hρ hG hS' hθ' hori' hg0 hgn hA0
    hAL (fun _ _ _ _ _ _ _ _ => Or.inr (hpre hout'))
  have ho := hC.off_M hd'' ht''.1.le ht''.2
  have hpos : 0 < off W.n (g : ℝ) ((((g + d'') % W.n : ℕ) : ℝ) + t'') := by
    rw [ho]; have : (0 : ℝ) ≤ d'' := Nat.cast_nonneg _; linarith [ht''.1]
  have hlt : off W.n (g : ℝ) ((((g + d'') % W.n : ℕ) : ℝ) + t'') <
      ((lL1 J + lL2 J : ℕ) : ℝ) := by
    rw [ho]; have : (d'' : ℝ) + 1 ≤ ((lL1 J + lL2 J : ℕ) : ℝ) := by exact_mod_cast hd''
    linarith [ht''.2]
  have x1 := hb1 _ t'' (Nat.mod_lt _ hC.n_pos) ht'' hnc hfG hpos hlt
  have x2 := hb2 _ t'' (Nat.mod_lt _ hC.n_pos) ht'' hnc hfG hpos hlt
  linarith

/-- **In case G the chords at the split vertex leave the stretch**: the far attachment of a chord
of `F₂⁺` attached at the split vertex (the top of `C₁`) is off the right stretch. -/
theorem far_out_splitL (hP : J.P.Simple) (hT1 : TopStrict J.left) {S₁ : Set (Set Point)}
    (hS₁ : S₁ ⊆ Merge.augChords J.left) (hS₁f : S₁.Finite) (hδ : 0 < lδ J) {e : Set Point}
    (he : e ∈ F₁plus J S₁)
    (heA : SideAttach (chainModel J.whole).W e
      ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) + lL1 J) % (chainModel J.whole).W.n) 0)
    {pb : ℕ} {tb : ℝ} (hB : SideAttach (chainModel J.whole).W e pb tb)
    (hBne : sidePt (chainModel J.whole).W pb tb ≠ sidePt (chainModel J.whole).W
      ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) + lL1 J) % (chainModel J.whole).W.n) 0) :
    ¬ (0 < off (chainModel J.whole).W.n ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) : ℕ) : ℝ) (pb + tb) ∧
      off (chainModel J.whole).W.n ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) : ℕ) : ℝ) (pb + tb) <
        ((lL1 J + lL2 J : ℕ) : ℝ)) := by
  rintro ⟨h0, hL⟩
  have hC := corr_left J hP hT1 hS₁ hS₁f
  obtain ⟨hpb, hoff⟩ := hC.decomp hB.1 hB.2.1 hB.2.2.1
  set d' := dOf (chainModel J.whole).W.n (6 + tpos J.whole (J.m₁ + 2 * J.m₂)) pb with hd'def
  rw [hoff] at hL
  have hd' : d' < lL1 J + lL2 J := by
    have : (d' : ℝ) < ((lL1 J + lL2 J : ℕ) : ℝ) := by linarith [hB.2.1]
    exact_mod_cast this
  have hmem := pt_mem_left_set J hP hT1 hS₁ hS₁f hδ hd' hB.2.1 hB.2.2.1
  rw [hpb] at hmem
  have htop : sidePt (chainModel J.whole).W
      ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) + lL1 J) % (chainModel J.whole).W.n) 0 = J.left.top := by
    rw [Chazelle.Chain.sidePt_zero]
    have := hC.A2 0 (Nat.zero_le _)
    rw [add_zero, add_zero] at this
    rw [this, show 6 + tpos J.left J.m₁ + lL1 J + lδ J = 6 + tpos J.left J.m₁ + (lL1 J + lδ J) by
      ring]
    exact left_split_top J hδ
  obtain ⟨-, hy, -⟩ := hC.hM.attach_seg (hC.hF he) heA hB (Ne.symm hBne)
  rw [htop] at hy hBne
  exact hBne (hT1 _ hmem hy.symm)


/-- **The initial label** (no chord at the end of the stretch): the region faced just after the
end of the right stretch (the start of the `C₂` part, at the copy of the shared vertex) has as
label the region of `S₁` faced just before the end of the corresponding stretch of the walk of
`C₁`. -/
theorem initial_labelL (hP : J.P.Simple) (hT1 : TopStrict J.left) {S₁ : Set (Set Point)}
    (hS₁ : S₁ ⊆ Merge.augChords J.left) (hS₁f : S₁.Finite) (hL1 : 1 ≤ lL1 J + lL2 J)
    (hnc : ¬ (chainModel J.whole).IsCut (F₁plus J S₁)
      ((((6 + tpos J.whole (J.m₁ + 2 * J.m₂) + (lL1 J + lL2 J)) % (chainModel J.whole).W.n : ℕ) : ℝ) + 0))
    {G V : Set Point} (hG : G ∈ (chainModel J.whole).regions (F₁plus J S₁))
    (hW : AfterFaces (chainModel J.whole)
      ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) + (lL1 J + lL2 J)) % (chainModel J.whole).W.n) 0 G)
    (hW₂ : BeforeFaces (chainModel J.left)
      ((6 + tpos J.left J.m₁ + (dq (lL1 J) (lδ J) (lL1 J + lL2 J - 1) + 1)) %
        (chainModel J.left).W.n) 0 V) :
    LLabel J S₁ G V := by
  have hC := corr_left J hP hT1 hS₁ hS₁f
  set K := (6 + tpos J.whole (J.m₁ + 2 * J.m₂) + (lL1 J + lL2 J)) % (chainModel J.whole).W.n with hKdef
  have hK : K < (chainModel J.whole).W.n := Nat.mod_lt _ hC.n_pos
  obtain ⟨ε, hε, hε1, hacross⟩ := faces_across hC.hM hC.hF hC.hfin hK hnc
  obtain ⟨δ, hδ, hfac⟩ := hW
  set s₀ := min (ε / 2) (δ / 2) with hs₀
  have hs₀0 : 0 < s₀ := lt_min (by linarith) (by linarith)
  have hs₀ε : s₀ < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hs₀δ : s₀ < δ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hfG : (chainModel J.whole).Faces K (0 + s₀) G := hfac s₀ hs₀0 hs₀δ (by linarith)
  rw [zero_add] at hfG
  refine rlabel_before0L J hP hT1 hS₁ hS₁f hL1 le_rfl ⟨ε, hε, fun h => absurd h (lt_irrefl 0),
    fun _ s hs0 hs1 => ?_⟩ hW₂
  obtain ⟨-, hcB, heq⟩ := hacross s₀ s hs₀0 hs₀ε hs0 hs1
  obtain ⟨U', hU', hfU'⟩ := hC.hM.exists_faces_of_not_cut hC.hF hC.hfin
    (Nat.mod_lt _ hC.n_pos) ⟨by linarith, by linarith⟩ hcB
  rw [heq G U' hG hU' hfG hfU']
  exact hfU'

/-! ## Detection -/

/-- **A virtual label** of a region `G` of `F₂⁺`: a region `V` of `S₁` on the side `ρ` of a chord
`c ∈ S₁` containing a chord of `F₂⁺` attached at a position of the right stretch (not the base or
the split vertex) with `G` on its side `ρ`.  This is what the sweep's label is after an event on
such a chord. -/
def VLabelL (S₁ : Set (Set Point)) (G V : Set Point) : Prop :=
  ∃ (e c : Set Point) (ρ : ℝ) (d : ℕ) (t : ℝ), e ∈ F₁plus J S₁ ∧ c ∈ S₁ ∧ e ⊆ c ∧
    (ρ = 1 ∨ ρ = -1) ∧ d < lL1 J + lL2 J ∧ 0 ≤ t ∧ t < 1 ∧ (t = 0 → d ≠ 0 ∧ d ≠ lL1 J) ∧
    SideAttach (chainModel J.whole).W e
      ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) + d) % (chainModel J.whole).W.n) t ∧
    SideOf (chainModel J.whole) ρ e G ∧ SideOf (chainModel J.left) ρ c V

/-- **A virtual label is the label** whenever the region has one (lemma (E)). -/
theorem label_of_vlabelL (hP : J.P.Simple) (hT1 : TopStrict J.left) {Q : Polygon}
    {S₁ : Set (Set Point)} (hS₁ : (chainModel J.left).ChordFamily Q S₁)
    (hF : (chainModel J.whole).ChordFamily Q (F₁plus J S₁)) {G V V' : Set Point}
    (hG : G ∈ (chainModel J.whole).regions (F₁plus J S₁))
    (hV : V ∈ (chainModel J.left).regions S₁) (hV' : V' ∈ (chainModel J.left).regions S₁)
    (hVL : VLabelL J S₁ G V) (hL : LLabel J S₁ G V') : V' = V := by
  obtain ⟨e, c, ρ, d, t, he, hc, hec, hρ, hd, ht0, ht1, hsec, heA, hGs, hVs⟩ := hVL
  exact label_side_genL J hP hT1 hS₁ hF hd ht0 ht1 hsec he hc hec heA hρ hG hV hV' hGs hVs hL

/-- A region on a side of a chord of `S₁` touches it: the chord is an exit chord of the
region. -/
theorem touches_of_sideOfL {S₁ : Set (Set Point)} (hS₁ : S₁ ⊆ Merge.augChords J.left)
    {c V : Set Point} (hc : c ∈ S₁) {ρ : ℝ} (hVs : SideOf (chainModel J.left) ρ c V) :
    Chazelle.Chain.TouchesIn (chainModel J.left).D c V := by
  obtain ⟨y, a, b, hH, -, hcdef, -, -⟩ := Merge.augChords_spec (hS₁ hc)
  have hab := hH.lt
  have hz : (((a + b) / 2, y) : Point) ∈ c := by
    rw [hcdef]; exact ⟨rfl, by simp only; linarith, by simp only; linarith⟩
  have hzD : (((a + b) / 2, y) : Point) ∈ (chainModel J.left).D :=
    hH.open_mem _ (by linarith) (by linarith)
  exact touches_of_side hz hzD (hVs _ hz hzD)

/-- **Detection in a labelled region.**  Let `V` be a virtual label of a region `G` that has a
label, and let `h ⊆ c' ∈ S₁` be a chord of `F₂⁺` attached at a position of the right stretch (not
the base or the split vertex) with `G` on its side `ρ'`.  Then `V` is on the side `ρ'` of `c'`,
so `c'` is an exit chord of `V`: the sweep finds the attachments of `h` among the pieces of the
exit chords of its label. -/
theorem detect_labelledL (hP : J.P.Simple) (hT1 : TopStrict J.left) {Q : Polygon}
    {S₁ : Set (Set Point)} (hS₁ : (chainModel J.left).ChordFamily Q S₁)
    (hF : (chainModel J.whole).ChordFamily Q (F₁plus J S₁)) {G V V₀ : Set Point}
    (hG : G ∈ (chainModel J.whole).regions (F₁plus J S₁))
    (hV : V ∈ (chainModel J.left).regions S₁) (hV₀ : V₀ ∈ (chainModel J.left).regions S₁)
    (hVL : VLabelL J S₁ G V) (hL : LLabel J S₁ G V₀) {h c' V' : Set Point} {ρ' : ℝ}
    (hρ' : ρ' = 1 ∨ ρ' = -1) (hh : h ∈ F₁plus J S₁) (hc' : c' ∈ S₁) (hhc : h ⊆ c')
    {d : ℕ} (hd : d < lL1 J + lL2 J) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1)
    (hsec : t = 0 → d ≠ 0 ∧ d ≠ lL1 J)
    (hhA : SideAttach (chainModel J.whole).W h
      ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) + d) % (chainModel J.whole).W.n) t)
    (hGs : SideOf (chainModel J.whole) ρ' h G) (hV' : V' ∈ (chainModel J.left).regions S₁)
    (hVs : SideOf (chainModel J.left) ρ' c' V') :
    V' = V ∧ Chazelle.Chain.TouchesIn (chainModel J.left).D c' V := by
  have h1 := label_of_vlabelL J hP hT1 hS₁ hF hG hV hV₀ hVL hL
  have h2 := label_side_genL J hP hT1 hS₁ hF hd ht0 ht1 hsec hh hc' hhc hhA hρ' hG hV' hV₀ hGs
    hVs hL
  have hVV : V' = V := h2.symm.trans h1
  refine ⟨hVV, ?_⟩
  rw [← hVV]
  exact touches_of_sideOfL J hS₁.2.1 hc' hVs

/-- **Detection in an unlabelled region** (the bracketL lemma in terms of virtual labels): for a
region without a label with a virtual label `V`, and a non-cut position of the `C₂` part facing
it, the next chord of `F₂⁺` with an attachment inside the right stretch is a chord in a chord of
`S₁` with `V` on the side of the region, or ends at the shared vertex. -/
theorem detect_unlabelledL (hP : J.P.Simple) (hT1 : TopStrict J.left) {Q : Polygon}
    {S₁ : Set (Set Point)} (hS₁ : (chainModel J.left).ChordFamily Q S₁)
    (hF : (chainModel J.whole).ChordFamily Q (F₁plus J S₁)) {G V : Set Point}
    (hG : G ∈ (chainModel J.whole).regions (F₁plus J S₁))
    (hV : V ∈ (chainModel J.left).regions S₁) (hU : ∀ V', ¬ LLabel J S₁ G V')
    (hVL : VLabelL J S₁ G V) {p₀ : ℕ} {t₀ : ℝ} (hp₀ : p₀ < (chainModel J.whole).W.n)
    (ht₀ : t₀ ∈ Ioo (0 : ℝ) 1) (hnc₀ : ¬ (chainModel J.whole).IsCut (F₁plus J S₁) (p₀ + t₀))
    (hfG₀ : (chainModel J.whole).Faces p₀ t₀ G)
    (ho₀ : ((lL1 J + lL2 J : ℕ) : ℝ) <
      off (chainModel J.whole).W.n ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) : ℕ) : ℝ) (p₀ + t₀)) :
    ∃ ρ : ℝ, (ρ = 1 ∨ ρ = -1) ∧ BracketConclL J S₁ ρ V
      (off (chainModel J.whole).W.n ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) : ℕ) : ℝ) (p₀ + t₀)) := by
  obtain ⟨e, c, ρ, d, t, he, hc, hec, hρ, hd, ht0, ht1, hsec, heA, hGs, hVs⟩ := hVL
  exact ⟨ρ, hρ, bracketL J hP hT1 hS₁ hF hρ hG hV hU he hc hec hd ht0 ht1 hsec heA hGs hVs hp₀ ht₀
    hnc₀ hfG₀ ho₀⟩

/-- **The bracketL of a tie leaving the stretch** (the two top chords at the split vertex in
case G): for a tie at a position inside the right stretch whose two chords have their far
attachments off the stretch, with `G` on the same side of both (`fb` oriented by `-1`, `ff` by
`1`), and a non-cut position of the `C₂` part facing `G`: the far attachment of `ff` is after
that position (or at offset `0`), and no chord of `F₂⁺` with an attachment inside the stretch
(not at offset `0`) is attached between them. -/
theorem bracket_tieL (hP : J.P.Simple) (hT1 : TopStrict J.left) {Q : Polygon}
    {S₁ : Set (Set Point)} (hS₁ : (chainModel J.left).ChordFamily Q S₁)
    (hF : (chainModel J.whole).ChordFamily Q (F₁plus J S₁)) {ρ : ℝ} (hρ : ρ = 1 ∨ ρ = -1)
    {G : Set Point} (hG : G ∈ (chainModel J.whole).regions (F₁plus J S₁))
    {fb ff : Set Point} (hfb : fb ∈ F₁plus J S₁) (hff : ff ∈ F₁plus J S₁) (hbf : fb ≠ ff)
    {pa : ℕ}
    (hAL : off (chainModel J.whole).W.n ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) : ℕ) : ℝ) (pa + 0) <
      ((lL1 J + lL2 J : ℕ) : ℝ))
    (hbA : SideAttach (chainModel J.whole).W fb pa 0)
    (hfA : SideAttach (chainModel J.whole).W ff pa 0) {pbb pff : ℕ} {tbb tff : ℝ}
    (hbB : SideAttach (chainModel J.whole).W fb pbb tbb)
    (hfF : SideAttach (chainModel J.whole).W ff pff tff)
    (hbne : sidePt (chainModel J.whole).W pa 0 ≠ sidePt (chainModel J.whole).W pbb tbb)
    (hfne : sidePt (chainModel J.whole).W pa 0 ≠ sidePt (chainModel J.whole).W pff tff)
    (hbS : SideOf (chainModel J.whole) ρ fb G) (hfS : SideOf (chainModel J.whole) ρ ff G)
    (hbo : 0 < -1 * ρ * ((sidePt (chainModel J.whole).W pa 0).1 -
      (sidePt (chainModel J.whole).W pbb tbb).1))
    (hfo : 0 < 1 * ρ * ((sidePt (chainModel J.whole).W pa 0).1 -
      (sidePt (chainModel J.whole).W pff tff).1))
    (hbout : ¬ (0 < off (chainModel J.whole).W.n ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) : ℕ) : ℝ) (pbb + tbb) ∧
      off (chainModel J.whole).W.n ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) : ℕ) : ℝ) (pbb + tbb) <
        ((lL1 J + lL2 J : ℕ) : ℝ)))
    (hfout : ¬ (0 < off (chainModel J.whole).W.n ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) : ℕ) : ℝ) (pff + tff) ∧
      off (chainModel J.whole).W.n ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) : ℕ) : ℝ) (pff + tff) <
        ((lL1 J + lL2 J : ℕ) : ℝ)))
    {p₀ : ℕ} {t₀ : ℝ} (hp₀ : p₀ < (chainModel J.whole).W.n) (ht₀ : t₀ ∈ Ioo (0 : ℝ) 1)
    (hnc₀ : ¬ (chainModel J.whole).IsCut (F₁plus J S₁) (p₀ + t₀))
    (hfG₀ : (chainModel J.whole).Faces p₀ t₀ G)
    (ho₀ : ((lL1 J + lL2 J : ℕ) : ℝ) <
      off (chainModel J.whole).W.n ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) : ℕ) : ℝ) (p₀ + t₀)) :
    (off (chainModel J.whole).W.n ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) : ℕ) : ℝ) (pff + tff) = 0 ∨
      (((lL1 J + lL2 J : ℕ) : ℝ) ≤
          off (chainModel J.whole).W.n ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) : ℕ) : ℝ) (pff + tff) ∧
        off (chainModel J.whole).W.n ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) : ℕ) : ℝ) (p₀ + t₀) <
          off (chainModel J.whole).W.n ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) : ℕ) : ℝ) (pff + tff))) ∧
    ∀ e ∈ F₁plus J S₁, ∀ (pw : ℕ) (tw : ℝ) (pb : ℕ) (tb : ℝ),
      SideAttach (chainModel J.whole).W e pw tw → SideAttach (chainModel J.whole).W e pb tb →
      sidePt (chainModel J.whole).W pw tw ≠ sidePt (chainModel J.whole).W pb tb →
      off (chainModel J.whole).W.n ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) : ℕ) : ℝ) (p₀ + t₀) <
        off (chainModel J.whole).W.n ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) : ℕ) : ℝ) (pw + tw) →
      (off (chainModel J.whole).W.n ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) : ℕ) : ℝ) (pff + tff) = 0 ∨
        off (chainModel J.whole).W.n ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) : ℕ) : ℝ) (pw + tw) <
          off (chainModel J.whole).W.n ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) : ℕ) : ℝ) (pff + tff)) →
      off (chainModel J.whole).W.n ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) : ℕ) : ℝ) (pb + tb) <
        ((lL1 J + lL2 J : ℕ) : ℝ) →
      off (chainModel J.whole).W.n ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) : ℕ) : ℝ) (pb + tb) ≠ 0 → False := by
  have hC := corr_left J hP hT1 hS₁.2.1 hS₁.1
  have hM := hC.hM
  have hFs : F₁plus J S₁ ⊆ (chainModel J.whole).Adm := hC.hF
  have hg0 : (0 : ℝ) ≤ ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) : ℕ) : ℝ) := Nat.cast_nonneg _
  have hgn : ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) : ℕ) : ℝ) < (chainModel J.whole).W.n := by
    exact_mod_cast hC.hg
  set o := off (chainModel J.whole).W.n ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) : ℕ) : ℝ) with hodef
  obtain ⟨hLb, hbo₀⟩ := back_endL J hP hT1 hS₁ hρ hG hfb hbA hbB hbne hbS hbo hAL hbout hp₀ ht₀
    hnc₀ hfG₀ ho₀
  have hfe := fwd_endL J hP hT1 hS₁ hρ hG hff hfA hfF hfne hfS hfo hAL hfout hp₀ ht₀ hnc₀ hfG₀
    ho₀
  refine ⟨hfe, fun e he pw tw pb tb hW hB hWB hoW hoZ hoB hB0 => ?_⟩
  obtain ⟨kA0, kA1⟩ := Corr.key_mem hbA.1 hbA.2.1 hbA.2.2.1
  obtain ⟨kB0, kB1⟩ := Corr.key_mem hB.1 hB.2.1 hB.2.2.1
  have hA0 := off_nonneg kA0 hgn
  have heb : e ≠ fb := by
    rintro rfl
    rcases key_of_two hM (hFs he) hbA hbB hbne hW with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> linarith
  have hef : e ≠ ff := by
    rintro rfl
    rcases key_of_two hM (hFs he) hfA hfF hfne hW with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · linarith
    · rcases hoZ with h | h <;> linarith
  -- non-crossing with `fb`: the stretch attachment of `e` is before the tie
  have hBA : o (pb + tb) < o (pa + 0) := by
    have hle : o (pb + tb) ≤ o (pa + 0) := by
      by_contra hc
      push Not at hc
      have := no_cross_off hM hFs hF.1 hfb he (Ne.symm heb) hbA hbB hbne hB hW hg0 hgn
        (by linarith) hc (by linarith)
      linarith [this.2]
    rcases hle.lt_or_eq with h | h
    · exact h
    · exfalso
      have hk := off_inj hg0 hgn kB0 kB1 kA0 kA1 h
      obtain ⟨rfl, rfl⟩ := sideKey_inj hB.2.1 hB.2.2.1 hbA.2.1 hbA.2.2.1 hk
      rcases tie_third hM hFs hfb hff he hbf hbA hfA hB with h' | h'
      · exact heb h'
      · exact hef h'
  rcases hfe with hz | ⟨hLz, hz⟩
  · have hB0' : 0 < o (pb + tb) := lt_of_le_of_ne (off_nonneg kB0 hgn) (Ne.symm hB0)
    have := no_cross_off hM hFs hF.1 hff he (Ne.symm hef) hfF hfA (Ne.symm hfne) hB hW hg0 hgn
      (by rw [hz]; linarith) (by rw [hz]; exact hB0') hBA
    linarith [this.2]
  · rcases hoZ with h | h
    · linarith
    · have := no_cross_off hM hFs hF.1 hff he (Ne.symm hef) hfA hfF hfne hW hB hg0 hgn
        (by linarith) (by linarith) h
      linarith [this.1]


end Top

end Sweep

end

end Chazelle.Core
