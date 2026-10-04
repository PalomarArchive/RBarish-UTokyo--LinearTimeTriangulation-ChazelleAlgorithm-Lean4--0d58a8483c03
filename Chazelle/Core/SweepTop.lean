module

public import Chazelle.Core.SweepBracketT

/-!
# The sweep (WP-D), part 10: labels from faced sides (top chords, shared chords, the start)

The label rule for chords of `F₂⁺` that are not contained in a chord of `S₂` (the top chords at
the top of `C₂`, the shared chords at the shared vertex) and the initial label of the sweep are
read off the walk of `C₂` directly: if the region `G` of `F₂⁺` is faced just after (before) a
position of the right stretch, its label is the region of `S₂` faced just after (before) the
corresponding position of the walk of `C₂` (`rlabel_after`, `rlabel_before0`).  Which side of a
chord is faced near its attachment is `faced_or_middle`; the middle region of a tie whose two
chords leave the right stretch has no label (`tie_unlabelled`).

* `rlabel_before0`: `RLabel` from the positions just before a vertex position of the stretch,
  including the split vertex and the end of the stretch (read in the walk of `C₂` just before
  the position following the predecessor).
* `rlabel_of_faced`, `label_faced`, `label_faced_tie`: the label of the faced side of a chord.
* `tie_unlabelled`: the middle region of a tie with both far attachments off the stretch.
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

/-- **`RLabel` from the positions just before a vertex position of the stretch** (offset
`1 ≤ d ≤ rL1 + rL2`): the corresponding positions of the walk of `C₂` are those just before the
position following the counterpart of `d - 1`.  This covers the split vertex (`d = rL1`, case G)
and the end of the stretch (`d = rL1 + rL2`). -/
theorem rlabel_before0 (hP : J.P.Simple) {S₂ : Set (Set Point)}
    (hS₂ : S₂ ⊆ Merge.augChords J.right) (hS₂f : S₂.Finite) {d : ℕ} (hd1 : 1 ≤ d)
    (hd : d ≤ rL1 J + rL2 J) {G V : Set Point}
    (hW : BeforeFaces (chainModel J.whole)
      ((6 + tpos J.whole J.m₁ + d) % (chainModel J.whole).W.n) 0 G)
    (hW₂ : BeforeFaces (chainModel J.right)
      ((6 + tpos J.right 0 + (dq (rL1 J) (rδ J) (d - 1) + 1)) % (chainModel J.right).W.n) 0 V) :
    RLabel J S₂ G V := by
  have hC := corr_right0 J hP hS₂ hS₂f
  obtain ⟨δ, hδ, -, h1b⟩ := hW
  obtain ⟨δ₂, hδ₂, -, h2b⟩ := hW₂
  have hn0 : 0 < (chainModel J.whole).W.n := hC.n_pos
  have hn₂ : 0 < (chainModel J.right).W.n := hC.n₂_pos
  set P := (6 + tpos J.whole J.m₁ + d) % (chainModel J.whole).W.n with hPdef
  set P' := (P + (chainModel J.whole).W.n - 1) % (chainModel J.whole).W.n with hP'def
  have hPm : (6 + tpos J.whole J.m₁ + (d - 1)) % (chainModel J.whole).W.n = P' := by
    rw [hP'def, hPdef, mod_pred_mod hn0 _ hd1]
  have hPm₂ : (6 + tpos J.right 0 + dq (rL1 J) (rδ J) (d - 1)) % (chainModel J.right).W.n =
      ((6 + tpos J.right 0 + (dq (rL1 J) (rδ J) (d - 1) + 1)) % (chainModel J.right).W.n +
        (chainModel J.right).W.n - 1) % (chainModel J.right).W.n := by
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
direction `dir` at a position of the right stretch, its label is the region of `S₂` faced on the
same side of the corresponding position of the walk of `C₂` (just after it if `ρ · dir = -1`,
just before it if `ρ · dir = 1`; at a vertex position, just before the position following the
counterpart of the predecessor). -/
theorem rlabel_of_faced (hP : J.P.Simple) {S₂ : Set (Set Point)}
    (hS₂ : S₂ ⊆ Merge.augChords J.right) (hS₂f : S₂.Finite) {d : ℕ}
    (hd : d < rL1 J + rL2 J) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) {ρ dir : ℝ} {G : Set Point}
    (hfac : FacedSide (chainModel J.whole)
      ((6 + tpos J.whole J.m₁ + d) % (chainModel J.whole).W.n) t ρ dir G) :
    (ρ * dir = -1 → ∀ V, AfterFaces (chainModel J.right)
      ((6 + tpos J.right 0 + dq (rL1 J) (rδ J) d) % (chainModel J.right).W.n) t V →
        RLabel J S₂ G V) ∧
    (ρ * dir = 1 → ∀ V,
      (0 < t → BeforeFaces (chainModel J.right)
        ((6 + tpos J.right 0 + dq (rL1 J) (rδ J) d) % (chainModel J.right).W.n) t V →
          RLabel J S₂ G V) ∧
      (t = 0 → 1 ≤ d → BeforeFaces (chainModel J.right)
        ((6 + tpos J.right 0 + (dq (rL1 J) (rδ J) (d - 1) + 1)) % (chainModel J.right).W.n) 0 V →
          RLabel J S₂ G V)) := by
  refine ⟨fun h V hV => rlabel_after J hP hS₂ hS₂f hd ht0 ht1 (hfac.1 h) hV,
    fun h V => ⟨fun htp hV => ?_, fun ht hd1 hV => ?_⟩⟩
  · exact rlabel_before J hP hS₂ hS₂f hd ht0 ht1 (fun h0 => absurd h0 htp.ne') (hfac.2 h) hV
  · subst ht
    exact rlabel_before0 J hP hS₂ hS₂f hd1 hd.le (hfac.2 h) hV

/-- **The label of the faced side of a uniquely attached chord** (the top chords at a regular
position of the top of `C₂`, the shared chords at the base of the stretch, and every other
uniquely attached chord of `F₂⁺`). -/
theorem label_faced (hP : J.P.Simple) {Q : Polygon} {S₂ : Set (Set Point)}
    (hF : (chainModel J.whole).ChordFamily Q (F₂plus J S₂)) {e : Set Point}
    (he : e ∈ F₂plus J S₂) {d : ℕ} {t : ℝ}
    (heA : SideAttach (chainModel J.whole).W e
      ((6 + tpos J.whole J.m₁ + d) % (chainModel J.whole).W.n) t)
    (huniq : ∀ e' ∈ F₂plus J S₂, SideAttach (chainModel J.whole).W e'
      ((6 + tpos J.whole J.m₁ + d) % (chainModel J.whole).W.n) t → e' = e)
    {ρ : ℝ} (hρ : ρ = 1 ∨ ρ = -1) {G : Set Point}
    (hG : G ∈ (chainModel J.whole).regions (F₂plus J S₂))
    (hS : SideOf (chainModel J.whole) ρ e G) {dir : ℝ}
    (hdir : (dir = 1 ∧ ∀ z ∈ e, (sidePt (chainModel J.whole).W
        ((6 + tpos J.whole J.m₁ + d) % (chainModel J.whole).W.n) t).1 ≤ z.1) ∨
      (dir = -1 ∧ ∀ z ∈ e, z.1 ≤ (sidePt (chainModel J.whole).W
        ((6 + tpos J.whole J.m₁ + d) % (chainModel J.whole).W.n) t).1)) :
    FacedSide (chainModel J.whole)
      ((6 + tpos J.whole J.m₁ + d) % (chainModel J.whole).W.n) t ρ dir G := by
  have hGM : GoodModel (chainModel J.whole) := Or.inl ⟨J.whole, hP, rfl⟩
  exact (faced_or_middle hGM hF he heA hρ hG hS hdir).1 huniq

/-- **The faced side at a tie**: at a tie whose leaving walk edge goes down (up), the regions
below (above) the two chords are faced. -/
theorem label_faced_tie (hP : J.P.Simple) {Q : Polygon} {S₂ : Set (Set Point)}
    (hF : (chainModel J.whole).ChordFamily Q (F₂plus J S₂)) {e e' : Set Point}
    (he : e ∈ F₂plus J S₂) (he' : e' ∈ F₂plus J S₂) (hne : e' ≠ e) {p : ℕ} {t : ℝ}
    (heA : SideAttach (chainModel J.whole).W e p t)
    (heA' : SideAttach (chainModel J.whole).W e' p t) {ρ : ℝ} (hρ : ρ = 1 ∨ ρ = -1)
    {G : Set Point} (hG : G ∈ (chainModel J.whole).regions (F₂plus J S₂))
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
theorem tie_unlabelled (hP : J.P.Simple) {Q : Polygon}
    {S₂ : Set (Set Point)} (hS₂ : (chainModel J.right).ChordFamily Q S₂)
    (_hF : (chainModel J.whole).ChordFamily Q (F₂plus J S₂)) {e e' : Set Point}
    (he : e ∈ F₂plus J S₂) (he' : e' ∈ F₂plus J S₂) (hne : e' ≠ e) {d : ℕ}
    (hd0 : d ≠ 0) (hd : d < rL1 J + rL2 J)
    (heA : SideAttach (chainModel J.whole).W e
      ((6 + tpos J.whole J.m₁ + d) % (chainModel J.whole).W.n) 0)
    (heA' : SideAttach (chainModel J.whole).W e'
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
    (hS : SideOf (chainModel J.whole) ρ e G) (hS' : SideOf (chainModel J.whole) ρ e' G) :
    ∀ V, ¬ RLabel J S₂ G V := by
  rintro V ⟨d'', hd'', t'', ht'', hnc, hfG, -⟩
  have hC := corr_right0 J hP hS₂.2.1 hS₂.1
  have hM := hC.hM
  have hFs : F₂plus J S₂ ⊆ (chainModel J.whole).Adm := hC.hF
  set W := (chainModel J.whole).W with hWdef
  set g := 6 + tpos J.whole J.m₁ with hgdef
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
  have hAL : off W.n (g : ℝ) ((A : ℝ) + 0) < ((rL1 J + rL2 J : ℕ) : ℝ) := by
    rw [hoA]
    have : (d : ℝ) + 1 ≤ ((rL1 J + rL2 J : ℕ) : ℝ) := by exact_mod_cast hd
    linarith
  have hpre : ∀ {q : ℕ} {s : ℝ}, ¬ (0 < off W.n (g : ℝ) (q + s) ∧
      off W.n (g : ℝ) (q + s) < ((rL1 J + rL2 J : ℕ) : ℝ)) →
      ((rL1 J + rL2 J : ℕ) : ℝ) ≤ off W.n (g : ℝ) (q + s) ∨ off W.n (g : ℝ) (q + s) ≤ 0 := by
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
      ((rL1 J + rL2 J : ℕ) : ℝ) := by
    rw [ho]; have : (d'' : ℝ) + 1 ≤ ((rL1 J + rL2 J : ℕ) : ℝ) := by exact_mod_cast hd''
    linarith [ht''.2]
  have x1 := hb1 _ t'' (Nat.mod_lt _ hC.n_pos) ht'' hnc hfG hpos hlt
  have x2 := hb2 _ t'' (Nat.mod_lt _ hC.n_pos) ht'' hnc hfG hpos hlt
  linarith

/-! ## The start of the sweep -/

omit J in
/-- **No cut at a vertex key**: the positions just after and just before a vertex key that is
not a cut face the same region. -/
theorem faces_across {M : Model} (hM : WalkAx M) {F : Set (Set Point)} (hF : F ⊆ M.Adm)
    (hfin : F.Finite) {p : ℕ} (hp : p < M.W.n) (hnc : ¬ M.IsCut F ((p : ℝ) + 0)) :
    ∃ ε > (0 : ℝ), ε ≤ 1 ∧ ∀ s s' : ℝ, 0 < s → s < ε → 0 < s' → s' < ε →
      ¬ M.IsCut F ((p : ℝ) + s) ∧
      ¬ M.IsCut F ((((p + M.W.n - 1) % M.W.n : ℕ) : ℝ) + (1 - s')) ∧
      ∀ U U', U ∈ M.regions F → U' ∈ M.regions F → M.Faces p s U →
        M.Faces ((p + M.W.n - 1) % M.W.n) (1 - s') U' → U = U' := by
  set n := M.W.n with hndef
  have hn : 0 < n := by omega
  have hpn : (p : ℝ) + 1 ≤ n := by exact_mod_cast hp
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg _
  have hpn' : (p : ℝ) < n := by linarith
  have hK := hM.finite_cuts hF hfin
  -- every cut key has offset (from `p`) in `(0, n)`, hence away from `0` and `n`
  have hev := (Filter.eventually_all_finite hK (l := 𝓝[>] (0 : ℝ))
    (p := fun y ε => ε ≤ off n p y ∧ off n p y ≤ n - ε)).2 fun y hy => by
      obtain ⟨c, hc, q, u, hA, rfl⟩ := hy
      obtain ⟨k0, k1⟩ := Corr.key_mem hA.1 hA.2.1 hA.2.2.1
      have hne : (q : ℝ) + u ≠ p := by
        intro h; exact hnc ⟨c, hc, q, u, hA, by rw [add_zero]; exact h.symm⟩
      have hpos : 0 < off n p ((q : ℝ) + u) := by
        rcases (off_nonneg k0 hpn').lt_or_eq with h | h
        · exact h
        · exfalso; apply hne
          have := off_inj hp0 hpn' k0 k1 hp0 hpn' (by rw [← h, off_self])
          exact this
      have hlt := off_lt k1 hp0
      filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < min (off n p ((q : ℝ) + u))
        (n - off n p ((q : ℝ) + u)) from lt_min hpos (by linarith))] with ε hε
      exact ⟨le_of_lt (lt_of_lt_of_le hε.2 (min_le_left _ _)),
        by linarith [lt_of_lt_of_le hε.2 (min_le_right _ _)]⟩
  obtain ⟨ε, hε, hε0⟩ := (hev.and (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num))).exists
  refine ⟨ε, hε0.1, hε0.2.le, fun s s' hs0 hs1 hs'0 hs'1 => ?_⟩
  have hε1 := hε0.2
  -- the offsets of the two positions
  have hoA : off n p ((p : ℝ) + s) = s := by
    unfold off; rw [ite_eq_left (by linarith)]; ring
  have hkB : ((((p + n - 1) % n : ℕ) : ℝ) + (1 - s')) =
      if 1 ≤ p then (p : ℝ) - s' else (n : ℝ) - s' := by
    split_ifs with h1
    · rw [show (p + n - 1) % n = p - 1 by
        rw [show p + n - 1 = (p - 1) + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]]
      push_cast [h1]; ring
    · rw [show p = 0 by omega, show (0 + n - 1) % n = n - 1 by
        rw [Nat.mod_eq_of_lt (by omega)]; omega]
      push_cast [show 1 ≤ n by omega]; ring
  have hoB : off n p ((((p + n - 1) % n : ℕ) : ℝ) + (1 - s')) = n - s' := by
    rw [hkB]
    split_ifs with h1
    · unfold off; rw [ite_eq_right (by linarith)]; ring
    · have : p = 0 := by omega
      subst this
      unfold off; rw [ite_eq_left (by push_cast; linarith)]; push_cast; ring
  have hkA0 : (0 : ℝ) ≤ (p : ℝ) + s := by linarith
  have hkA1 : (p : ℝ) + s < n := by linarith
  have hkB0 : (0 : ℝ) ≤ ((((p + n - 1) % n : ℕ) : ℝ) + (1 - s')) := by
    have : (0 : ℝ) ≤ (((p + n - 1) % n : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith
  have hkB1 : ((((p + n - 1) % n : ℕ) : ℝ) + (1 - s')) < n := by
    have : ((p + n - 1) % n : ℕ) < n := Nat.mod_lt _ hn
    have : ((((p + n - 1) % n : ℕ) : ℝ)) + 1 ≤ n := by exact_mod_cast this
    linarith
  have hcA : ¬ M.IsCut F ((p : ℝ) + s) := by
    rintro hc
    have := (hε _ hc).1
    rw [hoA] at this; linarith
  have hcB : ¬ M.IsCut F ((((p + n - 1) % n : ℕ) : ℝ) + (1 - s')) := by
    rintro hc
    have := (hε _ hc).2
    rw [hoB] at this; linarith
  refine ⟨hcA, hcB, fun U U' hU hU' hfU hfU' => ?_⟩
  have hsA : s ∈ Ioo (0 : ℝ) 1 := ⟨hs0, by linarith⟩
  have hsB : 1 - s' ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  refine (hM.eq_iff_not_separates hF hfin hU hU' hp (Nat.mod_lt _ hn) hsA hsB hcA hcB hfU
    hfU').2 fun c hc ⟨pa, pb, ta, tb, hA, hB, hAB, hsep⟩ => ?_
  obtain ⟨a0, a1⟩ := Corr.key_mem hA.1 hA.2.1 hA.2.2.1
  obtain ⟨b0, b1⟩ := Corr.key_mem hB.1 hB.2.1 hB.2.2.1
  have ha := hε _ ⟨c, hc, pa, ta, hA, rfl⟩
  have hb := hε _ ⟨c, hc, pb, tb, hB, rfl⟩
  have hkab : (pa : ℝ) + ta ≠ pb + tb := WalkAx.key_ne_of_pt_ne hA hB hAB
  have hoab : off n p ((pa : ℝ) + ta) ≠ off n p ((pb : ℝ) + tb) :=
    fun h => hkab (off_inj hp0 hpn' a0 a1 b0 b1 h)
  rcases lt_or_gt_of_ne hoab with h | h
  · rw [sideInArc_iff_off hp0 hpn' a0 a1 b0 b1 hkA0 hkA1 h,
      sideInArc_iff_off hp0 hpn' a0 a1 b0 b1 hkB0 hkB1 h, hoA, hoB] at hsep
    have : ¬ (off n p ((pa : ℝ) + ta) < s ∧ s < off n p ((pb : ℝ) + tb)) := by
      rintro ⟨h1, -⟩; linarith [ha.1]
    have h2 : ¬ (off n p ((pa : ℝ) + ta) < n - s' ∧ n - s' < off n p ((pb : ℝ) + tb)) := by
      rintro ⟨-, h1⟩; linarith [hb.2]
    exact this (hsep.2 h2)
  · rw [sideInArc_rev_iff_off hp0 hpn' b0 b1 a0 a1 hkA0 hkA1 h,
      sideInArc_rev_iff_off hp0 hpn' b0 b1 a0 a1 hkB0 hkB1 h, hoA, hoB] at hsep
    have h1 : s < off n p ((pb : ℝ) + tb) ∨ off n p ((pa : ℝ) + ta) < s :=
      Or.inl (by linarith [hb.1])
    have h2 : n - s' < off n p ((pb : ℝ) + tb) ∨ off n p ((pa : ℝ) + ta) < n - s' :=
      Or.inr (by linarith [ha.2])
    exact (hsep.1 h1) h2

/-- **The initial label** (no chord at the end of the stretch): the region faced just after the
end of the right stretch (the start of the `C₁` part, at the copy of the shared vertex) has as
label the region of `S₂` faced just before the end of the corresponding stretch of the walk of
`C₂`. -/
theorem initial_label (hP : J.P.Simple) {S₂ : Set (Set Point)}
    (hS₂ : S₂ ⊆ Merge.augChords J.right) (hS₂f : S₂.Finite) (hL1 : 1 ≤ rL1 J + rL2 J)
    (hnc : ¬ (chainModel J.whole).IsCut (F₂plus J S₂)
      ((((6 + tpos J.whole J.m₁ + (rL1 J + rL2 J)) % (chainModel J.whole).W.n : ℕ) : ℝ) + 0))
    {G V : Set Point} (hG : G ∈ (chainModel J.whole).regions (F₂plus J S₂))
    (hW : AfterFaces (chainModel J.whole)
      ((6 + tpos J.whole J.m₁ + (rL1 J + rL2 J)) % (chainModel J.whole).W.n) 0 G)
    (hW₂ : BeforeFaces (chainModel J.right)
      ((6 + tpos J.right 0 + (dq (rL1 J) (rδ J) (rL1 J + rL2 J - 1) + 1)) %
        (chainModel J.right).W.n) 0 V) :
    RLabel J S₂ G V := by
  have hC := corr_right0 J hP hS₂ hS₂f
  set K := (6 + tpos J.whole J.m₁ + (rL1 J + rL2 J)) % (chainModel J.whole).W.n with hKdef
  have hK : K < (chainModel J.whole).W.n := Nat.mod_lt _ hC.n_pos
  obtain ⟨ε, hε, hε1, hacross⟩ := faces_across hC.hM hC.hF hC.hfin hK hnc
  obtain ⟨δ, hδ, hfac⟩ := hW
  set s₀ := min (ε / 2) (δ / 2) with hs₀
  have hs₀0 : 0 < s₀ := lt_min (by linarith) (by linarith)
  have hs₀ε : s₀ < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hs₀δ : s₀ < δ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hfG : (chainModel J.whole).Faces K (0 + s₀) G := hfac s₀ hs₀0 hs₀δ (by linarith)
  rw [zero_add] at hfG
  refine rlabel_before0 J hP hS₂ hS₂f hL1 le_rfl ⟨ε, hε, fun h => absurd h (lt_irrefl 0),
    fun _ s hs0 hs1 => ?_⟩ hW₂
  obtain ⟨-, hcB, heq⟩ := hacross s₀ s hs₀0 hs₀ε hs0 hs1
  obtain ⟨U', hU', hfU'⟩ := hC.hM.exists_faces_of_not_cut hC.hF hC.hfin
    (Nat.mod_lt _ hC.n_pos) ⟨by linarith, by linarith⟩ hcB
  rw [heq G U' hG hU' hfG hfU']
  exact hfU'

/-! ## Detection -/

/-- **A virtual label** of a region `G` of `F₂⁺`: a region `V` of `S₂` on the side `ρ` of a chord
`c ∈ S₂` containing a chord of `F₂⁺` attached at a position of the right stretch (not the base or
the split vertex) with `G` on its side `ρ`.  This is what the sweep's label is after an event on
such a chord. -/
def VLabel (S₂ : Set (Set Point)) (G V : Set Point) : Prop :=
  ∃ (e c : Set Point) (ρ : ℝ) (d : ℕ) (t : ℝ), e ∈ F₂plus J S₂ ∧ c ∈ S₂ ∧ e ⊆ c ∧
    (ρ = 1 ∨ ρ = -1) ∧ d < rL1 J + rL2 J ∧ 0 ≤ t ∧ t < 1 ∧ (t = 0 → d ≠ 0 ∧ d ≠ rL1 J) ∧
    SideAttach (chainModel J.whole).W e
      ((6 + tpos J.whole J.m₁ + d) % (chainModel J.whole).W.n) t ∧
    SideOf (chainModel J.whole) ρ e G ∧ SideOf (chainModel J.right) ρ c V

/-- **A virtual label is the label** whenever the region has one (lemma (E)). -/
theorem label_of_vlabel (hP : J.P.Simple) {Q : Polygon}
    {S₂ : Set (Set Point)} (hS₂ : (chainModel J.right).ChordFamily Q S₂)
    (hF : (chainModel J.whole).ChordFamily Q (F₂plus J S₂)) {G V V' : Set Point}
    (hG : G ∈ (chainModel J.whole).regions (F₂plus J S₂))
    (hV : V ∈ (chainModel J.right).regions S₂) (hV' : V' ∈ (chainModel J.right).regions S₂)
    (hVL : VLabel J S₂ G V) (hL : RLabel J S₂ G V') :
    V' = V ∨ (GapLab J S₂ V' ∧ GapLab J S₂ V) := by
  obtain ⟨e, c, ρ, d, t, he, hc, hec, hρ, hd, ht0, ht1, hsec, heA, hGs, hVs⟩ := hVL
  exact label_side_gen2 J hP hS₂ hF hd ht0 ht1 hsec he hc hec heA hρ hG hV hV' hGs hVs hL

/-- A region on a side of a chord of `S₂` touches it: the chord is an exit chord of the
region. -/
theorem touches_of_sideOf {S₂ : Set (Set Point)} (hS₂ : S₂ ⊆ Merge.augChords J.right)
    {c V : Set Point} (hc : c ∈ S₂) {ρ : ℝ} (hVs : SideOf (chainModel J.right) ρ c V) :
    Chazelle.Chain.TouchesIn (chainModel J.right).D c V := by
  obtain ⟨y, a, b, hH, -, hcdef, -, -⟩ := Merge.augChords_spec (hS₂ hc)
  have hab := hH.lt
  have hz : (((a + b) / 2, y) : Point) ∈ c := by
    rw [hcdef]; exact ⟨rfl, by simp only; linarith, by simp only; linarith⟩
  have hzD : (((a + b) / 2, y) : Point) ∈ (chainModel J.right).D :=
    hH.open_mem _ (by linarith) (by linarith)
  exact touches_of_side hz hzD (hVs _ hz hzD)

/-- **Detection in a labelled region.**  Let `V` be a virtual label of a region `G` that has a
label, and let `h ⊆ c' ∈ S₂` be a chord of `F₂⁺` attached at a position of the right stretch (not
the base or the split vertex) with `G` on its side `ρ'`.  Then `V` is on the side `ρ'` of `c'`,
so `c'` is an exit chord of `V`: the sweep finds the attachments of `h` among the pieces of the
exit chords of its label. -/
theorem detect_labelled (hP : J.P.Simple) {Q : Polygon}
    {S₂ : Set (Set Point)} (hS₂ : (chainModel J.right).ChordFamily Q S₂)
    (hF : (chainModel J.whole).ChordFamily Q (F₂plus J S₂)) {G V V₀ : Set Point}
    (hG : G ∈ (chainModel J.whole).regions (F₂plus J S₂))
    (hV : V ∈ (chainModel J.right).regions S₂) (hV₀ : V₀ ∈ (chainModel J.right).regions S₂)
    (hVL : VLabel J S₂ G V) (hL : RLabel J S₂ G V₀) {h c' V' : Set Point} {ρ' : ℝ}
    (hρ' : ρ' = 1 ∨ ρ' = -1) (hh : h ∈ F₂plus J S₂) (hc' : c' ∈ S₂) (hhc : h ⊆ c')
    {d : ℕ} (hd : d < rL1 J + rL2 J) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1)
    (hsec : t = 0 → d ≠ 0 ∧ d ≠ rL1 J)
    (hhA : SideAttach (chainModel J.whole).W h
      ((6 + tpos J.whole J.m₁ + d) % (chainModel J.whole).W.n) t)
    (hGs : SideOf (chainModel J.whole) ρ' h G) (hV' : V' ∈ (chainModel J.right).regions S₂)
    (hVs : SideOf (chainModel J.right) ρ' c' V') :
    LabS J S₂ V V' ∧ Chazelle.Chain.TouchesIn (chainModel J.right).D c' V' := by
  have h1 := label_of_vlabel J hP hS₂ hF hG hV hV₀ hVL hL
  have h2 := label_side_gen2 J hP hS₂ hF hd ht0 ht1 hsec hh hc' hhc hhA hρ' hG hV' hV₀ hGs
    hVs hL
  refine ⟨labS_trans J (by rcases h1 with h | ⟨h, -⟩; exact Or.inl h; exact Or.inr h) h2, ?_⟩
  exact touches_of_sideOf J hS₂.2.1 hc' hVs

/-- **Detection in an unlabelled region** (the bracket lemma in terms of virtual labels): for a
region without a label with a virtual label `V`, and a non-cut position of the `C₁` part facing
it, the next chord of `F₂⁺` with an attachment inside the right stretch is a chord in a chord of
`S₂` with `V` on the side of the region, or ends at the shared vertex. -/
theorem detect_unlabelled (hP : J.P.Simple) {Q : Polygon}
    {S₂ : Set (Set Point)} (hS₂ : (chainModel J.right).ChordFamily Q S₂)
    (hF : (chainModel J.whole).ChordFamily Q (F₂plus J S₂)) {G V : Set Point}
    (hG : G ∈ (chainModel J.whole).regions (F₂plus J S₂))
    (hV : V ∈ (chainModel J.right).regions S₂) (hU : ∀ V', ¬ RLabel J S₂ G V')
    (hVL : VLabel J S₂ G V) {p₀ : ℕ} {t₀ : ℝ} (hp₀ : p₀ < (chainModel J.whole).W.n)
    (ht₀ : t₀ ∈ Ioo (0 : ℝ) 1) (hnc₀ : ¬ (chainModel J.whole).IsCut (F₂plus J S₂) (p₀ + t₀))
    (hfG₀ : (chainModel J.whole).Faces p₀ t₀ G)
    (ho₀ : ((rL1 J + rL2 J : ℕ) : ℝ) <
      off (chainModel J.whole).W.n ((6 + tpos J.whole J.m₁ : ℕ) : ℝ) (p₀ + t₀)) :
    ∃ ρ : ℝ, (ρ = 1 ∨ ρ = -1) ∧ BracketConcl2 J S₂ ρ V
      (off (chainModel J.whole).W.n ((6 + tpos J.whole J.m₁ : ℕ) : ℝ) (p₀ + t₀)) := by
  obtain ⟨e, c, ρ, d, t, he, hc, hec, hρ, hd, ht0, ht1, hsec, heA, hGs, hVs⟩ := hVL
  exact ⟨ρ, hρ, bracket2 J hP hS₂ hF hρ hG hV hU he hc hec hd ht0 ht1 hsec heA hGs hVs hp₀ ht₀
    hnc₀ hfG₀ ho₀⟩

/-- **The bracket of a tie leaving the stretch** (the two top chords at the split vertex in
case G): for a tie at a position inside the right stretch whose two chords have their far
attachments off the stretch, with `G` on the same side of both (`fb` oriented by `-1`, `ff` by
`1`), and a non-cut position of the `C₁` part facing `G`: the far attachment of `ff` is after
that position (or at offset `0`), and no chord of `F₂⁺` with an attachment inside the stretch
(not at offset `0`) is attached between them. -/
theorem bracket_tie (hP : J.P.Simple) {Q : Polygon}
    {S₂ : Set (Set Point)} (hS₂ : (chainModel J.right).ChordFamily Q S₂)
    (hF : (chainModel J.whole).ChordFamily Q (F₂plus J S₂)) {ρ : ℝ} (hρ : ρ = 1 ∨ ρ = -1)
    {G : Set Point} (hG : G ∈ (chainModel J.whole).regions (F₂plus J S₂))
    {fb ff : Set Point} (hfb : fb ∈ F₂plus J S₂) (hff : ff ∈ F₂plus J S₂) (hbf : fb ≠ ff)
    {pa : ℕ}
    (hAL : off (chainModel J.whole).W.n ((6 + tpos J.whole J.m₁ : ℕ) : ℝ) (pa + 0) <
      ((rL1 J + rL2 J : ℕ) : ℝ))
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
    (hbout : ¬ (0 < off (chainModel J.whole).W.n ((6 + tpos J.whole J.m₁ : ℕ) : ℝ) (pbb + tbb) ∧
      off (chainModel J.whole).W.n ((6 + tpos J.whole J.m₁ : ℕ) : ℝ) (pbb + tbb) <
        ((rL1 J + rL2 J : ℕ) : ℝ)))
    (hfout : ¬ (0 < off (chainModel J.whole).W.n ((6 + tpos J.whole J.m₁ : ℕ) : ℝ) (pff + tff) ∧
      off (chainModel J.whole).W.n ((6 + tpos J.whole J.m₁ : ℕ) : ℝ) (pff + tff) <
        ((rL1 J + rL2 J : ℕ) : ℝ)))
    {p₀ : ℕ} {t₀ : ℝ} (hp₀ : p₀ < (chainModel J.whole).W.n) (ht₀ : t₀ ∈ Ioo (0 : ℝ) 1)
    (hnc₀ : ¬ (chainModel J.whole).IsCut (F₂plus J S₂) (p₀ + t₀))
    (hfG₀ : (chainModel J.whole).Faces p₀ t₀ G)
    (ho₀ : ((rL1 J + rL2 J : ℕ) : ℝ) <
      off (chainModel J.whole).W.n ((6 + tpos J.whole J.m₁ : ℕ) : ℝ) (p₀ + t₀)) :
    (off (chainModel J.whole).W.n ((6 + tpos J.whole J.m₁ : ℕ) : ℝ) (pff + tff) = 0 ∨
      (((rL1 J + rL2 J : ℕ) : ℝ) ≤
          off (chainModel J.whole).W.n ((6 + tpos J.whole J.m₁ : ℕ) : ℝ) (pff + tff) ∧
        off (chainModel J.whole).W.n ((6 + tpos J.whole J.m₁ : ℕ) : ℝ) (p₀ + t₀) <
          off (chainModel J.whole).W.n ((6 + tpos J.whole J.m₁ : ℕ) : ℝ) (pff + tff))) ∧
    ∀ e ∈ F₂plus J S₂, ∀ (pw : ℕ) (tw : ℝ) (pb : ℕ) (tb : ℝ),
      SideAttach (chainModel J.whole).W e pw tw → SideAttach (chainModel J.whole).W e pb tb →
      sidePt (chainModel J.whole).W pw tw ≠ sidePt (chainModel J.whole).W pb tb →
      off (chainModel J.whole).W.n ((6 + tpos J.whole J.m₁ : ℕ) : ℝ) (p₀ + t₀) <
        off (chainModel J.whole).W.n ((6 + tpos J.whole J.m₁ : ℕ) : ℝ) (pw + tw) →
      (off (chainModel J.whole).W.n ((6 + tpos J.whole J.m₁ : ℕ) : ℝ) (pff + tff) = 0 ∨
        off (chainModel J.whole).W.n ((6 + tpos J.whole J.m₁ : ℕ) : ℝ) (pw + tw) <
          off (chainModel J.whole).W.n ((6 + tpos J.whole J.m₁ : ℕ) : ℝ) (pff + tff)) →
      off (chainModel J.whole).W.n ((6 + tpos J.whole J.m₁ : ℕ) : ℝ) (pb + tb) <
        ((rL1 J + rL2 J : ℕ) : ℝ) →
      off (chainModel J.whole).W.n ((6 + tpos J.whole J.m₁ : ℕ) : ℝ) (pb + tb) ≠ 0 → False := by
  have hC := corr_right0 J hP hS₂.2.1 hS₂.1
  have hM := hC.hM
  have hFs : F₂plus J S₂ ⊆ (chainModel J.whole).Adm := hC.hF
  have hg0 : (0 : ℝ) ≤ ((6 + tpos J.whole J.m₁ : ℕ) : ℝ) := Nat.cast_nonneg _
  have hgn : ((6 + tpos J.whole J.m₁ : ℕ) : ℝ) < (chainModel J.whole).W.n := by
    exact_mod_cast hC.hg
  set o := off (chainModel J.whole).W.n ((6 + tpos J.whole J.m₁ : ℕ) : ℝ) with hodef
  obtain ⟨hLb, hbo₀⟩ := back_end J hP hS₂ hρ hG hfb hbA hbB hbne hbS hbo hAL hbout hp₀ ht₀
    hnc₀ hfG₀ ho₀
  have hfe := fwd_end J hP hS₂ hρ hG hff hfA hfF hfne hfS hfo hAL hfout hp₀ ht₀ hnc₀ hfG₀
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

/-! ## Transparent brackets -/

omit J in
/-- **A bracket is transparent.**  Let a chord `e` be attached at keys `a`, `b` (offsets from a
base `g`: `o(a) < o(b)`), the only chord of `F` attached at either key, and let `xM`, `xP` be
non-cut positions inside walk edges with no cut between `xM` and `a` nor between `b` and `xP`
(in offsets, `o(xM) < o(a)`, `o(b) < o(xP)`).  Then `xM` and `xP` face the same region: every
chord attached strictly between `a` and `b` is nested inside by non-crossing, and `e` has both
attachments between `xM` and `xP`. -/
theorem bracket_transparent {M : Model} (hM : WalkAx M) {F : Set (Set Point)} (hF : F ⊆ M.Adm)
    (hfin : F.Finite) {e : Set Point} (he : e ∈ F) {pa pb : ℕ} {ta tb : ℝ}
    (hA : SideAttach M.W e pa ta) (hB : SideAttach M.W e pb tb)
    (hAB : sidePt M.W pa ta ≠ sidePt M.W pb tb)
    (huA : ∀ c ∈ F, SideAttach M.W c pa ta → c = e) (huB : ∀ c ∈ F, SideAttach M.W c pb tb → c = e)
    {g : ℝ} (hg0 : 0 ≤ g) (hgn : g < M.W.n) {pM pP : ℕ} {tM tP : ℝ} (hpM : pM < M.W.n)
    (hpP : pP < M.W.n) (htM : tM ∈ Ioo (0 : ℝ) 1) (htP : tP ∈ Ioo (0 : ℝ) 1)
    (hcM : ¬ M.IsCut F (pM + tM)) (hcP : ¬ M.IsCut F (pP + tP))
    (h1 : off M.W.n g (pM + tM) < off M.W.n g (pa + ta))
    (h2 : off M.W.n g (pa + ta) < off M.W.n g (pb + tb))
    (h3 : off M.W.n g (pb + tb) < off M.W.n g (pP + tP))
    (hnoM : ∀ x, M.IsCut F x → 0 ≤ x → x < M.W.n →
      ¬ (off M.W.n g (pM + tM) < off M.W.n g x ∧ off M.W.n g x < off M.W.n g (pa + ta)))
    (hnoP : ∀ x, M.IsCut F x → 0 ≤ x → x < M.W.n →
      ¬ (off M.W.n g (pb + tb) < off M.W.n g x ∧ off M.W.n g x < off M.W.n g (pP + tP)))
    {U U' : Set Point} (hU : U ∈ M.regions F) (hU' : U' ∈ M.regions F)
    (hf : M.Faces pM tM U) (hf' : M.Faces pP tP U') : U = U' := by
  refine (hM.eq_iff_not_separates hF hfin hU hU' hpM hpP htM htP hcM hcP hf hf').2
    fun c hc ⟨qa, qb, sa, sb, hQA, hQB, hQAB, hsep⟩ => ?_
  obtain ⟨x0, x1⟩ := Corr.key_mem hpM htM.1.le htM.2
  obtain ⟨y0, y1⟩ := Corr.key_mem hpP htP.1.le htP.2
  obtain ⟨a0, a1⟩ := Corr.key_mem hQA.1 hQA.2.1 hQA.2.2.1
  obtain ⟨b0, b1⟩ := Corr.key_mem hQB.1 hQB.2.1 hQB.2.2.1
  set o := off M.W.n g with hodef
  -- a key of `c` between `xM` and `xP` lies between `a` and `b`
  have hin : ∀ {q : ℕ} {s : ℝ}, SideAttach M.W c q s → o (pM + tM) < o (q + s) →
      o (q + s) < o (pP + tP) → o (pa + ta) ≤ o (q + s) ∧ o (q + s) ≤ o (pb + tb) := by
    intro q s hQ hlo hhi
    obtain ⟨k0, k1⟩ := Corr.key_mem hQ.1 hQ.2.1 hQ.2.2.1
    have hcut : M.IsCut F (q + s) := ⟨c, hc, q, s, hQ, rfl⟩
    constructor
    · by_contra hc'
      push Not at hc'
      exact hnoM _ hcut k0 k1 ⟨hlo, hc'⟩
    · by_contra hc'
      push Not at hc'
      exact hnoP _ hcut k0 k1 ⟨hc', hhi⟩
  -- the other key of `c` is then between `a` and `b` too
  have hboth : ∀ {q q' : ℕ} {s s' : ℝ}, SideAttach M.W c q s → SideAttach M.W c q' s' →
      o (pM + tM) < o (q + s) → o (q + s) < o (pP + tP) →
      o (pa + ta) ≤ o (q' + s') ∧ o (q' + s') ≤ o (pb + tb) := by
    intro q q' s s' hQ hQ' hlo hhi
    obtain ⟨m1, m2⟩ := hin hQ hlo hhi
    rcases m1.lt_or_eq with m1 | m1
    · rcases m2.lt_or_eq with m2 | m2
      · by_cases hce : c = e
        · subst hce
          rcases key_of_two hM (hF hc) hA hB hAB hQ' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨le_rfl, h2.le⟩
          · exact ⟨h2.le, le_rfl⟩
        · exact no_cross_off hM hF hfin he hc (Ne.symm hce) hA hB hAB hQ hQ' hg0 hgn h2 m1 m2
      · -- `c` is attached at `b`, so `c = e`
        obtain ⟨k0, k1⟩ := Corr.key_mem hQ.1 hQ.2.1 hQ.2.2.1
        obtain ⟨kb0, kb1⟩ := Corr.key_mem hB.1 hB.2.1 hB.2.2.1
        have hk := off_inj hg0 hgn k0 k1 kb0 kb1 m2
        obtain ⟨rfl, rfl⟩ := sideKey_inj hQ.2.1 hQ.2.2.1 hB.2.1 hB.2.2.1 hk
        obtain rfl := huB c hc hQ
        rcases key_of_two hM (hF hc) hA hB hAB hQ' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨le_rfl, h2.le⟩
        · exact ⟨h2.le, le_rfl⟩
    · obtain ⟨k0, k1⟩ := Corr.key_mem hQ.1 hQ.2.1 hQ.2.2.1
      obtain ⟨ka0, ka1⟩ := Corr.key_mem hA.1 hA.2.1 hA.2.2.1
      have hk := off_inj hg0 hgn ka0 ka1 k0 k1 m1
      obtain ⟨rfl, rfl⟩ := sideKey_inj hA.2.1 hA.2.2.1 hQ.2.1 hQ.2.2.1 hk
      obtain rfl := huA c hc hQ
      rcases key_of_two hM (hF hc) hA hB hAB hQ' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨le_rfl, h2.le⟩
      · exact ⟨h2.le, le_rfl⟩
  -- positions of the keys of `c` relative to `xM`, `xP`
  have hxa : (pM : ℝ) + tM ≠ qa + sa := fun h => hcM ⟨c, hc, qa, sa, hQA, h⟩
  have hxb : (pM : ℝ) + tM ≠ qb + sb := fun h => hcM ⟨c, hc, qb, sb, hQB, h⟩
  have hya : (pP : ℝ) + tP ≠ qa + sa := fun h => hcP ⟨c, hc, qa, sa, hQA, h⟩
  have hyb : (pP : ℝ) + tP ≠ qb + sb := fun h => hcP ⟨c, hc, qb, sb, hQB, h⟩
  have hxy : (pM : ℝ) + tM ≠ pP + tP := by
    intro h; rw [h] at h1; linarith
  have hkab := WalkAx.key_ne_of_pt_ne hQA hQB hQAB
  have hsep' := (sep_iff_btw hg0 hgn a0 a1 b0 b1 x0 x1 y0 y1 hkab hxy hxa hxb hya hyb).1 hsep
  unfold Btw at hsep'
  -- exactly one key of `c` is strictly between `xM` and `xP`
  have hl : o (pM + tM) < o (pP + tP) := by linarith
  by_cases hqa : o (pM + tM) < o (qa + sa) ∧ o (qa + sa) < o (pP + tP)
  · have := hboth hQA hQB hqa.1 hqa.2
    have hqb : o (pM + tM) < o (qb + sb) ∧ o (qb + sb) < o (pP + tP) :=
      ⟨by linarith [this.1], by linarith [this.2]⟩
    exact (hsep'.1 (Or.inl hqa)) (Or.inl hqb)
  · have hqb : ¬ (o (pM + tM) < o (qb + sb) ∧ o (qb + sb) < o (pP + tP)) := by
      intro hqb
      have := hboth hQB hQA hqb.1 hqb.2
      exact hqa ⟨by linarith [this.1], by linarith [this.2]⟩
    have hna : ¬ (o (pM + tM) < o (qa + sa) ∧ o (qa + sa) < o (pP + tP) ∨
        o (pP + tP) < o (qa + sa) ∧ o (qa + sa) < o (pM + tM)) := by
      rintro (h | h)
      · exact hqa h
      · linarith [h.1, h.2]
    have hnb : ¬ (o (pM + tM) < o (qb + sb) ∧ o (qb + sb) < o (pP + tP) ∨
        o (pP + tP) < o (qb + sb) ∧ o (qb + sb) < o (pM + tM)) := by
      rintro (h | h)
      · exact hqb h
      · linarith [h.1, h.2]
    exact hna (hsep'.2 hnb)

end Top

end Sweep

end

end Chazelle.Core
