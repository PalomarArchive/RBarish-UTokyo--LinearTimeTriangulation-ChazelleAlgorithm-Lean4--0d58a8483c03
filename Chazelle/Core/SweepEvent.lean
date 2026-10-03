module

public import Chazelle.Core.SweepQuery
public import Chazelle.Core.Facts2

/-!
# The sweep (WP-D), part 7: events (lemma (E), the local cases)

The sweep walks the part of the walk of `C = J.whole` outside the right stretch (the `C₁` part)
and keeps a label (a region of `S₂`) for the current region of `F₂⁺`.  When it crosses a chord `e`
of `F₂⁺` attached on the `C₁` part, the new region is on the other side of `e`:

* `label_above`, `label_below` (**transition across a fused chord**): if `e` is the chord of the
  fusion contained in `c ∈ S₂`, attached at a position of the right stretch (at the endpoint of `c`
  on `C₂`) where no other chord of `F₂⁺` is attached, the region of `F₂⁺` above (below) `e` has as
  label the region of `S₂` above (below) `c` — the region recorded as `up`/`dn` of `c` in the
  normal form of `S₂` (`ChordSidesOK`).
* `no_label_of_bracket` (**brackets**): a region faced between the two attachments of a chord of
  `F₂⁺` whose both attachments lie on the `C₁` part (on the side away from the right stretch) has
  no label: no query in it sees `C₂` (`query_right`), so the sweep need not know a label there.
-/

namespace Chazelle.Core

@[expose] public section

open Set Filter Topology Metric
open Chazelle.Chain (SideAttach sideInArc sidePt sidePrev sideNext sideLeft freeIn regionsIn
  sideKey_inj)
open Chazelle.Visibility (rayPt rayPt_fst rayPt_snd)
open WalkEmbed

namespace Sweep

section Bracket

variable (J : Merge.Junction)

/-- **Brackets have no label.**  Let a chord `e` of `F₂⁺` be attached at two positions of the
`C₁` part (offsets from the base of the right stretch at least the length of the stretch), and let
a non-cut position inside a walk edge, strictly between them in offsets, face the region `G`.
Then `G` has no label. -/
theorem no_label_of_bracket (hP : J.P.Simple) {S₂ : Set (Set Point)}
    (hS₂ : S₂ ⊆ Merge.augChords J.right) (hS₂f : S₂.Finite) {G : Set Point}
    (hG : G ∈ (chainModel J.whole).regions (F₂plus J S₂)) {e : Set Point}
    (he : e ∈ F₂plus J S₂) {pa pb : ℕ} {ta tb : ℝ}
    (hA : SideAttach (chainModel J.whole).W e pa ta) (hB : SideAttach (chainModel J.whole).W e pb tb)
    (hAB : sidePt (chainModel J.whole).W pa ta ≠ sidePt (chainModel J.whole).W pb tb)
    (hAo : ((rL1 J + rL2 J : ℕ) : ℝ) ≤
      off (chainModel J.whole).W.n ((6 + tpos J.whole J.m₁ : ℕ) : ℝ) (pa + ta))
    (hBo : ((rL1 J + rL2 J : ℕ) : ℝ) ≤
      off (chainModel J.whole).W.n ((6 + tpos J.whole J.m₁ : ℕ) : ℝ) (pb + tb))
    {px : ℕ} {tx : ℝ} (hpx : px < (chainModel J.whole).W.n) (htx : tx ∈ Ioo (0 : ℝ) 1)
    (hcx : ¬ (chainModel J.whole).IsCut (F₂plus J S₂) (px + tx))
    (hfx : (chainModel J.whole).Faces px tx G)
    (hbtw : Btw (off (chainModel J.whole).W.n ((6 + tpos J.whole J.m₁ : ℕ) : ℝ) (pa + ta))
      (off (chainModel J.whole).W.n ((6 + tpos J.whole J.m₁ : ℕ) : ℝ) (pb + tb))
      (off (chainModel J.whole).W.n ((6 + tpos J.whole J.m₁ : ℕ) : ℝ) (px + tx))) :
    ∀ V, ¬ RLabel J S₂ G V := by
  rintro V ⟨d, hd, t, ht, hc, hf, -⟩
  have hC := corr_right0 J hP hS₂ hS₂f
  have hn := hC.n_pos
  set n := (chainModel J.whole).W.n with hndef
  set g := 6 + tpos J.whole J.m₁ with hgdef
  have hg : g < n := hC.hg
  have hg0 : (0 : ℝ) ≤ (g : ℝ) := Nat.cast_nonneg _
  have hgn : (g : ℝ) < n := by exact_mod_cast hg
  have hne := (hC.hM.eq_iff_not_separates hC.hF hC.hfin hG hG hpx (Nat.mod_lt _ hn) htx ht hcx
    hc hfx hf).1 rfl e he
  apply hne
  refine ⟨pa, pb, ta, tb, hA, hB, hAB, ?_⟩
  have hk13 := WalkAx.key_ne_of_pt_ne (M := chainModel J.whole) hA hB hAB
  obtain ⟨a0, a1⟩ := Corr.key_mem hA.1 hA.2.1 hA.2.2.1
  obtain ⟨b0, b1⟩ := Corr.key_mem hB.1 hB.2.1 hB.2.2.1
  obtain ⟨x0, x1⟩ := Corr.key_mem hpx htx.1.le htx.2
  obtain ⟨y0, y1⟩ := Corr.key_mem (Nat.mod_lt (g + d) hn) ht.1.le ht.2
  have hoy : off n g (((g + d) % n : ℕ) + t) = d + t := off_key hg (by have := hC.hL; omega)
    ht.1.le ht.2
  have hyrl : (d : ℝ) + t < ((rL1 J + rL2 J : ℕ) : ℝ) := by
    have : (d : ℝ) + 1 ≤ ((rL1 J + rL2 J : ℕ) : ℝ) := by exact_mod_cast hd
    linarith [ht.2]
  have hxy : (px : ℝ) + tx ≠ (((g + d) % n : ℕ) : ℝ) + t := by
    intro h
    have := congrArg (off n g) h
    rw [hoy] at this
    unfold Btw at hbtw
    rcases hbtw with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith
  have hxa : (px : ℝ) + tx ≠ pa + ta := fun h => hcx ⟨e, he, pa, ta, hA, h⟩
  have hxb : (px : ℝ) + tx ≠ pb + tb := fun h => hcx ⟨e, he, pb, tb, hB, h⟩
  have hya : (((g + d) % n : ℕ) : ℝ) + t ≠ pa + ta := fun h => hc ⟨e, he, pa, ta, hA, h⟩
  have hyb : (((g + d) % n : ℕ) : ℝ) + t ≠ pb + tb := fun h => hc ⟨e, he, pb, tb, hB, h⟩
  refine (sep_iff_btw hg0 hgn a0 a1 b0 b1 x0 x1 y0 y1 hk13 hxy hxa hxb hya hyb).2 ?_
  rw [hoy]
  unfold Btw at hbtw ⊢
  constructor
  · intro h1 h2
    rcases h1 with ⟨h7, h8⟩ | ⟨h7, h8⟩ <;> rcases h2 with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
      rcases hbtw with ⟨h5, h6⟩ | ⟨h5, h6⟩ <;> linarith
  · intro h1
    rcases hbtw with ⟨h5, h6⟩ | ⟨h5, h6⟩
    · right; constructor <;> linarith
    · exfalso; apply h1; right; constructor <;> linarith

end Bracket

/-! ## Transition across a fused chord -/

/-- Two horizontal subchords of a horizontal chord through the same endpoint of it are nested. -/
theorem hseg_nested_of_end {y a b y₁ a₁ b₁ y₂ a₂ b₂ : ℝ} (h₁ : a₁ < b₁) (h₂ : a₂ < b₂)
    (hs₁ : Visibility.hseg y₁ a₁ b₁ ⊆ Visibility.hseg y a b)
    (hs₂ : Visibility.hseg y₂ a₂ b₂ ⊆ Visibility.hseg y a b) {w : Point}
    (hw₁ : w ∈ Visibility.hseg y₁ a₁ b₁) (hw₂ : w ∈ Visibility.hseg y₂ a₂ b₂)
    (hwend : w = (a, y) ∨ w = (b, y)) :
    Visibility.hseg y₁ a₁ b₁ ⊆ Visibility.hseg y₂ a₂ b₂ ∨
      Visibility.hseg y₂ a₂ b₂ ⊆ Visibility.hseg y₁ a₁ b₁ := by
  obtain ⟨hy1, ha1, -⟩ : ((a₁, y₁) : Point) ∈ Visibility.hseg y a b := hs₁ ⟨rfl, le_rfl, h₁.le⟩
  obtain ⟨-, -, hb1⟩ : ((b₁, y₁) : Point) ∈ Visibility.hseg y a b := hs₁ ⟨rfl, h₁.le, le_rfl⟩
  obtain ⟨hy2, ha2, -⟩ : ((a₂, y₂) : Point) ∈ Visibility.hseg y a b := hs₂ ⟨rfl, le_rfl, h₂.le⟩
  obtain ⟨-, -, hb2⟩ : ((b₂, y₂) : Point) ∈ Visibility.hseg y a b := hs₂ ⟨rfl, h₂.le, le_rfl⟩
  obtain ⟨hwy1, hwa1, hwb1⟩ := hw₁
  obtain ⟨hwy2, hwa2, hwb2⟩ := hw₂
  simp only at hy1 ha1 hb1 hy2 ha2 hb2
  have hsub : ∀ {u₁ v₁ u₂ v₂ : ℝ}, u₂ ≤ u₁ → v₁ ≤ v₂ →
      Visibility.hseg y u₁ v₁ ⊆ Visibility.hseg y u₂ v₂ := by
    intro u₁ v₁ u₂ v₂ hu hv z ⟨hz1, hz2, hz3⟩
    exact ⟨hz1, by linarith, by linarith⟩
  rw [hy1] at hwy1 ⊢
  rw [hy2] at hwy2 ⊢
  rcases hwend with rfl | rfl <;> simp only at hwy1 hwa1 hwb1 hwy2 hwa2 hwb2
  · have e1 : a₁ = a := le_antisymm hwa1 ha1
    have e2 : a₂ = a := le_antisymm hwa2 ha2
    rcases le_total b₁ b₂ with h | h
    · left; exact hsub (by rw [e1, e2]) h
    · right; exact hsub (by rw [e1, e2]) h
  · have e1 : b₁ = b := le_antisymm hb1 hwb1
    have e2 : b₂ = b := le_antisymm hb2 hwb2
    rcases le_total a₁ a₂ with h | h
    · right; exact hsub h (by rw [e1, e2])
    · left; exact hsub h (by rw [e1, e2])

section Transition

variable (J : Merge.Junction)

/-- Two regions containing the points just above (below) an open point of a chord are equal. -/
theorem region_eq_of_side {M : Model} {F : Set (Set Point)} {U U' : Set Point}
    (hU : U ∈ M.regions F) (hU' : U' ∈ M.regions F) {z : Point} {τ : ℝ}
    (h : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ((z.1, z.2 + τ * δ) : Point) ∈ U)
    (h' : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ((z.1, z.2 + τ * δ) : Point) ∈ U') : U = U' := by
  obtain ⟨δ, h1, h2⟩ := (h.and h').exists
  rw [Chazelle.Chain.regionsIn_eq_component hU h1, Chazelle.Chain.regionsIn_eq_component hU' h2]

/-- **Lemma (E), transition across a fused chord (unique attachment).**  Let `c ∈ S₂` be attached
at the position of the walk of `C₂` corresponding to the position `A` of the right stretch, and
let every chord of `F₂⁺` attached at `A` lie in `c`.  Then the chord `e` of `F₂⁺` attached at `A`
(the piece of `c` seen from its endpoint) is contained in `c`, and the region of `F₂⁺` above
(below) `e` has as label the region of `S₂` above (below) `c`. -/
theorem label_side (hP : J.P.Simple) {Q : Polygon}
    {S₂ : Set (Set Point)} (hS₂ : (chainModel J.right).ChordFamily Q S₂)
    (hF : (chainModel J.whole).ChordFamily Q (F₂plus J S₂)) {c : Set Point} (hc : c ∈ S₂)
    {d : ℕ} (hd : d < rL1 J + rL2 J) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1)
    (hsec : t = 0 → d ≠ 0 ∧ d ≠ rL1 J)
    (hA₂ : SideAttach (chainModel J.right).W c
      ((6 + tpos J.right 0 + dq (rL1 J) (rδ J) d) % (chainModel J.right).W.n) t)
    (huniq : ∀ e ∈ F₂plus J S₂, SideAttach (chainModel J.whole).W e
      ((6 + tpos J.whole J.m₁ + d) % (chainModel J.whole).W.n) t → e ⊆ c) :
    ∃ e ∈ F₂plus J S₂, e ⊆ c ∧ SideAttach (chainModel J.whole).W e
        ((6 + tpos J.whole J.m₁ + d) % (chainModel J.whole).W.n) t ∧
      (∀ G V, G ∈ (chainModel J.whole).regions (F₂plus J S₂) →
        V ∈ (chainModel J.right).regions S₂ → (chainModel J.whole).AboveOf e G →
        (chainModel J.right).AboveOf c V → RLabel J S₂ G V) ∧
      (∀ G V, G ∈ (chainModel J.whole).regions (F₂plus J S₂) →
        V ∈ (chainModel J.right).regions S₂ → (chainModel J.whole).BelowOf e G →
        (chainModel J.right).BelowOf c V → RLabel J S₂ G V) := by
  have hC := corr_right0 J hP hS₂.2.1 hS₂.1
  set W := (chainModel J.whole).W with hWdef
  set W₂ := (chainModel J.right).W with hW₂def
  set P := (6 + tpos J.whole J.m₁ + d) % W.n with hPdef
  set P₂ := (6 + tpos J.right 0 + dq (rL1 J) (rδ J) d) % W₂.n with hP₂def
  obtain ⟨e, he, hec, hwe, heA⟩ := hC.transfer hd ht0 ht1 hsec hc hA₂
  refine ⟨e, he, hec, heA, ?_⟩
  set w := sidePt W P t with hwdef
  have hw₂ : sidePt W₂ P₂ t = w := (hC.sidePt_eq hd t).symm
  have hwD₂ : w ∉ J.right.dom := by
    rw [← hw₂]; exact hC.hM₂.trace _ (Nat.mod_lt _ hC.n₂_pos) t ht0 ht1.le
  -- the parameters of `c` and `e`
  obtain ⟨y, a, b, hH, hytop, hcdef, -, -⟩ := Merge.augChords_spec (hS₂.2.1 hc)
  have hwc : w ∈ c := by rw [← hw₂]; exact hA₂.2.2.2.1
  have hwend : w = (a, y) ∨ w = (b, y) := by
    rw [hcdef] at hwc
    obtain ⟨hq2, hqa, hqb⟩ := hwc
    rcases hqa.lt_or_eq with h1 | h1
    · rcases hqb.lt_or_eq with h2 | h2
      · exact absurd (show w ∈ J.right.dom by
          rw [show w = (w.1, y) from Prod.ext rfl hq2]
          exact hH.open_mem w.1 h1 h2) hwD₂
      · right; exact Prod.ext h2 hq2
    · left; exact Prod.ext h1.symm hq2
  -- `e` is the only chord of `F₂⁺` attached at `A`
  have heuniq : ∀ e' ∈ F₂plus J S₂, SideAttach W e' P t → e' = e := by
    intro e' he' hA'
    have hec' := huniq e' he' hA'
    obtain ⟨y₁, a₁, b₁, hH₁, -, rfl⟩ := F₂plus_subset J hS₂.2.1 he
    obtain ⟨y₂, a₂, b₂, hH₂, -, rfl⟩ := F₂plus_subset J hS₂.2.1 he'
    rw [hcdef] at hec hec'
    rcases hseg_nested_of_end hH₁.lt hH₂.lt hec hec' hwe hA'.2.2.2.1 hwend with h | h
    · exact (augChords_nest (F₂plus_subset J hS₂.2.1 he) (F₂plus_subset J hS₂.2.1 he') h).symm
    · exact augChords_nest (F₂plus_subset J hS₂.2.1 he') (F₂plus_subset J hS₂.2.1 he) h
  -- `c` is the only chord of `S₂` attached at the corresponding position
  have hcuniq : ∀ c' ∈ S₂, SideAttach W₂ c' P₂ t → c' = c := by
    intro c' hc' hA'
    obtain ⟨e', he', hec', -, hA'e⟩ := hC.transfer hd ht0 ht1 hsec hc' hA'
    have he'c := huniq e' he' hA'e
    obtain ⟨y₁, a₁, b₁, hH₁, -, rfl⟩ := F₂plus_subset J hS₂.2.1 he'
    obtain ⟨y', a', b', hH', -, rfl, -, -⟩ := Merge.augChords_spec (hS₂.2.1 hc')
    have hab := hH₁.lt
    have hm : (((a₁ + b₁) / 2, y₁) : Point) ∈ Visibility.hseg y₁ a₁ b₁ :=
      ⟨rfl, by simp only; linarith, by simp only; linarith⟩
    have hmc := he'c hm
    have hmc' := hec' hm
    rw [hcdef] at hmc he'c ⊢
    rcases Chain.hchordIn_inter hH' hH hmc' hmc with ⟨rfl, rfl, rfl⟩ | ⟨-, h1⟩
    · rfl
    · exfalso
      rcases h1 with h1 | h1
      · have hq := he'c (show ((a₁, y₁) : Point) ∈ Visibility.hseg y₁ a₁ b₁ from
          ⟨rfl, le_rfl, hab.le⟩)
        obtain ⟨-, hq, -⟩ := hq
        have := congrArg Prod.fst h1
        simp only at this hq
        linarith
      · have hq := he'c (show ((b₁, y₁) : Point) ∈ Visibility.hseg y₁ a₁ b₁ from
          ⟨rfl, hab.le, le_rfl⟩)
        obtain ⟨-, -, hq⟩ := hq
        have := congrArg Prod.fst h1
        simp only at this hq
        linarith
  -- the sides of the attachments
  have hGM : GoodModel (chainModel J.whole) := Or.inl ⟨J.whole, hP, rfl⟩
  have hGM₂ : GoodModel (chainModel J.right) := Or.inl ⟨J.right, hP, rfl⟩
  obtain ⟨U, V, hU, hV, -, ⟨δ, hδ, hfac⟩, hleft, hright⟩ :=
    upSide _ Q _ hGM hF e he P t heA heuniq
  obtain ⟨U₂, V₂, hU₂, hV₂, -, ⟨δ₂, hδ₂, hfac₂⟩, hleft₂, hright₂⟩ :=
    upSide _ Q _ hGM₂ hS₂ c hc P₂ t hA₂ hcuniq
  have hafter := fun p' t' hp h0 h1 h => (hfac p' t' hp h0 h1).1 h
  have hbefore := fun p' t' hp h0 h1 h => (hfac p' t' hp h0 h1).2 h
  have hafter₂ := fun p' t' hp h0 h1 h => (hfac₂ p' t' hp h0 h1).1 h
  have hbefore₂ := fun p' t' hp h0 h1 h => (hfac₂ p' t' hp h0 h1).2 h
  have hwl : Geometry.lerp ((chainModel J.whole).wa P) ((chainModel J.whole).wb P) t = w := rfl
  have hwl₂ : Geometry.lerp ((chainModel J.right).wa P₂) ((chainModel J.right).wb P₂) t = w :=
    hw₂
  rw [hwl] at hleft hright
  rw [hwl₂] at hleft₂ hright₂
  -- a point of the open part of `e`
  obtain ⟨y₁, a₁, b₁, hH₁, -, hedef⟩ := F₂plus_subset J hS₂.2.1 he
  have hmid : (((a₁ + b₁) / 2, y₁) : Point) ∈ e := by
    rw [hedef]; have := hH₁.lt; exact ⟨rfl, by simp only; linarith, by simp only; linarith⟩
  have hmidD : (((a₁ + b₁) / 2, y₁) : Point) ∈ J.whole.dom :=
    hH₁.open_mem _ (by linarith [hH₁.lt]) (by linarith [hH₁.lt])
  have hmidc : (((a₁ + b₁) / 2, y₁) : Point) ∈ c := hec hmid
  have hmidD₂ : (((a₁ + b₁) / 2, y₁) : Point) ∈ J.right.dom := by
    rw [hcdef] at hmidc
    obtain ⟨-, h1, h2⟩ := hmidc
    have hne1 : a < (a₁ + b₁) / 2 := by
      rcases h1.lt_or_eq with h | h
      · exact h
      · exfalso
        -- then `a₁ < a`, impossible as `e ⊆ c`
        have hq := hec (show ((a₁, y₁) : Point) ∈ e by
          rw [hedef]; exact ⟨rfl, le_rfl, hH₁.lt.le⟩)
        rw [hcdef] at hq
        obtain ⟨-, hq, -⟩ := hq
        simp only at hq h
        linarith [hH₁.lt]
    have hne2 : (a₁ + b₁) / 2 < b := by
      rcases h2.lt_or_eq with h | h
      · exact h
      · exfalso
        have hq := hec (show ((b₁, y₁) : Point) ∈ e by
          rw [hedef]; exact ⟨rfl, hH₁.lt.le, le_rfl⟩)
        rw [hcdef] at hq
        obtain ⟨-, -, hq⟩ := hq
        simp only at hq h
        linarith [hH₁.lt]
    have hy₁ : y₁ = y := by
      have := hec hmid
      rw [hcdef] at this
      exact this.1
    rw [hy₁]
    exact hH.open_mem _ hne1 hne2
  -- `RLabel` from facing positions just after or just before `A`
  have hPn : P < W.n := Nat.mod_lt _ hC.n_pos
  have hP₂n : P₂ < W₂.n := Nat.mod_lt _ hC.n₂_pos
  have hM := hC.hM
  have hFs' : F₂plus J S₂ ⊆ (chainModel J.whole).Adm := hC.hF
  have hFf := hC.hfin
  have hwy : w.2 = y := by rcases hwend with h | h <;> rw [h]
  have hPpos : 1 ≤ P := by
    by_contra hP0
    have hP0' : P = 0 := by omega
    have h0 := (J.whole.sidePt_box J.whole.sideBeta t).1
    have h1 : w = (J.whole.top.1 + t * (-J.whole.radius - J.whole.top.1), J.whole.radius) := by
      rw [hwdef, hP0']; try exact h0
    have hy : w.2 = J.whole.radius := by rw [h1]
    have := J.whole.top_snd_lt_radius
    have := J.right_top_le
    linarith
  have hP₂pos : 1 ≤ P₂ := by
    by_contra hP0
    have hP0' : P₂ = 0 := by omega
    have h0 := (J.right.sidePt_box J.right.sideBeta t).1
    have h1 : w = (J.right.top.1 + t * (-J.right.radius - J.right.top.1), J.right.radius) := by
      rw [← hw₂, hP0']; try exact h0
    have hy : w.2 = J.right.radius := by rw [h1]
    have := J.right.top_snd_lt_radius
    linarith
  have hafterL : ∀ G' V', (∀ s, 0 < s → s < δ → t + s < 1 → (chainModel J.whole).Faces P (t + s) G') →
      (∀ s, 0 < s → s < δ₂ → t + s < 1 → (chainModel J.right).Faces P₂ (t + s) V') →
      RLabel J S₂ G' V' := by
    intro G' V' h1 h2
    obtain ⟨s, hnc, hs⟩ := ((eventually_not_cut_after hM hFs' hFf ((P : ℝ) + t)).and
      (Ioo_mem_nhdsGT (show (0 : ℝ) < min (min δ δ₂) (1 - t) from
        lt_min (lt_min hδ hδ₂) (by linarith)))).exists
    have hs1 : s < δ := lt_of_lt_of_le hs.2 ((min_le_left _ _).trans (min_le_left _ _))
    have hs2 : s < δ₂ := lt_of_lt_of_le hs.2 ((min_le_left _ _).trans (min_le_right _ _))
    have hs3 : t + s < 1 := by linarith [lt_of_lt_of_le hs.2 (min_le_right _ _)]
    refine ⟨d, hd, t + s, ⟨by linarith [hs.1], hs3⟩, ?_, h1 s hs.1 hs1 hs3, h2 s hs.1 hs2 hs3⟩
    rw [show ((P : ℝ) + (t + s)) = (P : ℝ) + t + s by ring]
    exact hnc
  have hbeforeL : ∀ G' V',
      (∀ (p' : ℕ) (t' : ℝ), p' < W.n → 0 < t' → t' < 1 →
        ((0 < (P + t) - ((p' : ℝ) + t') ∧ (P + t) - ((p' : ℝ) + t') < δ) ∨
          (0 < (P + t) + W.n - ((p' : ℝ) + t') ∧ (P + t) + W.n - ((p' : ℝ) + t') < δ)) →
        (chainModel J.whole).Faces p' t' G') →
      (∀ (p' : ℕ) (t' : ℝ), p' < W₂.n → 0 < t' → t' < 1 →
        ((0 < (P₂ + t) - ((p' : ℝ) + t') ∧ (P₂ + t) - ((p' : ℝ) + t') < δ₂) ∨
          (0 < (P₂ + t) + W₂.n - ((p' : ℝ) + t') ∧ (P₂ + t) + W₂.n - ((p' : ℝ) + t') < δ₂)) →
        (chainModel J.right).Faces p' t' V') →
      RLabel J S₂ G' V' := by
    intro G' V' h1 h2
    rcases ht0.lt_or_eq with htpos | ht00
    · obtain ⟨s, hnc, hs⟩ := ((eventually_not_cut_before hM hFs' hFf ((P : ℝ) + t)).and
        (Ioo_mem_nhdsGT (show (0 : ℝ) < min (min δ δ₂) t from
          lt_min (lt_min hδ hδ₂) htpos))).exists
      have hs1 : s < δ := lt_of_lt_of_le hs.2 ((min_le_left _ _).trans (min_le_left _ _))
      have hs2 : s < δ₂ := lt_of_lt_of_le hs.2 ((min_le_left _ _).trans (min_le_right _ _))
      have hs3 : s < t := lt_of_lt_of_le hs.2 (min_le_right _ _)
      refine ⟨d, hd, t - s, ⟨by linarith, by linarith [hs.1]⟩, ?_, ?_, ?_⟩
      · rw [show ((P : ℝ) + (t - s)) = (P : ℝ) + t - s by ring]; exact hnc
      · exact h1 P (t - s) hPn (by linarith) (by linarith [hs.1])
          (Or.inl ⟨by linarith [hs.1], by linarith⟩)
      · exact h2 P₂ (t - s) hP₂n (by linarith) (by linarith [hs.1])
          (Or.inl ⟨by linarith [hs.1], by linarith⟩)
    · subst ht00
      obtain ⟨hd0, hdL⟩ := hsec rfl
      obtain ⟨s, hnc, hs⟩ := ((eventually_not_cut_before hM hFs' hFf ((P : ℝ) + 0)).and
        (Ioo_mem_nhdsGT (show (0 : ℝ) < min (min δ δ₂) 1 from
          lt_min (lt_min hδ hδ₂) one_pos))).exists
      have hs1 : s < δ := lt_of_lt_of_le hs.2 ((min_le_left _ _).trans (min_le_left _ _))
      have hs2 : s < δ₂ := lt_of_lt_of_le hs.2 ((min_le_left _ _).trans (min_le_right _ _))
      have hs3 : s < 1 := lt_of_lt_of_le hs.2 (min_le_right _ _)
      have hn0 : 0 < W.n := hC.n_pos
      have hPm : (6 + tpos J.whole J.m₁ + (d - 1)) % W.n = P - 1 := by
        rw [← mod_pred_mod hn0 _ (show 1 ≤ d by omega)]
        exact prev_mod hPn hPpos
      have hdq1 : dq (rL1 J) (rδ J) (d - 1) = dq (rL1 J) (rδ J) d - 1 := by
        unfold dq; split_ifs <;> omega
      have hdq0 : 1 ≤ dq (rL1 J) (rδ J) d := by unfold dq; split_ifs <;> omega
      have hPm₂ : (6 + tpos J.right 0 + dq (rL1 J) (rδ J) (d - 1)) % W₂.n = P₂ - 1 := by
        rw [hdq1, ← mod_pred_mod hC.n₂_pos _ hdq0]
        exact prev_mod hP₂n hP₂pos
      have hc1 : ((P - 1 : ℕ) : ℝ) = (P : ℝ) - 1 := by rw [Nat.cast_sub hPpos]; simp
      have hc2 : ((P₂ - 1 : ℕ) : ℝ) = (P₂ : ℝ) - 1 := by rw [Nat.cast_sub hP₂pos]; simp
      refine ⟨d - 1, by omega, 1 - s, ⟨by linarith, by linarith [hs.1]⟩, ?_, ?_, ?_⟩
      · rw [hPm, hc1, show (P : ℝ) - 1 + (1 - s) = (P : ℝ) + 0 - s by ring]; exact hnc
      · rw [hPm]
        exact h1 (P - 1) (1 - s) (by omega) (by linarith) (by linarith [hs.1])
          (Or.inl ⟨by rw [hc1]; linarith [hs.1], by rw [hc1]; linarith⟩)
      · rw [hPm₂]
        exact h2 (P₂ - 1) (1 - s) (by omega) (by linarith) (by linarith [hs.1])
          (Or.inl ⟨by rw [hc2]; linarith [hs.1], by rw [hc2]; linarith⟩)
  have hafterW : ∀ s, 0 < s → s < δ → t + s < 1 → (chainModel J.whole).Faces P (t + s) U :=
    fun s h0 h1 h2 => hafter P (t + s) hPn (by linarith) h2
      (Or.inl ⟨by push_cast; linarith, by push_cast; linarith⟩)
  have hafterW₂ : ∀ s, 0 < s → s < δ₂ → t + s < 1 → (chainModel J.right).Faces P₂ (t + s) U₂ :=
    fun s h0 h1 h2 => hafter₂ P₂ (t + s) hP₂n (by linarith) h2
      (Or.inl ⟨by push_cast; linarith, by push_cast; linarith⟩)
  -- orientation
  rcases hwend with hwa | hwb
  · -- `w` is the left endpoint: after = below, before = above
    have hl₂ : ∀ z ∈ c, w.1 ≤ z.1 := by
      intro z hz; rw [hcdef] at hz; rw [hwa]; exact hz.2.1
    have hl : ∀ z ∈ e, w.1 ≤ z.1 := fun z hz => hl₂ z (hec hz)
    obtain ⟨hbU, haV⟩ := hleft hl
    obtain ⟨hbU₂, haV₂⟩ := hleft₂ hl₂
    refine ⟨fun G V' hG hV' hGa hVa => ?_, fun G V' hG hV' hGb hVb => ?_⟩
    · have e1 : G = V := region_eq_of_side hG hV (z := ((a₁ + b₁) / 2, y₁)) (τ := 1)
        (by simpa using hGa _ hmid hmidD) (by simpa using haV _ hmid hmidD)
      have e2 : V' = V₂ := region_eq_of_side hV' hV₂ (z := ((a₁ + b₁) / 2, y₁)) (τ := 1)
        (by simpa using hVa _ hmidc hmidD₂) (by simpa using haV₂ _ hmidc hmidD₂)
      rw [e1, e2]
      exact hbeforeL V V₂ hbefore hbefore₂
    · have e1 : G = U := region_eq_of_side hG hU (z := ((a₁ + b₁) / 2, y₁)) (τ := -1)
        (by simpa [sub_eq_add_neg] using hGb _ hmid hmidD)
        (by simpa [sub_eq_add_neg] using hbU _ hmid hmidD)
      have e2 : V' = U₂ := region_eq_of_side hV' hU₂ (z := ((a₁ + b₁) / 2, y₁)) (τ := -1)
        (by simpa [sub_eq_add_neg] using hVb _ hmidc hmidD₂)
        (by simpa [sub_eq_add_neg] using hbU₂ _ hmidc hmidD₂)
      rw [e1, e2]
      exact hafterL U U₂ hafterW hafterW₂
  · -- `w` is the right endpoint: after = above, before = below
    have hr₂ : ∀ z ∈ c, z.1 ≤ w.1 := by
      intro z hz; rw [hcdef] at hz; rw [hwb]; exact hz.2.2
    have hr : ∀ z ∈ e, z.1 ≤ w.1 := fun z hz => hr₂ z (hec hz)
    obtain ⟨haU, hbV⟩ := hright hr
    obtain ⟨haU₂, hbV₂⟩ := hright₂ hr₂
    refine ⟨fun G V' hG hV' hGa hVa => ?_, fun G V' hG hV' hGb hVb => ?_⟩
    · have e1 : G = U := region_eq_of_side hG hU (z := ((a₁ + b₁) / 2, y₁)) (τ := 1)
        (by simpa using hGa _ hmid hmidD) (by simpa using haU _ hmid hmidD)
      have e2 : V' = U₂ := region_eq_of_side hV' hU₂ (z := ((a₁ + b₁) / 2, y₁)) (τ := 1)
        (by simpa using hVa _ hmidc hmidD₂) (by simpa using haU₂ _ hmidc hmidD₂)
      rw [e1, e2]
      exact hafterL U U₂ hafterW hafterW₂
    · have e1 : G = V := region_eq_of_side hG hV (z := ((a₁ + b₁) / 2, y₁)) (τ := -1)
        (by simpa [sub_eq_add_neg] using hGb _ hmid hmidD)
        (by simpa [sub_eq_add_neg] using hbV _ hmid hmidD)
      have e2 : V' = V₂ := region_eq_of_side hV' hV₂ (z := ((a₁ + b₁) / 2, y₁)) (τ := -1)
        (by simpa [sub_eq_add_neg] using hVb _ hmidc hmidD₂)
        (by simpa [sub_eq_add_neg] using hbV₂ _ hmidc hmidD₂)
      rw [e1, e2]
      exact hbeforeL V V₂ hbefore hbefore₂

/-- A region containing the points just above (below) a point of a chord in the domain touches
the chord (it is an exit chord of the region). -/
theorem touches_of_side {D : Set Point} {c U : Set Point} {z : Point} (hz : z ∈ c) (hzD : z ∈ D)
    {τ : ℝ} (h : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ((z.1, z.2 + τ * δ) : Point) ∈ U) :
    Chazelle.Chain.TouchesIn D c U := by
  refine ⟨z, ⟨hz, hzD⟩, ?_⟩
  have hlim : Tendsto (fun δ : ℝ => ((z.1, z.2 + τ * δ) : Point)) (𝓝[>] (0 : ℝ)) (𝓝 z) := by
    have hc : Continuous (fun δ : ℝ => ((z.1, z.2 + τ * δ) : Point)) := by fun_prop
    have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simpa using this
  exact mem_closure_of_tendsto hlim h

end Transition

end Sweep

end

end Chazelle.Core
