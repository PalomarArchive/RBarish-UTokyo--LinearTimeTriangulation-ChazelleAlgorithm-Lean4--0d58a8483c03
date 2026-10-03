module

public import Chazelle.Core.SweepEventL
public import Chazelle.Core.SweepChain

/-!
# The sweep (WP-D), mirror part 8: chains of chords (left side)

Mirror (sweep with `i = 1`, generated from `SweepChain.lean` by exchanging the roles of `C₁` and `C₂`).
-/

namespace Chazelle.Core

@[expose] public section

open Set Filter Topology Metric
open Chazelle.Chain (SideAttach sideInArc sidePt sidePrev sideNext sideLeft freeIn regionsIn
  sideKey_inj)
open Chazelle.Visibility (rayPt rayPt_fst rayPt_snd)
open Chazelle.Jordan (offset)
open Chazelle.Geometry (lerp)
open WalkEmbed

namespace Sweep

/-! ## Junction facts for the chains -/

section JunctionFacts

variable (J : Merge.Junction)

/-- **`LLabel` from the positions just after a position of the right stretch.** -/
theorem rlabel_afterL (hP : J.P.Simple) (hT1 : TopStrict J.left) {S₁ : Set (Set Point)}
    (hS₁ : S₁ ⊆ Merge.augChords J.left) (hS₁f : S₁.Finite) {d : ℕ} (hd : d < lL1 J + lL2 J)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) {G V : Set Point}
    (hW : AfterFaces (chainModel J.whole)
      ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) + d) % (chainModel J.whole).W.n) t G)
    (hW₂ : AfterFaces (chainModel J.left)
      ((6 + tpos J.left J.m₁ + dq (lL1 J) (lδ J) d) % (chainModel J.left).W.n) t V) :
    LLabel J S₁ G V := by
  have hC := corr_left J hP hT1 hS₁ hS₁f
  obtain ⟨δ, hδ, h1⟩ := hW
  obtain ⟨δ₂, hδ₂, h2⟩ := hW₂
  obtain ⟨s, hnc, hs⟩ := ((eventually_not_cut_after hC.hM hC.hF hC.hfin
    ((((6 + tpos J.whole (J.m₁ + 2 * J.m₂) + d) % (chainModel J.whole).W.n : ℕ) : ℝ) + t)).and
    (Ioo_mem_nhdsGT (show (0 : ℝ) < min (min δ δ₂) (1 - t) from
      lt_min (lt_min hδ hδ₂) (by linarith)))).exists
  have hs1 : s < δ := lt_of_lt_of_le hs.2 ((min_le_left _ _).trans (min_le_left _ _))
  have hs2 : s < δ₂ := lt_of_lt_of_le hs.2 ((min_le_left _ _).trans (min_le_right _ _))
  have hs3 : t + s < 1 := by linarith [lt_of_lt_of_le hs.2 (min_le_right _ _)]
  refine ⟨d, hd, t + s, ⟨by linarith [hs.1], hs3⟩, ?_, h1 s hs.1 hs1 hs3, h2 s hs.1 hs2 hs3⟩
  rw [← add_assoc]; exact hnc

/-- **`LLabel` from the positions just before a position of the right stretch.** -/
theorem rlabel_beforeL (hP : J.P.Simple) (hT1 : TopStrict J.left) {S₁ : Set (Set Point)}
    (hS₁ : S₁ ⊆ Merge.augChords J.left) (hS₁f : S₁.Finite) {d : ℕ} (hd : d < lL1 J + lL2 J)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) (hsec : t = 0 → d ≠ 0 ∧ d ≠ lL1 J) {G V : Set Point}
    (hW : BeforeFaces (chainModel J.whole)
      ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) + d) % (chainModel J.whole).W.n) t G)
    (hW₂ : BeforeFaces (chainModel J.left)
      ((6 + tpos J.left J.m₁ + dq (lL1 J) (lδ J) d) % (chainModel J.left).W.n) t V) :
    LLabel J S₁ G V := by
  have hC := corr_left J hP hT1 hS₁ hS₁f
  obtain ⟨δ, hδ, h1a, h1b⟩ := hW
  obtain ⟨δ₂, hδ₂, h2a, h2b⟩ := hW₂
  rcases ht0.lt_or_eq with htpos | ht00
  · obtain ⟨s, hnc, hs⟩ := ((eventually_not_cut_before hC.hM hC.hF hC.hfin
      ((((6 + tpos J.whole (J.m₁ + 2 * J.m₂) + d) % (chainModel J.whole).W.n : ℕ) : ℝ) + t)).and
      (Ioo_mem_nhdsGT (show (0 : ℝ) < min (min δ δ₂) t from
        lt_min (lt_min hδ hδ₂) htpos))).exists
    have hs1 : s < δ := lt_of_lt_of_le hs.2 ((min_le_left _ _).trans (min_le_left _ _))
    have hs2 : s < δ₂ := lt_of_lt_of_le hs.2 ((min_le_left _ _).trans (min_le_right _ _))
    have hs3 : s < t := lt_of_lt_of_le hs.2 (min_le_right _ _)
    refine ⟨d, hd, t - s, ⟨by linarith, by linarith [hs.1]⟩, ?_, h1a htpos s hs.1 hs1 hs3,
      h2a htpos s hs.1 hs2 hs3⟩
    rw [show ((((6 + tpos J.whole (J.m₁ + 2 * J.m₂) + d) % (chainModel J.whole).W.n : ℕ) : ℝ) + (t - s)) =
      (((6 + tpos J.whole (J.m₁ + 2 * J.m₂) + d) % (chainModel J.whole).W.n : ℕ) : ℝ) + t - s by ring]
    exact hnc
  · subst ht00
    obtain ⟨hd0, -⟩ := hsec rfl
    have hn0 : 0 < (chainModel J.whole).W.n := hC.n_pos
    have hn₂ : 0 < (chainModel J.left).W.n := hC.n₂_pos
    set P := (6 + tpos J.whole (J.m₁ + 2 * J.m₂) + d) % (chainModel J.whole).W.n with hPdef
    set P' := (P + (chainModel J.whole).W.n - 1) % (chainModel J.whole).W.n with hP'def
    have hPm : (6 + tpos J.whole (J.m₁ + 2 * J.m₂) + (d - 1)) % (chainModel J.whole).W.n = P' := by
      rw [hP'def, hPdef, mod_pred_mod hn0 _ (show 1 ≤ d by omega)]
    have hdq0 : 1 ≤ dq (lL1 J) (lδ J) d := by unfold dq; split_ifs <;> omega
    have hdq1 : dq (lL1 J) (lδ J) (d - 1) = dq (lL1 J) (lδ J) d - 1 := by
      have := (hsec rfl).2; unfold dq; split_ifs <;> omega
    have hPm₂ : (6 + tpos J.left J.m₁ + dq (lL1 J) (lδ J) (d - 1)) % (chainModel J.left).W.n =
        ((6 + tpos J.left J.m₁ + dq (lL1 J) (lδ J) d) % (chainModel J.left).W.n +
          (chainModel J.left).W.n - 1) % (chainModel J.left).W.n := by
      rw [hdq1, mod_pred_mod hn₂ _ hdq0]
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

/-- **The shared vertex is outside the right stretch** (in offsets). -/
theorem off_shared_outL (hP : J.P.Simple) (hT1 : TopStrict J.left) {S₁ : Set (Set Point)}
    (hS₁ : S₁ ⊆ Merge.augChords J.left) (hS₁f : S₁.Finite) {p : ℕ}
    (hp : p < (chainModel J.whole).W.n) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1)
    (hv : sidePt (chainModel J.whole).W p t = J.shared) :
    ¬ (0 < off (chainModel J.whole).W.n ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) : ℕ) : ℝ) (p + t) ∧
      off (chainModel J.whole).W.n ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) : ℕ) : ℝ) (p + t) <
        ((lL1 J + lL2 J : ℕ) : ℝ)) := by
  rintro ⟨h0, hL⟩
  have hC := corr_left J hP hT1 hS₁ hS₁f
  obtain ⟨hpd, hoff⟩ := hC.decomp hp ht0 ht1
  set d := dOf (chainModel J.whole).W.n (6 + tpos J.whole (J.m₁ + 2 * J.m₂)) p with hddef
  rw [hoff] at h0 hL
  have hdL : d < lL1 J + lL2 J := by
    have : (d : ℝ) < ((lL1 J + lL2 J : ℕ) : ℝ) := by linarith
    exact_mod_cast this
  have hpt := hC.sidePt_eq hdL t
  rw [hpd] at hpt
  rw [hpt] at hv
  apply hC.noV _ (Nat.mod_lt _ hC.n₂_pos) t ht0 ht1
  · rw [hC.off_M₂ hdL ht0 ht1]
    have : d ≤ dq (lL1 J) (lδ J) d := by unfold dq; split_ifs <;> omega
    have : (d : ℝ) ≤ dq (lL1 J) (lδ J) d := by exact_mod_cast this
    linarith
  · rw [hC.off_M₂ hdL ht0 ht1]
    have h1 : dq (lL1 J) (lδ J) d + 1 ≤ lL1 J + lδ J + lL2 J := by
      have := hC.dq_lt hdL; have := hC.hL₂; unfold dq at *; split_ifs at * <;> omega
    have h2 : ((dq (lL1 J) (lδ J) d : ℕ) : ℝ) + 1 ≤ ((lL1 J + lδ J + lL2 J : ℕ) : ℝ) := by
      exact_mod_cast h1
    push_cast at h2 ⊢
    linarith
  · rw [hv]; exact (left_vtx0 J).symm

/-- **In case G the points of the right stretch are points of `C₁`.** -/
theorem pt_mem_left_set (hP : J.P.Simple) (hT1 : TopStrict J.left) {S₁ : Set (Set Point)}
    (hS₁ : S₁ ⊆ Merge.augChords J.left) (hS₁f : S₁.Finite) (hδ : 0 < lδ J) {d : ℕ}
    (hd : d < lL1 J + lL2 J) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    sidePt (chainModel J.whole).W ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) + d) % (chainModel J.whole).W.n) t ∈
      J.left.set := by
  have hC := corr_left J hP hT1 hS₁ hS₁f
  rw [hC.sidePt_eq hd t]
  have hn₂ := cm_n J.left
  have hτ' := tpos_lt J.left J.m₁
  have hm2 : J.left.m = J.m₁ := rfl
  have hG : lL1 J = 2 * J.left.m - tpos J.left J.m₁ ∧ lδ J = 7 ∧
      lL2 J = 2 * J.m₁ - (2 * J.left.m - tpos J.left J.m₁) := by
    unfold lL1 lδ lL2 at *; split_ifs at * <;> first | omega | exact ⟨rfl, rfl, rfl⟩
  obtain ⟨h1, h2, h3⟩ := hG
  obtain ⟨i, hi, hq⟩ : ∃ i, i < 2 * J.left.m ∧
      (6 + tpos J.left J.m₁ + dq (lL1 J) (lδ J) d) % (chainModel J.left).W.n = i + 6 := by
    unfold dq
    rw [hn₂, h1, h2]
    split_ifs with hdl
    · exact ⟨tpos J.left J.m₁ + d, by omega, by rw [Nat.mod_eq_of_lt (by omega)]; ring⟩
    · refine ⟨d - (2 * J.left.m - tpos J.left J.m₁), by omega, ?_⟩
      rw [show 6 + tpos J.left J.m₁ + (d + 7) = (d - (2 * J.left.m - tpos J.left J.m₁) + 6) +
        (2 * J.left.m + 7) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  rw [hq]
  exact J.left.sideWalk_tour_pt_mem _ hi.le (fun h => by omega) ht0 ht1

/-- **A chord of `S₁` containing a chord of `F₂⁺` attached at a position of the right stretch is
attached at the corresponding position of the walk of `C₁`.** -/
theorem attach_counterpartL (hP : J.P.Simple) (hT1 : TopStrict J.left) {S₁ : Set (Set Point)}
    (hS₁ : S₁ ⊆ Merge.augChords J.left) (hS₁f : S₁.Finite) {d : ℕ} (hd : d < lL1 J + lL2 J)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) (hsec : t = 0 → d ≠ 0 ∧ d ≠ lL1 J)
    {f c : Set Point} (hf : f ∈ F₁plus J S₁) (hc : c ∈ S₁) (hfc : f ⊆ c)
    (hfA : SideAttach (chainModel J.whole).W f
      ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) + d) % (chainModel J.whole).W.n) t) :
    SideAttach (chainModel J.left).W c
      ((6 + tpos J.left J.m₁ + dq (lL1 J) (lδ J) d) % (chainModel J.left).W.n) t := by
  have hC := corr_left J hP hT1 hS₁ hS₁f
  set w := sidePt (chainModel J.whole).W ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) + d) %
    (chainModel J.whole).W.n) t with hwdef
  have hw₂ := (hC.sidePt_eq hd t).symm
  rw [← hwdef] at hw₂
  have hwD₂ : w ∉ J.left.dom := by
    rw [← hw₂]; exact hC.hM₂.trace _ (Nat.mod_lt _ hC.n₂_pos) t ht0 ht1.le
  obtain ⟨y, a, b, hH, -, hcdef, -, -⟩ := Merge.augChords_spec (hS₁ hc)
  obtain ⟨y₁, a₁, b₁, hH₁, -, hfdef⟩ := F₁plus_subset J hS₁ hf
  have hwf : w ∈ f := hfA.2.2.2.1
  have hwc : w ∈ c := hfc hwf
  obtain ⟨rf, hrf, hlf⟩ := hfA.2.2.2.2
  have hsecEq := hC.sideLeft_eq hd hsec
  have hab₁ := hH₁.lt
  refine ⟨Nat.mod_lt _ hC.n₂_pos, ht0, ht1, by rw [hw₂]; exact hwc, min rf (b₁ - a₁),
    lt_min hrf (by linarith), fun x hx hxne hxd => ?_⟩
  rw [hw₂] at hxne hxd
  rw [← hsecEq]
  refine hlf x ?_ hxne (lt_of_lt_of_le hxd (min_le_left _ _))
  have hxd' : dist x w < b₁ - a₁ := lt_of_lt_of_le hxd (min_le_right _ _)
  have hx1 : |x.1 - w.1| < b₁ - a₁ := by
    have := (le_max_left _ _).trans_lt (show max (dist x.1 w.1) (dist x.2 w.2) < b₁ - a₁ by
      rw [← Prod.dist_eq]; exact hxd')
    rwa [Real.dist_eq] at this
  rw [hfdef] at hwf hfc ⊢
  rw [hcdef] at hwc hfc hx
  obtain ⟨hwy₁, hwa₁, hwb₁⟩ := hwf
  obtain ⟨hwy, hwa, hwb⟩ := hwc
  obtain ⟨hxy, hxa, hxb⟩ := hx
  obtain ⟨hy1, ha1, -⟩ : ((a₁, y₁) : Point) ∈ Visibility.hseg y a b := hfc ⟨rfl, le_rfl, hab₁.le⟩
  obtain ⟨-, -, hb1⟩ : ((b₁, y₁) : Point) ∈ Visibility.hseg y a b := hfc ⟨rfl, hab₁.le, le_rfl⟩
  simp only at hy1 ha1 hb1
  -- `w` is an endpoint of `c`
  have hwend : w.1 = a ∨ w.1 = b := by
    rcases hwa.lt_or_eq with h1 | h1
    · rcases hwb.lt_or_eq with h2 | h2
      · exact absurd (show w ∈ J.left.dom by
          rw [show w = (w.1, y) from Prod.ext rfl hwy]; exact hH.open_mem w.1 h1 h2) hwD₂
      · exact Or.inr h2
    · exact Or.inl h1.symm
  refine ⟨by rw [hxy, ← hy1], ?_, ?_⟩ <;> rcases hwend with h | h <;>
    rw [abs_lt] at hx1 <;> linarith [hx1.1, hx1.2]

/-- **No tie at the top of `C₁`** on the right stretch: two chords of `F₂⁺` are never attached at
one position of the right stretch whose point is the top of `C₁` (the corresponding position of
the walk of `C₁` is next to the slit). -/
theorem no_tie_at_topL (hP : J.P.Simple) (hT1 : TopStrict J.left) {S₁ : Set (Set Point)}
    (hS₁ : S₁ ⊆ Merge.augChords J.left) (hS₁f : S₁.Finite) {d : ℕ} (hd : d < lL1 J + lL2 J)
    (hsec : d ≠ 0 ∧ d ≠ lL1 J) {e e' : Set Point} (he : e ∈ F₁plus J S₁)
    (he' : e' ∈ F₁plus J S₁) (hne : e ≠ e')
    (hA : SideAttach (chainModel J.whole).W e
      ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) + d) % (chainModel J.whole).W.n) 0)
    (hA' : SideAttach (chainModel J.whole).W e'
      ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) + d) % (chainModel J.whole).W.n) 0)
    (htop : sidePt (chainModel J.whole).W
      ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) + d) % (chainModel J.whole).W.n) 0 = J.left.top) : False := by
  have hC := corr_left J hP hT1 hS₁ hS₁f
  have hM := hC.hM
  have hF := hC.hF
  set W := (chainModel J.whole).W with hWdef
  set W₂ := (chainModel J.left).W with hW₂def
  set P := (6 + tpos J.whole (J.m₁ + 2 * J.m₂) + d) % W.n with hPdef
  set P₂ := (6 + tpos J.left J.m₁ + dq (lL1 J) (lδ J) d) % W₂.n with hP₂def
  have hsec' : (0 : ℝ) = 0 → d ≠ 0 ∧ d ≠ lL1 J := fun _ => hsec
  -- east and west chords
  obtain ⟨ce, cw, hce, hcw, hAe, hAw, hE, hW⟩ : ∃ ce cw, ce ∈ F₁plus J S₁ ∧ cw ∈ F₁plus J S₁ ∧
      SideAttach W ce P 0 ∧ SideAttach W cw P 0 ∧ (∀ z ∈ ce, (sidePt W P 0).1 ≤ z.1) ∧
      (∀ z ∈ cw, z.1 ≤ (sidePt W P 0).1) := by
    rcases hM.tie_pair hF he he' hne hA hA' with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨e, e', he, he', hA, hA', h1, h2⟩
    · exact ⟨e', e, he', he, hA', hA, h2, h1⟩
  obtain ⟨-, s₁, s₂, hs₁, hs₂, hsE, hsW⟩ := hM.tie_setup (hF hce) (hF hcw) hAe hAw hE hW
  obtain ⟨-, hhor, -⟩ := hM.tie_shape hF hce hcw hAe hAw hE hW
  have hv : (chainModel J.whole).wa P = J.left.top := by
    rw [← htop, Chazelle.Chain.sidePt_zero]; rfl
  have hv₂ : W₂.vtx P₂ = J.left.top := by
    have := hC.sidePt_eq hd 0
    rw [Chazelle.Chain.sidePt_zero, Chazelle.Chain.sidePt_zero] at this
    rw [← this, ← htop, Chazelle.Chain.sidePt_zero]
  have hnext : (chainModel J.whole).wb P = W₂.vtx ((P₂ + 1) % W₂.n) := hC.sideNext_eq hd
  have hprev : W.vtx ((P + W.n - 1) % W.n) = W₂.vtx ((P₂ + W₂.n - 1) % W₂.n) := by
    have := hC.sidePrev_eq hd (t := 0) hsec'
    unfold sidePrev at this
    rwa [if_pos rfl, if_pos rfl] at this
  -- the position of the walk of `C₁` at its top is a tour vertex
  have hP₂n : P₂ < W₂.n := Nat.mod_lt _ hC.n₂_pos
  obtain ⟨-, i, hi, hP₂i, -⟩ := pos_eq_vertex J.left hP J.left.sideBeta hP₂n le_rfl
    zero_lt_one J.left.topIdx_le (by rw [Chazelle.Chain.sidePt_zero]; exact hv₂)
  have hn₂ : W₂.n = 2 * J.left.m + 7 := cm_n J.left
  have hm1 := J.left.one_le
  rcases lt_or_gt_of_ne hhor with hdown | hup
  · -- the leaving edge goes down: the upward direction is in the sector
    have hB2 : ((chainModel J.whole).wb P - (chainModel J.whole).wa P).2 < 0 := by
      simp only [Prod.snd_sub]; linarith
    obtain ⟨-, hX⟩ := Tie.ccw_down hs₂ hB2 hsW
    have hup : ∀ ε > (0 : ℝ), sideLeft W₂ P₂ 0 ((J.left.top.1, J.left.top.2 + ε) : Point) := by
      intro ε hε
      rw [← hC.sideLeft_eq hd hsec', Chazelle.Chain.sideLeft_zero]
      unfold Chazelle.Chain.sideLeftOf
      have key := hX (((J.left.top.1, J.left.top.2 + ε) : Point) - (chainModel J.whole).wa P)
        (Or.inr (Or.inl (by rw [hv]; simp only [Prod.snd_sub]; linarith)))
      rw [hv] at key
      have hvP : (chainModel J.whole).W.vtx
          ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) + d) % (chainModel J.whole).W.n) = J.left.top := hv
      rw [hvP]
      exact key
    obtain ⟨r, hr, hsf⟩ := sector_free hC.hM₂ hC.hS hC.hSfin hP₂n le_rfl zero_lt_one
    rw [Chazelle.Chain.sidePt_zero, hv₂] at hsf
    have hR := J.left.top_snd_lt_radius
    set ε := min (r / 2) ((J.left.radius - J.left.top.2) / 2) with hε
    have hε0 : 0 < ε := lt_min (by linarith) (by linarith)
    have hxD := (hsf _ (by
      rw [mem_ball, Prod.dist_eq]
      simp only [Real.dist_eq, sub_self, abs_zero, add_sub_cancel_left, abs_of_pos hε0]
      rw [max_eq_right hε0.le]
      exact lt_of_le_of_lt (min_le_left _ _) (by linarith)) (hup ε hε0)).1
    apply hxD.2
    right
    show _ ∈ Chazelle.segment _ _
    rw [Geometry.mem_segment_iff_lerp]
    refine ⟨ε / (J.left.radius - J.left.top.2), by positivity, ?_, ?_⟩
    · rw [div_le_one (by linarith)]; linarith [min_le_right (r / 2) ((J.left.radius - J.left.top.2) / 2)]
    · apply Geometry.point_ext
      · simp [Geometry.lerp, Chain.slitTop]
      · simp only [Geometry.lerp_snd, Chain.slitTop]
        rw [div_mul_cancel₀ _ (by linarith)]
  · -- the leaving edge goes up: both neighbours would be above the top
    have hB2 : 0 < ((chainModel J.whole).wb P - (chainModel J.whole).wa P).2 := by
      simp only [Prod.snd_sub]; linarith
    obtain ⟨hA2, -⟩ := Tie.ccw_up hs₁ hB2 hsE
    rw [hnext, hv] at hB2
    rw [hprev, show (chainModel J.whole).wa P = W.vtx P from rfl] at hA2
    have hvP : W.vtx P = J.left.top := hv
    rw [hvP] at hA2
    simp only [Prod.snd_sub] at hB2 hA2
    rw [hP₂i] at hB2 hA2
    rcases lt_or_eq_of_le hi with hi' | hi'
    · have e1 : (i + 6 + 1) % W₂.n = (i + 1) + 6 := by
        rw [hn₂, show i + 6 + 1 = (i + 1) + 6 by ring]; exact Nat.mod_eq_of_lt (by omega)
      rw [e1, hW₂def, cm_W, J.left.sideWalk_vtx_tour _ (by omega)] at hB2
      have := J.left.vertex_snd_le_top (J.left.sideIdx_le J.left.sideBeta (i + 1))
      unfold Chain.sideTour at hB2
      linarith
    · have e1 : (i + 6 + W₂.n - 1) % W₂.n = (i - 1) + 6 := by
        rw [hn₂, show i + 6 + (2 * J.left.m + 7) - 1 = (i - 1 + 6) + (2 * J.left.m + 7) by
          omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [e1, hW₂def, cm_W, J.left.sideWalk_vtx_tour _ (by omega)] at hA2
      have := J.left.vertex_snd_le_top (J.left.sideIdx_le J.left.sideBeta (i - 1))
      unfold Chain.sideTour at hA2
      linarith

/-- Two chords of `S₁` containing one chord of `F₂⁺` are equal. -/
theorem s2_eq_of_subL {S₁ : Set (Set Point)} (hS₁ : S₁ ⊆ Merge.augChords J.left)
    {c c' e : Set Point} (hc : c ∈ S₁) (hc' : c' ∈ S₁) (he : e ∈ Merge.augChords J.whole)
    (hec : e ⊆ c) (hec' : e ⊆ c') : c = c' := by
  obtain ⟨y₁, a₁, b₁, hH₁, -, rfl⟩ := he
  obtain ⟨y, a, b, hH, -, hcdef, -, -⟩ := Merge.augChords_spec (hS₁ hc)
  obtain ⟨y', a', b', hH', -, hc'def, -, -⟩ := Merge.augChords_spec (hS₁ hc')
  have hab := hH₁.lt
  have hm : (((a₁ + b₁) / 2, y₁) : Point) ∈ Visibility.hseg y₁ a₁ b₁ :=
    ⟨rfl, by simp only; linarith, by simp only; linarith⟩
  have hmc := hec hm
  have hmc' := hec' hm
  rw [hcdef] at hmc hec ⊢
  rw [hc'def] at hmc' hec' ⊢
  have hl := hec (show ((a₁, y₁) : Point) ∈ Visibility.hseg y₁ a₁ b₁ from ⟨rfl, le_rfl, hab.le⟩)
  have hr := hec (show ((b₁, y₁) : Point) ∈ Visibility.hseg y₁ a₁ b₁ from ⟨rfl, hab.le, le_rfl⟩)
  rcases Chain.hchordIn_inter hH hH' hmc hmc' with ⟨rfl, rfl, rfl⟩ | ⟨h1, -⟩
  · rfl
  · exfalso
    obtain ⟨-, hl1, -⟩ := hl
    obtain ⟨-, -, hr1⟩ := hr
    simp only at hl1 hr1
    rcases h1 with h1 | h1 <;> have := congrArg Prod.fst h1 <;> simp only at this <;> linarith


end JunctionFacts

/-! ## The local step at a position of the right stretch -/

section Local

variable (J : Merge.Junction)

/-- **The local step.**  Let `f ∈ F₂⁺`, contained in `c ∈ S₁`, be attached at a position `A` of
the right stretch, let `G` (a region of `F₂⁺`) be on the side `ρ` of `f` and `V` (a region of
`S₁`) on the side `ρ` of `c`.  Then either `V` is a label of `G` (the side `ρ` of `f` is faced
near `A`, in both walks), or `A` is a tie of `F₂⁺` whose middle region is `G`: a second chord
`f'` is attached at `A`, `G` is on its side `ρ` too, and either `f'` lies in a chord `c'` of `S₁`
with `V` on its side `ρ`, or the other end of `f'` is the shared vertex. -/
theorem local_stepL (hP : J.P.Simple) (hT1 : TopStrict J.left) {Q : Polygon}
    {S₁ : Set (Set Point)} (hS₁ : (chainModel J.left).ChordFamily Q S₁)
    (hF : (chainModel J.whole).ChordFamily Q (F₁plus J S₁)) {d : ℕ} (hd : d < lL1 J + lL2 J)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) (hsec : t = 0 → d ≠ 0 ∧ d ≠ lL1 J)
    {f c : Set Point} (hf : f ∈ F₁plus J S₁) (hc : c ∈ S₁) (hfc : f ⊆ c)
    (hfA : SideAttach (chainModel J.whole).W f
      ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) + d) % (chainModel J.whole).W.n) t)
    {ρ : ℝ} (hρ : ρ = 1 ∨ ρ = -1) {G V : Set Point}
    (hG : G ∈ (chainModel J.whole).regions (F₁plus J S₁))
    (hV : V ∈ (chainModel J.left).regions S₁) (hGs : SideOf (chainModel J.whole) ρ f G)
    (hVs : SideOf (chainModel J.left) ρ c V) :
    LLabel J S₁ G V ∨ (t = 0 ∧ ∃ f' ∈ F₁plus J S₁, f' ≠ f ∧
      SideAttach (chainModel J.whole).W f' ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) + d) %
        (chainModel J.whole).W.n) 0 ∧ SideOf (chainModel J.whole) ρ f' G ∧
      ((∃ c' ∈ S₁, f' ⊆ c' ∧ SideOf (chainModel J.left) ρ c' V) ∨
        ∀ (p' : ℕ) (t' : ℝ), SideAttach (chainModel J.whole).W f' p' t' →
          sidePt (chainModel J.whole).W p' t' ≠ sidePt (chainModel J.whole).W
            ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) + d) % (chainModel J.whole).W.n) 0 →
          sidePt (chainModel J.whole).W p' t' = J.shared)) := by
  have hC := corr_left J hP hT1 hS₁.2.1 hS₁.1
  have hM := hC.hM
  have hM₂ := hC.hM₂
  have hFs : F₁plus J S₁ ⊆ (chainModel J.whole).Adm := hC.hF
  have hSs : S₁ ⊆ (chainModel J.left).Adm := hC.hS
  set W := (chainModel J.whole).W with hWdef
  set W₂ := (chainModel J.left).W with hW₂def
  set P := (6 + tpos J.whole (J.m₁ + 2 * J.m₂) + d) % W.n with hPdef
  set P₂ := (6 + tpos J.left J.m₁ + dq (lL1 J) (lδ J) d) % W₂.n with hP₂def
  have hcA : SideAttach W₂ c P₂ t :=
    attach_counterpartL J hP hT1 hS₁.2.1 hS₁.1 hd ht0 ht1 hsec hf hc hfc hfA
  have hw₂ : sidePt W₂ P₂ t = sidePt W P t := (hC.sidePt_eq hd t).symm
  have hGM : GoodModel (chainModel J.whole) := Or.inl ⟨J.whole, hP, rfl⟩
  have hGM₂ : GoodModel (chainModel J.left) := Or.inl ⟨J.left, hP, rfl⟩
  -- the common direction of `f` and `c`
  obtain ⟨dir, hdirF, hdirC⟩ : ∃ dir : ℝ,
      ((dir = 1 ∧ ∀ z ∈ f, (sidePt W P t).1 ≤ z.1) ∨ (dir = -1 ∧ ∀ z ∈ f, z.1 ≤ (sidePt W P t).1)) ∧
      ((dir = 1 ∧ ∀ z ∈ c, (sidePt W₂ P₂ t).1 ≤ z.1) ∨
        (dir = -1 ∧ ∀ z ∈ c, z.1 ≤ (sidePt W₂ P₂ t).1)) := by
    rw [hw₂]
    rcases hM₂.attach_dir (hSs hc) hcA with h | h <;> rw [hw₂] at h
    · exact ⟨1, Or.inl ⟨rfl, fun z hz => h z (hfc hz)⟩, Or.inl ⟨rfl, h⟩⟩
    · exact ⟨-1, Or.inr ⟨rfl, fun z hz => h z (hfc hz)⟩, Or.inr ⟨rfl, h⟩⟩
  obtain ⟨FW1, FW2⟩ := faced_or_middle hGM hF hf hfA hρ hG hGs hdirF
  obtain ⟨FV1, FV2⟩ := faced_or_middle hGM₂ hS₁ hc hcA hρ hV hVs hdirC
  -- facing on the same side gives the label
  have hRL : FacedSide (chainModel J.whole) P t ρ dir G →
      FacedSide (chainModel J.left) P₂ t ρ dir V → LLabel J S₁ G V := by
    intro h1 h2
    have hρd : ρ * dir = -1 ∨ ρ * dir = 1 := by
      rcases hρ with rfl | rfl <;> rcases hdirF with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> norm_num
    rcases hρd with h | h
    · exact rlabel_afterL J hP hT1 hS₁.2.1 hS₁.1 hd ht0 ht1 (h1.1 h) (h2.1 h)
    · exact rlabel_beforeL J hP hT1 hS₁.2.1 hS₁.1 hd ht0 ht1 hsec (h1.2 h) (h2.2 h)
  -- the walk vertices around the position agree
  by_cases htie : ∃ f' ∈ F₁plus J S₁, f' ≠ f ∧ SideAttach W f' P t
  swap
  · -- no tie
    push Not at htie
    have huW : ∀ e' ∈ F₁plus J S₁, SideAttach W e' P t → e' = f := by
      intro e' he' hA'
      by_contra hne
      exact htie e' he' hne hA'
    have huW₂ : ∀ c' ∈ S₁, SideAttach W₂ c' P₂ t → c' = c := by
      intro c' hc' hA'
      obtain ⟨e'', he'', hec'', -, hA''⟩ := hC.transfer hd ht0 ht1 hsec hc' hA'
      have := huW e'' he'' hA''
      subst this
      exact s2_eq_of_subL J hS₁.2.1 hc' hc (F₁plus_subset J hS₁.2.1 he'') hec'' hfc
    exact Or.inl (hRL (FW1 huW) (FV1 huW₂))
  -- a tie
  obtain ⟨f', hf', hne, hA'⟩ := htie
  obtain ⟨ht00, hhor, hdn, hup⟩ := FW2 f' hf' hne hA'
  subst ht00
  have hsec0 := hsec rfl
  have hwa : (chainModel J.left).wa P₂ = (chainModel J.whole).wa P := by
    have := hC.sidePt_eq hd 0
    rw [Chazelle.Chain.sidePt_zero, Chazelle.Chain.sidePt_zero] at this
    exact this.symm
  have hwb : (chainModel J.left).wb P₂ = (chainModel J.whole).wb P := (hC.sideNext_eq hd).symm
  -- the faced case in `W₂`
  have hfaced₂ : ((chainModel J.whole).wb P).2 < ((chainModel J.whole).wa P).2 → ρ = -1 →
      FacedSide (chainModel J.left) P₂ 0 ρ dir V := by
    intro hdown hρ1
    by_cases htie₂ : ∃ c'' ∈ S₁, c'' ≠ c ∧ SideAttach W₂ c'' P₂ 0
    · obtain ⟨c'', hc'', hne'', hA''⟩ := htie₂
      obtain ⟨-, -, h1, -⟩ := FV2 c'' hc'' hne'' hA''
      exact (h1 (by rw [hwa, hwb]; exact hdown)).2 hρ1
    · push Not at htie₂
      exact FV1 fun c'' hc'' hA'' => by_contra fun h => htie₂ c'' hc'' h hA''
  have hfaced₂' : ((chainModel J.whole).wa P).2 < ((chainModel J.whole).wb P).2 → ρ = 1 →
      FacedSide (chainModel J.left) P₂ 0 ρ dir V := by
    intro hupd hρ1
    by_cases htie₂ : ∃ c'' ∈ S₁, c'' ≠ c ∧ SideAttach W₂ c'' P₂ 0
    · obtain ⟨c'', hc'', hne'', hA''⟩ := htie₂
      obtain ⟨-, -, -, h1⟩ := FV2 c'' hc'' hne'' hA''
      exact (h1 (by rw [hwa, hwb]; exact hupd)).2 hρ1
    · push Not at htie₂
      exact FV1 fun c'' hc'' hA'' => by_contra fun h => htie₂ c'' hc'' h hA''
  -- the middle case in `W₂`, for a partner inside a chord of `S₁`
  have hmid₂ : ∀ c' ∈ S₁, f' ⊆ c' →
      (((chainModel J.whole).wb P).2 < ((chainModel J.whole).wa P).2 → ρ = 1 →
        SideOf (chainModel J.left) ρ c' V) ∧
      (((chainModel J.whole).wa P).2 < ((chainModel J.whole).wb P).2 → ρ = -1 →
        SideOf (chainModel J.left) ρ c' V) := by
    intro c' hc' hfc'
    have hc'A : SideAttach W₂ c' P₂ 0 :=
      attach_counterpartL J hP hT1 hS₁.2.1 hS₁.1 hd le_rfl zero_lt_one hsec hf' hc' hfc' hA'
    have hc'c : c' ≠ c := by
      rintro rfl
      rcases hdirC with ⟨-, hc1⟩ | ⟨-, hc1⟩ <;> rw [hw₂] at hc1
      · exact hne (hM.attach_east_unique hFs hf' hf hA' hfA (fun z hz => hc1 z (hfc' hz))
          (fun z hz => hc1 z (hfc hz)))
      · exact hne (hM.attach_west_unique hFs hf' hf hA' hfA (fun z hz => hc1 z (hfc' hz))
          (fun z hz => hc1 z (hfc hz)))
    obtain ⟨-, -, h1, h2⟩ := FV2 c' hc' hc'c hc'A
    exact ⟨fun hd' hρ1 => (h1 (by rw [hwa, hwb]; exact hd')).1 hρ1,
      fun hu' hρ1 => (h2 (by rw [hwa, hwb]; exact hu')).1 hρ1⟩
  -- the partner: inside a chord of `S₁`, or a shared chord (a top chord is impossible)
  have hpartner : (∃ c' ∈ S₁, f' ⊆ c') ∨
      ∀ (p' : ℕ) (t' : ℝ), SideAttach W f' p' t' → sidePt W p' t' ≠ sidePt W P 0 →
        sidePt W p' t' = J.shared := by
    have hwP : sidePt W P 0 ∉ J.whole.dom :=
      hM.trace _ (Nat.mod_lt _ hC.n_pos) 0 le_rfl zero_le_one
    have hwv : sidePt W P 0 ≠ J.shared := by
      intro h
      apply off_shared_outL J hP hT1 hS₁.2.1 hS₁.1 (Nat.mod_lt _ hC.n_pos) le_rfl zero_lt_one h
      have e := hC.off_M hd (t := 0) le_rfl zero_lt_one
      rw [e]
      have h1 : (1 : ℝ) ≤ d := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hsec0.1
      have h2 : (d : ℝ) < ((lL1 J + lL2 J : ℕ) : ℝ) := by exact_mod_cast hd
      constructor <;> linarith
    rcases id hf' with hfus | htop
    · rcases hfus with (⟨c₀, hc₀, -, rfl⟩ | ⟨c₀, hc₀, -, rfl⟩) | hsh
      · have hc₀' : c₀ ∈ S₁ := by simpa using hc₀
        exact Or.inl ⟨c₀, hc₀', J.shoot_lend_subset (Or.inl (hS₁.2.1 hc₀'))⟩
      · have hc₀' : c₀ ∈ S₁ := by simpa using hc₀
        exact Or.inl ⟨c₀, hc₀', J.shoot_rend_subset (Or.inl (hS₁.2.1 hc₀'))⟩
      · right
        obtain ⟨σ, hσ, hfree, rfl⟩ := hsh
        intro p' t' hB hne'
        obtain ⟨e₀, -, -, hce₀, hopen₀, -, hoth⟩ := hM.attach_other_end (hFs hf') hA'
        rw [hoth p' t' hB hne']
        symm
        have hvm : J.shared ∈ J.whole.chordSet J.m₁ σ := by
          rw [← Merge.Junction.whole_vertex_m₁]
          exact Geometry.left_mem_segment _ _
        rw [hce₀] at hvm
        refine seg_end hvm (fun hD => J.whole.not_mem_set_of_mem_dom hD ?_) hopen₀ hwv.symm
        rw [← Merge.Junction.whole_vertex_m₁]
        exact J.whole.vertex_mem_set (by simp only [Merge.Junction.whole_m]; omega)
    · exfalso
      obtain ⟨σ, hσ, hfree, rfl⟩ := htop
      have hvert : J.whole.vertex (J.left.topIdx) = J.left.top :=
        Merge.Junction.whole_vertex J _
      have hwy : (sidePt W P 0).2 = J.left.top.2 := by
        have := hA'.2.2.2.1
        rw [Chain.chordSet_eq_hseg] at this
        rw [this.1, hvert]
      have hvtx : sidePt W P 0 = W₂.vtx P₂ := by
        rw [Chazelle.Chain.sidePt_zero]; exact hwa.symm
      have hmem : W₂.vtx P₂ ∈ J.left.set := by
        refine vtx_mem_set_of_height J.left (Nat.mod_lt _ hC.n₂_pos) ?_
        rw [← hvtx, hwy]
        have hb := J.left.abs_le_coordBound_of_mem_set J.left.top_mem_set
        exact lt_of_le_of_lt hb.2 J.left.coordBound_lt_radius
      have hwtop : sidePt W P 0 = J.left.top := by
        rw [hvtx]; exact hT1 _ hmem (by rw [← hvtx, hwy])
      exact no_tie_at_topL J hP hT1 hS₁.2.1 hS₁.1 hd hsec0 hf hf' hne.symm hfA hA' hwtop
  rcases lt_or_gt_of_ne hhor with hdown | hupd
  · rcases hρ with rfl | rfl
    · refine Or.inr ⟨rfl, f', hf', hne, hA', (hdn hdown).1 rfl, ?_⟩
      rcases hpartner with ⟨c', hc', hfc'⟩ | hsh
      · exact Or.inl ⟨c', hc', hfc', (hmid₂ c' hc' hfc').1 hdown rfl⟩
      · exact Or.inr hsh
    · exact Or.inl (hRL ((hdn hdown).2 rfl) (hfaced₂ hdown rfl))
  · rcases hρ with rfl | rfl
    · exact Or.inl (hRL ((hup hupd).2 rfl) (hfaced₂' hupd rfl))
    · refine Or.inr ⟨rfl, f', hf', hne, hA', (hup hupd).1 rfl, ?_⟩
      rcases hpartner with ⟨c', hc', hfc'⟩ | hsh
      · exact Or.inl ⟨c', hc', hfc', (hmid₂ c' hc' hfc').2 hupd rfl⟩
      · exact Or.inr hsh

end Local

/-! ## Walking along a chain -/

section Walk

variable (J : Merge.Junction)


/-- **The far end of a chord of the chain is not the split vertex** (the top of `C₁` in case G). -/
theorem far_ne_splitL (hP : J.P.Simple) (hT1 : TopStrict J.left) {S₁ : Set (Set Point)}
    (hS₁ : S₁ ⊆ Merge.augChords J.left) (hS₁f : S₁.Finite) {d d' : ℕ}
    (hd : d < lL1 J + lL2 J) (hd' : d' < lL1 J + lL2 J) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1)
    {f : Set Point} (hf : f ∈ F₁plus J S₁)
    (hN : SideAttach (chainModel J.whole).W f
      ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) + d) % (chainModel J.whole).W.n) t)
    (hFr : SideAttach (chainModel J.whole).W f
      ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) + d') % (chainModel J.whole).W.n) 0)
    (hNF : sidePt (chainModel J.whole).W ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) + d) %
      (chainModel J.whole).W.n) t ≠ sidePt (chainModel J.whole).W
        ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) + d') % (chainModel J.whole).W.n) 0) : d' ≠ lL1 J := by
  intro hdL
  have hC := corr_left J hP hT1 hS₁ hS₁f
  have hδ : 0 < lδ J := by
    by_contra h0
    have := hC.hδ (by omega)
    omega
  have hfar : sidePt (chainModel J.whole).W ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) + d') %
      (chainModel J.whole).W.n) 0 = J.left.top := by
    rw [Chazelle.Chain.sidePt_zero, hdL]
    have := hC.A2 0 (Nat.zero_le _)
    rw [add_zero, add_zero] at this
    rw [this, show 6 + tpos J.left J.m₁ + lL1 J + lδ J = 6 + tpos J.left J.m₁ + (lL1 J + lδ J) by
      ring]
    exact left_split_top J hδ
  have hnear := pt_mem_left_set J hP hT1 hS₁ hS₁f hδ hd ht0 ht1
  obtain ⟨-, hy, -⟩ := hC.hM.attach_seg (hC.hF hf) hN hFr hNF
  rw [hfar] at hy hNF
  exact hNF (hT1 _ hnear hy)


/-- **Walking along a chain** from a position of the right stretch.  Let `f ∈ F₂⁺` be attached
at the near position `(d, t)` of the right stretch and at a far position, `G` on its side `ρ`,
oriented by `θ`, and let `f` lie in a chord `c` of `S₁` with `V` on its side `ρ`.  Then either
`V` is a label of `G`, or every position facing `G` in the right stretch lies beyond the near
offset in the direction `θ`. -/
theorem half_walkL (hP : J.P.Simple) (hT1 : TopStrict J.left) {Q : Polygon}
    {S₁ : Set (Set Point)} (hS₁ : (chainModel J.left).ChordFamily Q S₁)
    (hF : (chainModel J.whole).ChordFamily Q (F₁plus J S₁)) {ρ θ : ℝ} (hρ : ρ = 1 ∨ ρ = -1)
    (hθ : θ = 1 ∨ θ = -1) {G V : Set Point}
    (hG : G ∈ (chainModel J.whole).regions (F₁plus J S₁))
    (hV : V ∈ (chainModel J.left).regions S₁) :
    ∀ (N d : ℕ) (t : ℝ) (f : Set Point) (pf : ℕ) (tf : ℝ),
      (beyond (F₁plus J S₁) (θ * ρ) (sidePt (chainModel J.whole).W pf tf)).ncard ≤ N →
      d < lL1 J + lL2 J → 0 ≤ t → t < 1 → (t = 0 → d ≠ 0) → f ∈ F₁plus J S₁ →
      SideAttach (chainModel J.whole).W f
        ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) + d) % (chainModel J.whole).W.n) t →
      SideAttach (chainModel J.whole).W f pf tf →
      sidePt (chainModel J.whole).W ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) + d) % (chainModel J.whole).W.n) t ≠
        sidePt (chainModel J.whole).W pf tf →
      SideOf (chainModel J.whole) ρ f G →
      0 < θ * ρ * ((sidePt (chainModel J.whole).W
        ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) + d) % (chainModel J.whole).W.n) t).1 -
          (sidePt (chainModel J.whole).W pf tf).1) →
      (∃ c ∈ S₁, f ⊆ c ∧ SideOf (chainModel J.left) ρ c V) →
      LLabel J S₁ G V ∨ Bound (chainModel J.whole) (F₁plus J S₁) G
        ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) : ℕ) : ℝ) ((lL1 J + lL2 J : ℕ) : ℝ) θ
        (off (chainModel J.whole).W.n ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) : ℕ) : ℝ)
          ((((6 + tpos J.whole (J.m₁ + 2 * J.m₂) + d) % (chainModel J.whole).W.n : ℕ) : ℝ) + t)) := by
  have hC := corr_left J hP hT1 hS₁.2.1 hS₁.1
  have hM := hC.hM
  have hFs : F₁plus J S₁ ⊆ (chainModel J.whole).Adm := hC.hF
  have hg0 : (0 : ℝ) ≤ ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) : ℕ) : ℝ) := Nat.cast_nonneg _
  have hgn : ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) : ℕ) : ℝ) < (chainModel J.whole).W.n := by
    exact_mod_cast hC.hg
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro d t f pf tf hN hd ht0 ht1 hd0 hf hfA hfF hNF hS hori htrack
  set W := (chainModel J.whole).W with hWdef
  set g := 6 + tpos J.whole (J.m₁ + 2 * J.m₂) with hgdef
  set L := lL1 J + lL2 J with hLdef
  have hoN : off W.n (g : ℝ) ((((g + d) % W.n : ℕ) : ℝ) + t) = d + t := hC.off_M hd ht0 ht1
  have hN0 : 0 < off W.n (g : ℝ) ((((g + d) % W.n : ℕ) : ℝ) + t) := by
    rw [hoN]
    rcases ht0.lt_or_eq with h | h
    · have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
      linarith
    · have := hd0 h.symm
      have : (1 : ℝ) ≤ d := by exact_mod_cast Nat.one_le_iff_ne_zero.2 this
      linarith
  have hNL : off W.n (g : ℝ) ((((g + d) % W.n : ℕ) : ℝ) + t) < ((L : ℕ) : ℝ) := by
    rw [hoN]
    have : (d : ℝ) + 1 ≤ ((L : ℕ) : ℝ) := by exact_mod_cast hd
    linarith
  -- the bound through `f`, given a bound (or nothing) at the far end
  have hthrough : (∀ (p : ℕ) (t' : ℝ), p < W.n → t' ∈ Ioo (0 : ℝ) 1 →
      ¬ (chainModel J.whole).IsCut (F₁plus J S₁) (p + t') → (chainModel J.whole).Faces p t' G →
      0 < off W.n (g : ℝ) (p + t') → off W.n (g : ℝ) (p + t') < ((L : ℕ) : ℝ) →
      0 < θ * (off W.n (g : ℝ) (p + t') - off W.n (g : ℝ) (pf + tf)) ∨
        ((L : ℕ) : ℝ) ≤ off W.n (g : ℝ) (pf + tf) ∨ off W.n (g : ℝ) (pf + tf) ≤ 0) →
      Bound (chainModel J.whole) (F₁plus J S₁) G (g : ℝ) ((L : ℕ) : ℝ) θ
        (off W.n (g : ℝ) ((((g + d) % W.n : ℕ) : ℝ) + t)) :=
    fun hpre => chord_bound hM hFs hf hfA hfF hNF hρ hG hS hθ hori hg0 hgn hN0 hNL hpre
  obtain ⟨kF0, kFn⟩ := Corr.key_mem hfF.1 hfF.2.1 hfF.2.2.1
  by_cases hin : 0 < off W.n (g : ℝ) (pf + tf) ∧ off W.n (g : ℝ) (pf + tf) < ((L : ℕ) : ℝ)
  swap
  · right
    refine hthrough fun _ _ _ _ _ _ _ _ => Or.inr ?_
    by_contra hc
    push Not at hc
    exact hin ⟨hc.2, hc.1⟩
  -- the far end is in the right stretch
  obtain ⟨hpf, hoF⟩ := hC.decomp hfF.1 hfF.2.1 hfF.2.2.1
  set d' := dOf W.n g pf with hd'def
  have hd' : d' < L := by
    have h := hin.2
    rw [hoF] at h
    have : (d' : ℝ) < ((L : ℕ) : ℝ) := by linarith [hfF.2.1]
    exact_mod_cast this
  have hin1 := hin.1
  rw [hoF] at hin1
  clear_value d'
  subst hpf
  have hsec' : tf = 0 → d' ≠ 0 ∧ d' ≠ lL1 J := by
    intro htf
    subst htf
    refine ⟨fun h => ?_, far_ne_splitL J hP hT1 hS₁.2.1 hS₁.1 hd hd' ht0 ht1 hf hfA hfF hNF⟩
    rw [h] at hin1
    simp at hin1
  obtain ⟨c, hc, hfc, hVs⟩ := htrack
  rcases local_stepL J hP hT1 hS₁ hF hd' hfF.2.1 hfF.2.2.1 hsec' hf hc hfc hfF hρ hG hV hS hVs
    with hRL | ⟨htf0, f', hf', hne, hA', hS', hpart⟩
  · exact Or.inl hRL
  subst htf0
  -- the other end of the partner
  obtain ⟨pb, tb, hB, hBne⟩ := hM.other_attach (hFs hf') hA'
  set Pf := sidePt W ((g + d') % W.n) 0 with hPfdef
  set Pn := sidePt W ((g + d) % W.n) t with hPndef
  set Bp := sidePt W pb tb with hBpdef
  -- orientation of the partner
  obtain ⟨-, hyf, -⟩ := hM.attach_seg (hFs hf) hfA hfF hNF
  obtain ⟨-, hyf', -⟩ := hM.attach_seg (hFs hf') hA' hB (Ne.symm hBne)
  have hPn1 : Pn.1 ≠ Pf.1 := fun h => hNF (Geometry.point_ext h hyf)
  have hB1 : Bp.1 ≠ Pf.1 := fun h => hBne (Geometry.point_ext h hyf'.symm)
  have hopp := tie_opposite hM hFs hf hf' hne hfF hA' hfA.2.2.2.1 hB.2.2.2.1 hPn1 hB1
  have hθρ : θ * ρ * θ * ρ = 1 := by
    rcases hθ with rfl | rfl <;> rcases hρ with rfl | rfl <;> norm_num
  have hori' : 0 < θ * ρ * (Pf.1 - Bp.1) := by
    have h1 : 0 < θ * ρ * (Pn.1 - Pf.1) := hori
    nlinarith [mul_pos h1 h1]
  -- the bound at the far end
  have hfar : LLabel J S₁ G V ∨ Bound (chainModel J.whole) (F₁plus J S₁) G (g : ℝ)
      ((L : ℕ) : ℝ) θ (off W.n (g : ℝ) ((((g + d') % W.n : ℕ) : ℝ) + 0)) := by
    rcases hpart with ⟨c', hc', hfc', hVs'⟩ | hsh
    · -- recursion along the partner
      have hlt : (beyond (F₁plus J S₁) (θ * ρ) Bp).ncard <
          (beyond (F₁plus J S₁) (θ * ρ) Pf).ncard := by
        refine Set.ncard_lt_ncard ?_ (hF.1.subset fun h hh => hh.1)
        refine ⟨fun h ⟨hh, z, hz, hz'⟩ => ⟨hh, z, hz, ?_⟩, fun hsub => ?_⟩
        · have e : θ * ρ * (Pf.1 - z.1) = θ * ρ * (Pf.1 - Bp.1) + θ * ρ * (Bp.1 - z.1) := by
            ring
          rw [e]
          exact add_pos hori' hz'
        · obtain ⟨-, z, hz, hz'⟩ := hsub ⟨hf', Bp, hB.2.2.2.1, hori'⟩
          obtain ⟨hseg', -, -, -, -⟩ := hM.attach_seg (hFs hf') hA' hB (Ne.symm hBne)
          rw [hseg'] at hz
          obtain ⟨s, hs0, hs1, rfl⟩ := Geometry.mem_segment_iff_lerp.1 hz
          simp only [Geometry.lerp_fst] at hz'
          have : θ * ρ * (Bp.1 - (Pf.1 + s * (Bp.1 - Pf.1))) =
              (1 - s) * (θ * ρ * (Bp.1 - Pf.1)) := by ring
          nlinarith
      exact ih _ (lt_of_lt_of_le hlt hN) d' 0 f' pb tb le_rfl hd' le_rfl zero_lt_one
        (fun _ => (hsec' rfl).1) hf' hA' hB (Ne.symm hBne) hS' hori' ⟨c', hc', hfc', hVs'⟩
    · -- the partner ends at the shared vertex
      right
      have hBout := off_shared_outL J hP hT1 hS₁.2.1 hS₁.1 hB.1 hB.2.1 hB.2.2.1
        (hsh pb tb hB hBne)
      have hoF0 := hC.off_M hd' (t := 0) le_rfl zero_lt_one
      refine chord_bound hM hFs hf' hA' hB (Ne.symm hBne) hρ hG hS' hθ hori' hg0 hgn ?_ ?_
        fun _ _ _ _ _ _ _ _ => Or.inr ?_
      · rw [hoF0]
        have : (1 : ℝ) ≤ d' := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (hsec' rfl).1
        linarith
      · rw [hoF0]
        have : (d' : ℝ) + 1 ≤ ((L : ℕ) : ℝ) := by exact_mod_cast hd'
        linarith
      · by_contra hc
        push Not at hc
        exact hBout ⟨hc.2, hc.1⟩
  rcases hfar with hRL | hbd
  · exact Or.inl hRL
  right
  exact hthrough fun p t' hp ht' hnc hfG h0 hL => Or.inl (hbd p t' hp ht' hnc hfG h0 hL)

/-- **The bound from one chord of a tie.**  Let `f ∈ F₂⁺` be attached at the position `A = (d, 0)`
of the right stretch (`d ≠ 0`) and at a far point `B`, with `G` on its side `ρ` and orientation
`θ`.  If `f` lies in a chord of `S₁` with `V` on its side `ρ`, or `B` is the shared vertex (for
every far attachment), then `V` is a label of `G` or `G` is bounded beyond `A` in direction
`θ`. -/
theorem end_boundL (hP : J.P.Simple) (hT1 : TopStrict J.left) {Q : Polygon}
    {S₁ : Set (Set Point)} (hS₁ : (chainModel J.left).ChordFamily Q S₁)
    (hF : (chainModel J.whole).ChordFamily Q (F₁plus J S₁)) {ρ θ : ℝ} (hρ : ρ = 1 ∨ ρ = -1)
    (hθ : θ = 1 ∨ θ = -1) {G V : Set Point}
    (hG : G ∈ (chainModel J.whole).regions (F₁plus J S₁))
    (hV : V ∈ (chainModel J.left).regions S₁) {d : ℕ} (hd : d < lL1 J + lL2 J) (hd0 : d ≠ 0)
    {f : Set Point} (hf : f ∈ F₁plus J S₁)
    (hfA : SideAttach (chainModel J.whole).W f
      ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) + d) % (chainModel J.whole).W.n) 0)
    {pb : ℕ} {tb : ℝ} (hB : SideAttach (chainModel J.whole).W f pb tb)
    (hBne : sidePt (chainModel J.whole).W pb tb ≠ sidePt (chainModel J.whole).W
      ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) + d) % (chainModel J.whole).W.n) 0)
    (hS : SideOf (chainModel J.whole) ρ f G)
    (hori : 0 < θ * ρ * ((sidePt (chainModel J.whole).W
      ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) + d) % (chainModel J.whole).W.n) 0).1 -
        (sidePt (chainModel J.whole).W pb tb).1))
    (htr : (∃ c ∈ S₁, f ⊆ c ∧ SideOf (chainModel J.left) ρ c V) ∨
      ∀ (p' : ℕ) (t' : ℝ), SideAttach (chainModel J.whole).W f p' t' →
        sidePt (chainModel J.whole).W p' t' ≠ sidePt (chainModel J.whole).W
          ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) + d) % (chainModel J.whole).W.n) 0 →
        sidePt (chainModel J.whole).W p' t' = J.shared) :
    LLabel J S₁ G V ∨ Bound (chainModel J.whole) (F₁plus J S₁) G
      ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) : ℕ) : ℝ) ((lL1 J + lL2 J : ℕ) : ℝ) θ
      (off (chainModel J.whole).W.n ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) : ℕ) : ℝ)
        ((((6 + tpos J.whole (J.m₁ + 2 * J.m₂) + d) % (chainModel J.whole).W.n : ℕ) : ℝ) + 0)) := by
  rcases htr with htr | hsh
  · exact half_walkL J hP hT1 hS₁ hF hρ hθ hG hV _ d 0 f pb tb le_rfl hd le_rfl zero_lt_one
      (fun _ => hd0) hf hfA hB (Ne.symm hBne) hS hori htr
  right
  have hC := corr_left J hP hT1 hS₁.2.1 hS₁.1
  have hg0 : (0 : ℝ) ≤ ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) : ℕ) : ℝ) := Nat.cast_nonneg _
  have hgn : ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) : ℕ) : ℝ) < (chainModel J.whole).W.n := by
    exact_mod_cast hC.hg
  have hBout := off_shared_outL J hP hT1 hS₁.2.1 hS₁.1 hB.1 hB.2.1 hB.2.2.1 (hsh pb tb hB hBne)
  have hoF0 := hC.off_M hd (t := 0) le_rfl zero_lt_one
  refine chord_bound hC.hM hC.hF hf hfA hB (Ne.symm hBne) hρ hG hS hθ hori hg0 hgn ?_ ?_
    fun _ _ _ _ _ _ _ _ => Or.inr ?_
  · rw [hoF0]
    have : (1 : ℝ) ≤ d := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hd0
    linarith
  · rw [hoF0]
    have : (d : ℝ) + 1 ≤ ((lL1 J + lL2 J : ℕ) : ℝ) := by exact_mod_cast hd
    linarith
  · by_contra hc
    push Not at hc
    exact hBout ⟨hc.2, hc.1⟩

/-- **Lemma (E), transition across a fused chord (general form).**  Let `e ∈ F₂⁺`, contained in
`c ∈ S₁`, be attached at a position `A` of the right stretch (not the base or the split vertex),
let `G` (a region of `F₂⁺`) be on the side `ρ` of `e` and `V` (a region of `S₁`) on the side `ρ`
of `c`.  Then every label of `G` is `V`.  No uniqueness of the chord attached at `A` is assumed:
at a tie (collinear pieces meeting at `A`) both chains of pieces are followed. -/
theorem label_side_genL (hP : J.P.Simple) (hT1 : TopStrict J.left) {Q : Polygon}
    {S₁ : Set (Set Point)} (hS₁ : (chainModel J.left).ChordFamily Q S₁)
    (hF : (chainModel J.whole).ChordFamily Q (F₁plus J S₁)) {d : ℕ} (hd : d < lL1 J + lL2 J)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) (hsec : t = 0 → d ≠ 0 ∧ d ≠ lL1 J)
    {e c : Set Point} (he : e ∈ F₁plus J S₁) (hc : c ∈ S₁) (hec : e ⊆ c)
    (heA : SideAttach (chainModel J.whole).W e
      ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) + d) % (chainModel J.whole).W.n) t)
    {ρ : ℝ} (hρ : ρ = 1 ∨ ρ = -1) {G V V' : Set Point}
    (hG : G ∈ (chainModel J.whole).regions (F₁plus J S₁))
    (hV : V ∈ (chainModel J.left).regions S₁) (hV' : V' ∈ (chainModel J.left).regions S₁)
    (hGs : SideOf (chainModel J.whole) ρ e G) (hVs : SideOf (chainModel J.left) ρ c V)
    (hL : LLabel J S₁ G V') : V' = V := by
  have hC := corr_left J hP hT1 hS₁.2.1 hS₁.1
  have hM := hC.hM
  have hFs : F₁plus J S₁ ⊆ (chainModel J.whole).Adm := hC.hF
  rcases local_stepL J hP hT1 hS₁ hF hd ht0 ht1 hsec he hc hec heA hρ hG hV hGs hVs with
    hRL | ⟨rfl, f', hf', hne, hA', hS', hpart⟩
  · exact label_left J hP hT1 hS₁.2.1 hS₁.1 hG hV' hV hL hRL
  have hd0 : d ≠ 0 := (hsec rfl).1
  set W := (chainModel J.whole).W with hWdef
  set A := (6 + tpos J.whole (J.m₁ + 2 * J.m₂) + d) % W.n with hAdef
  obtain ⟨pb, tb, hB, hBne⟩ := hM.other_attach (hFs he) heA
  obtain ⟨pb', tb', hB', hBne'⟩ := hM.other_attach (hFs hf') hA'
  obtain ⟨-, hy, -⟩ := hM.attach_seg (hFs he) heA hB (Ne.symm hBne)
  obtain ⟨-, hy', -⟩ := hM.attach_seg (hFs hf') hA' hB' (Ne.symm hBne')
  set Pa := sidePt W A 0 with hPadef
  set Bp := sidePt W pb tb with hBpdef
  set Bq := sidePt W pb' tb' with hBqdef
  have h1 : Bp.1 ≠ Pa.1 := fun h => hBne (Geometry.point_ext h hy.symm)
  have h1' : Bq.1 ≠ Pa.1 := fun h => hBne' (Geometry.point_ext h hy'.symm)
  have hopp := tie_opposite hM hFs he hf' hne heA hA' hB.2.2.2.1 hB'.2.2.2.1 h1 h1'
  obtain ⟨θ, hθ, hori⟩ := exists_sign hρ (sub_ne_zero.2 (Ne.symm h1))
  have hθρ : θ * ρ * (θ * ρ) = 1 := by
    rcases hθ with rfl | rfl <;> rcases hρ with rfl | rfl <;> norm_num
  have hori' : 0 < -θ * ρ * (Pa.1 - Bq.1) := by
    have e1 : -θ * ρ * (Pa.1 - Bq.1) = θ * ρ * (Bq.1 - Pa.1) := by ring
    rw [e1]
    have hprod : 0 < (θ * ρ * (Pa.1 - Bp.1)) * (θ * ρ * (Bq.1 - Pa.1)) := by
      have e2 : (θ * ρ * (Pa.1 - Bp.1)) * (θ * ρ * (Bq.1 - Pa.1)) =
          (θ * ρ * (θ * ρ)) * (-((Bp.1 - Pa.1) * (Bq.1 - Pa.1))) := by ring
      rw [e2, hθρ, one_mul]
      linarith
    exact pos_of_mul_pos_right hprod hori.le
  have hθ' : -θ = 1 ∨ -θ = -1 := by rcases hθ with rfl | rfl <;> norm_num
  rcases end_boundL J hP hT1 hS₁ hF hρ hθ hG hV hd hd0 he heA hB hBne hGs hori
      (Or.inl ⟨c, hc, hec, hVs⟩) with hRL | hb1
  · exact label_left J hP hT1 hS₁.2.1 hS₁.1 hG hV' hV hL hRL
  rcases end_boundL J hP hT1 hS₁ hF hρ hθ' hG hV hd hd0 hf' hA' hB' hBne' hS' hori' hpart with
    hRL | hb2
  · exact label_left J hP hT1 hS₁.2.1 hS₁.1 hG hV' hV hL hRL
  exfalso
  obtain ⟨d'', hd'', t'', ht'', hnc, hfG, -⟩ := hL
  have ho := hC.off_M hd'' ht''.1.le ht''.2
  have hpos : 0 < off W.n ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) : ℕ) : ℝ)
      ((((6 + tpos J.whole (J.m₁ + 2 * J.m₂) + d'') % W.n : ℕ) : ℝ) + t'') := by
    rw [ho]; have : (0 : ℝ) ≤ d'' := Nat.cast_nonneg _; linarith [ht''.1]
  have hlt : off W.n ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) : ℕ) : ℝ)
      ((((6 + tpos J.whole (J.m₁ + 2 * J.m₂) + d'') % W.n : ℕ) : ℝ) + t'') < ((lL1 J + lL2 J : ℕ) : ℝ) := by
    rw [ho]; have : (d'' : ℝ) + 1 ≤ ((lL1 J + lL2 J : ℕ) : ℝ) := by exact_mod_cast hd''
    linarith [ht''.2]
  have x1 := hb1 _ t'' (Nat.mod_lt _ hC.n_pos) ht'' hnc hfG hpos hlt
  have x2 := hb2 _ t'' (Nat.mod_lt _ hC.n_pos) ht'' hnc hfG hpos hlt
  linarith

end Walk

end Sweep

end

end Chazelle.Core
