module

public import Chazelle.Core.SweepLabelJL
public import Chazelle.Core.SweepQuery

/-!
# The sweep (WP-D), mirror part 6: lemma (Q) and the answer for the left side

The mirror of the junction part of `SweepQuery` (sweep with `i = 1`): `left_vtx0`,
`left_split_top`, `left_cover₁`, `query_left` (lemma (Q): a query on `C₂` seeing `C₁`
reads the label of its region of `F₁⁺`) and `answer_of_labelL`.
-/

namespace Chazelle.Core

@[expose] public section

open Set Filter Topology Metric
open Chazelle.Chain (SideAttach sideInArc sidePt sidePrev sideNext sideLeft sideLeftOf sideCcw
  sideCross sideDot freeIn regionsIn sideLeft_edge sideLeft_zero sideLeft_not_self sideKey_inj
  sideCcw_smul)
open Chazelle.Visibility (rayPt rayPt_fst rayPt_snd)
open Chazelle.Geometry (lerp lerp_fst lerp_snd point_ext)
open Chazelle.Jordan (offset SectorSide)
open WalkEmbed

namespace Sweep

section Junction

variable (J : Merge.Junction)


/-- The base of the walk of `C₁` is the shared vertex. -/
theorem left_vtx0 : (chainModel J.left).W.vtx (6 + tpos J.left J.m₁) = J.shared := by
  have hn₂ := cm_n J.left
  have hτ := tpos_lt J.left J.m₁
  have := walk_tour J.left J.m₁ 0 (by omega)
  rw [add_zero, Nat.mod_eq_of_lt (by rw [hn₂]; omega), tourV_left_zero] at this
  exact this

/-- In case G, the vertex after the gap is the top of `C₁`. -/
theorem left_split_top (h : 0 < lδ J) :
    (chainModel J.left).W.vtx ((6 + tpos J.left J.m₁ + (lL1 J + lδ J)) %
      (chainModel J.left).W.n) = J.left.top := by
  have hτ := tpos_lt J.left J.m₁
  have e : lL1 J + lδ J = 2 * J.left.m - tpos J.left J.m₁ + 7 := by
    unfold lL1 lδ at *
    split_ifs at h ⊢ <;> omega
  rw [e, show 6 + tpos J.left J.m₁ + (2 * J.left.m - tpos J.left J.m₁ + 7) =
    6 + tpos J.left J.m₁ + (2 * J.left.m - tpos J.left J.m₁) + 7 by omega]
  exact walk_box J.left J.m₁ 7 le_rfl

/-- **Every tour position of `C₁` (before its last vertex) is covered by the correspondence.** -/
theorem left_cover₁ {i : ℕ} (hi : i < 2 * J.left.m) :
    ∃ d < lL1 J + lL2 J, dq (lL1 J) (lδ J) d =
      dOf (chainModel J.left).W.n (6 + tpos J.left J.m₁) (6 + i) := by
  have hτ' := tpos_lt J.left J.m₁
  have hn₂ := cm_n J.left
  have hm2 : J.left.m = J.m₁ := rfl
  rw [hn₂, FuseMath.dOf_six (by omega) (by omega)]
  refine ⟨if (if tpos J.left J.m₁ ≤ i then i - tpos J.left J.m₁
      else i + (2 * J.left.m + 7) - tpos J.left J.m₁) < lL1 J
    then (if tpos J.left J.m₁ ≤ i then i - tpos J.left J.m₁
      else i + (2 * J.left.m + 7) - tpos J.left J.m₁)
    else (if tpos J.left J.m₁ ≤ i then i - tpos J.left J.m₁
      else i + (2 * J.left.m + 7) - tpos J.left J.m₁) - lδ J, ?_, ?_⟩ <;>
  · simp only [lL1, lL2, lδ, dq]
    split_ifs <;> omega

end Junction
/-! ## Lemma (Q) -/

section Query

variable (J : Merge.Junction)

/-- **Lemma (Q): a query sees `C₁` from the label of its region.**  Let the initial part of the
horizontal ray from `z` (not above the top of `C₁`) lie in the region `G` of `F₂⁺` (model of `C`),
and let the first hit of the ray in `C` be a point of `C₁` not on `C₂`.  Then the initial part of
the ray lies in a region `V` of `S₁` (model of `C₁`), and `V` is a label of `G`. -/
theorem query_left (hP : J.P.Simple) (hT1 : TopStrict J.left) {S₁ : Set (Set Point)}
    (hS₁ : S₁ ⊆ Merge.augChords J.left) (hS₁f : S₁.Finite) {G : Set Point}
    (hG : G ∈ (chainModel J.whole).regions (F₁plus J S₁)) {z : Point}
    (hz : z.2 ≤ J.left.top.2) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hini : ∀ᶠ s in 𝓝[>] (0 : ℝ), rayPt z σ s ∈ G)
    (hw2 : rayPt z σ (J.whole.hitParam z σ) ∈ J.left.set)
    (hw1 : rayPt z σ (J.whole.hitParam z σ) ∉ J.right.set) :
    ∃ V ∈ (chainModel J.left).regions S₁, (∀ᶠ s in 𝓝[>] (0 : ℝ), rayPt z σ s ∈ V) ∧
      LLabel J S₁ G V := by
  have hCorr := corr_left J hP hT1 hS₁ hS₁f
  have hM := hCorr.hM
  have hM₂ := hCorr.hM₂
  have hFs : F₁plus J S₁ ⊆ Merge.augChords J.whole := F₁plus_subset J hS₁
  have hFf : (F₁plus J S₁).Finite := F₁plus_finite J hS₁f
  have hGd : G ∈ regionsIn J.whole.dom (F₁plus J S₁) := hG
  have hGfree : G ⊆ freeIn J.whole.dom (F₁plus J S₁) := Chazelle.Chain.regionsIn_subset hGd
  have hfree : Merge.FreeAt J.whole z σ := hini.mono fun t ht => (hGfree ht).1
  have hz' : z.2 ≤ J.whole.top.2 := hz.trans J.left_top_le
  obtain ⟨hT, hwD, hdom⟩ := Merge.hit_of_freeAt J.whole hz' hσ hfree
  set T := J.whole.hitParam z σ with hTdef
  set w := rayPt z σ T with hwdef
  have hray := ray_subset_region J.whole hFs hGd hσ hT hdom hini
  have hnσ : -σ = 1 ∨ -σ = -1 := by rcases hσ with rfl | rfl <;> norm_num
  have hback : ∀ s, rayPt w (-σ) s = rayPt z σ (T - s) := by
    intro s; apply point_ext <;> simp [rayPt, hwdef]; ring
  have hwy : w.2 = z.2 := by simp [hwdef, rayPt]
  have hbackG : ∀ s, 0 < s → s < T → rayPt w (-σ) s ∈ G := fun s h0 h1 => by
    rw [hback]; exact hray _ (by linarith) (by linarith)
  have happG : ∀ᶠ s in 𝓝[>] (0 : ℝ), rayPt w (-σ) s ∈ G := by
    filter_upwards [Ioo_mem_nhdsGT hT] with s hs
    exact hbackG s hs.1 hs.2
  have hbackD : ∀ s, 0 < s → s < T → rayPt w (-σ) s ∈ J.left.dom := fun s h0 h1 => by
    refine dom_left J ?_ ?_
    · rw [hback]; exact hdom _ (by linarith) (by linarith)
    · simp only [rayPt_snd]; rw [hwy]; exact hz
  -- the hit point is neither the shared vertex nor the top of `C₁`
  have hwv : w ≠ J.shared := fun h => hw1 (h ▸ J.shared_mem_right)
  have hwt : w ≠ J.left.top := by
    intro hwt
    have hkt : J.left.topIdx ≤ J.whole.m := by
      have := J.left.topIdx_le
      simp only [Merge.Junction.whole_m, Merge.Junction.left_m] at this ⊢
      omega
    have hvert : J.whole.vertex (J.left.topIdx) = J.left.top :=
      Merge.Junction.whole_vertex J _
    have hdf : J.whole.DirFree (J.left.topIdx) (-σ) := by
      unfold Chain.DirFree
      filter_upwards [Ioo_mem_nhdsGT hT] with s hs
      rw [hvert, ← hwt, hback]
      exact hdom _ (by linarith [hs.2]) (by linarith [hs.1])
    have he : J.whole.chordSet (J.left.topIdx) (-σ) ∈ F₁plus J S₁ :=
      Or.inr ⟨-σ, hnσ, hdf, rfl⟩
    obtain ⟨hpar, -, -⟩ := Merge.hit_of_freeAt J.whole (J.whole.vertex_snd_le_top hkt) hnσ hdf
    have hpar' : 0 < J.whole.chordParam (J.left.topIdx) (-σ) := hpar
    set s := min (T / 2) (J.whole.chordParam (J.left.topIdx) (-σ) / 2) with hs
    have hs0 : 0 < s := lt_min (by linarith) (by linarith)
    have hsT : s < T := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hsP : s < J.whole.chordParam (J.left.topIdx) (-σ) :=
      lt_of_le_of_lt (min_le_right _ _) (by linarith)
    have hmem : rayPt w (-σ) s ∈ J.whole.chordSet (J.left.topIdx) (-σ) := by
      rw [J.whole.chordSet_eq_openChordSet_union hkt hnσ hdf]
      left
      refine ⟨s, ⟨hs0, hsP⟩, ?_⟩
      rw [hvert, ← hwt]
    exact (hGfree (hbackG s hs0 hsT)).2 ⟨_, he, hmem⟩
  -- a position of the walk of `C₁` at the hit point, whose sector contains the backward ray
  have hT2' : (0 : ℝ) < T / 2 := by linarith
  have hee : w ≠ rayPt w (-σ) (T / 2) := by
    intro h
    have := congrArg Prod.fst h
    simp only [rayPt_fst] at this
    rcases hσ with rfl | rfl <;> linarith
  have hopen : ∀ s ∈ Ioo (0 : ℝ) 1, lerp w (rayPt w (-σ) (T / 2)) s ∈ J.left.dom := by
    intro s hs
    have e : lerp w (rayPt w (-σ) (T / 2)) s = rayPt w (-σ) (s * (T / 2)) := by
      apply point_ext <;> simp [lerp, rayPt]; ring
    rw [e]
    exact hbackD _ (by nlinarith [hs.1]) (by nlinarith [hs.2])
  have hP₂ : J.left.P.Simple := hP
  obtain ⟨p₂, t₂, hp₂, ht₂, ht₂1, hpt₂, hl₂⟩ :=
    J.left.sideSees_chordEnd hP₂ J.left.sideBeta hee (by simp [rayPt]) hopen (Or.inl hw2)
  obtain ⟨i, hi, rfl⟩ := pos_tour_of_mem_set J.left J.left.sideBeta hp₂ ht₂ ht₂1
    (by rw [hpt₂]; exact hw2) (by rw [hpt₂]; exact hwt)
  -- the corresponding position of the walk of `C`
  obtain ⟨d, hd, hdq⟩ := left_cover₁ J hi
  have hn₂ := cm_n J.left
  have hn := cm_n J.whole
  have hg' : 6 + tpos J.left J.m₁ < (chainModel J.left).W.n := hCorr.hg'
  have hpos₂ : (6 + tpos J.left J.m₁ + dq (lL1 J) (lδ J) d) % (chainModel J.left).W.n = i + 6 := by
    rw [hdq, show i + 6 = 6 + i by ring]
    exact add_dOf hg' (by rw [hn₂]; omega)
  have hpt₂' : sidePt (chainModel J.left).W (i + 6) t₂ = w := hpt₂
  set P := (6 + tpos J.whole (J.m₁ + 2 * J.m₂) + d) % (chainModel J.whole).W.n with hPdef
  have hPn : P < (chainModel J.whole).W.n := Nat.mod_lt _ hCorr.n_pos
  have hptW : sidePt (chainModel J.whole).W P t₂ = w := by
    rw [hPdef, hCorr.sidePt_eq hd t₂, hpos₂]; exact hpt₂'
  have hL1pos : 0 < lL1 J := by
    have := tpos_lt J.left J.m₁
    have hm2 : J.left.m = J.m₁ := rfl
    have := J.one_le_m₁
    unfold lL1; split_ifs <;> omega
  have hsecd : t₂ = 0 → d ≠ 0 ∧ d ≠ lL1 J := by
    intro h0
    refine ⟨fun hd0 => hwv ?_, fun hdL => hwt ?_⟩
    · rw [← hpt₂', h0, Chazelle.Chain.sidePt_zero, ← hpos₂, hd0,
        show dq (lL1 J) (lδ J) 0 = 0 by unfold dq; split_ifs; omega, add_zero,
        Nat.mod_eq_of_lt hg']
      exact left_vtx0 J
    · have hδ : 0 < lδ J := by
        by_contra hδ0
        have := hCorr.hδ (by omega)
        omega
      rw [← hpt₂', h0, Chazelle.Chain.sidePt_zero, ← hpos₂, hdL,
        show dq (lL1 J) (lδ J) (lL1 J) = lL1 J + lδ J by unfold dq; split_ifs <;> omega]
      exact left_split_top J hδ
  have hsecEq : sideLeft (chainModel J.whole).W P t₂ =
      sideLeft (chainModel J.left).W (i + 6) t₂ := by
    rw [hPdef, hCorr.sideLeft_eq hd hsecd, hpos₂]
  have hsec₂ : ∀ s > 0, sideLeft (chainModel J.left).W (i + 6) t₂
      (rayPt (sidePt (chainModel J.left).W (i + 6) t₂) (-σ) s) := by
    intro s hs
    have hl' : sideLeft (chainModel J.left).W (i + 6) t₂
        (rayPt (sidePt (chainModel J.left).W (i + 6) t₂) (-σ) (T / 2)) := by
      rw [hpt₂']; exact hl₂
    exact (sideLeft_rayPt_iff _ _ t₂ (-σ) hT2' hs).1 hl'
  have hsecW : ∀ s > 0, sideLeft (chainModel J.whole).W P t₂
      (rayPt (sidePt (chainModel J.whole).W P t₂) (-σ) s) := by
    intro s hs
    rw [hsecEq, hptW, ← hpt₂']
    exact hsec₂ s hs
  have happW : ∀ᶠ s in 𝓝[>] (0 : ℝ),
      rayPt (sidePt (chainModel J.whole).W P t₂) (-σ) s ∈ G := by
    rw [hptW]; exact happG
  -- the region of `S₁` of the backward ray
  have hnearS : ∀ c ∈ S₁, ∀ᶠ s in 𝓝[>] (0 : ℝ), rayPt w (-σ) s ∉ c := by
    intro c hc
    obtain ⟨hL, hR⟩ := J.end_mem_fusion hP hS₁ (empty_subset _) (Or.inl hc)
    obtain ⟨y, a, b, hH, -, rfl, hl, hr⟩ := Merge.augChords_spec (hS₁ hc)
    by_cases hwc : w ∈ Visibility.hseg y a b
    · have hwD₂ : w ∉ J.left.dom := fun h => J.left.not_mem_set_of_mem_dom h hw2
      have hwend : w = (a, y) ∨ w = (b, y) := by
        obtain ⟨hq2, hqa, hqb⟩ := hwc
        rcases hqa.lt_or_eq with h1 | h1
        · rcases hqb.lt_or_eq with h2 | h2
          · exact absurd (show w ∈ J.left.dom by
              rw [show w = (w.1, y) from Prod.ext rfl hq2]
              exact hH.open_mem w.1 h1 h2) hwD₂
          · right; exact Prod.ext h2 hq2
        · left; exact Prod.ext h1.symm hq2
      obtain ⟨e, he, hwe, hec⟩ : ∃ e ∈ J.fusion S₁ ∅, w ∈ e ∧ e ⊆ Visibility.hseg y a b := by
        rcases hwend with h | h
        · have hlw : Merge.lend (Visibility.hseg y a b) = w := by rw [hl, h]
          rw [hlw] at hL
          exact hL hwv
        · have hrw : Merge.rend (Visibility.hseg y a b) = w := by rw [hr, h]
          rw [hrw] at hR
          exact hR hwv
      obtain ⟨y', a', b', hH', -, rfl⟩ := F₁plus_subset J hS₁ (Or.inl he)
      obtain ⟨ε, hε, hsub⟩ := ray_sub_hseg hH'.lt hec hwe hwend hnσ
      filter_upwards [Ioo_mem_nhdsGT (lt_min hε hT)] with s hs hsc
      have hsε : s < ε := lt_of_lt_of_le hs.2 (min_le_left _ _)
      have hsT : s < T := lt_of_lt_of_le hs.2 (min_le_right _ _)
      exact (hGfree (hbackG s hs.1 hsT)).2 ⟨_, Or.inl he, hsub s hs.1 hsε hsc⟩
    · have hcont : Tendsto (fun s => rayPt w (-σ) s) (𝓝[>] (0 : ℝ)) (𝓝 w) := by
        have := ((Chazelle.Visibility.continuous_rayPt w (-σ)).tendsto 0).mono_left
          (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
        rwa [Chazelle.Visibility.rayPt_zero] at this
      exact hcont ((Chazelle.Chain.isClosed_hseg y a b).isOpen_compl.mem_nhds hwc)
  have hfreeS₁ : ∀ᶠ s in 𝓝[>] (0 : ℝ), rayPt w (-σ) s ∈ freeIn J.left.dom S₁ := by
    have hall := (hS₁f.eventually_all (p := fun c s => rayPt w (-σ) s ∉ c)).2 hnearS
    filter_upwards [hall, Ioo_mem_nhdsGT hT] with s hs hsT
    refine ⟨hbackD s hsT.1 hsT.2, ?_⟩
    rintro ⟨c, hc, hxc⟩
    exact hs c hc hxc
  obtain ⟨ε₀, hε₀, hε₀sub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hfreeS₁
  have hε₀' : (0 : ℝ) < ε₀ := hε₀
  have hx₀ : rayPt w (-σ) (ε₀ / 2) ∈ freeIn J.left.dom S₁ :=
    hε₀sub ⟨by linarith, by linarith⟩
  set V := connectedComponentIn (freeIn J.left.dom S₁) (rayPt w (-σ) (ε₀ / 2)) with hVdef
  have hV : V ∈ (chainModel J.left).regions S₁ := Chazelle.Chain.mem_regionsIn hx₀
  have hsubV : rayPt w (-σ) '' Ioo 0 ε₀ ⊆ V := by
    refine subset_region hV (isPreconnected_Ioo.image _
      (Chazelle.Visibility.continuous_rayPt w (-σ)).continuousOn) ?_
      ⟨ε₀ / 2, ⟨by linarith, by linarith⟩, rfl⟩ (mem_connectedComponentIn hx₀)
    rintro _ ⟨s, hs, rfl⟩
    exact hε₀sub hs
  have happV : ∀ᶠ s in 𝓝[>] (0 : ℝ), rayPt w (-σ) s ∈ V := by
    filter_upwards [Ioo_mem_nhdsGT hε₀'] with s hs
    exact hsubV ⟨s, hs, rfl⟩
  have hzV : ∀ᶠ s in 𝓝[>] (0 : ℝ), rayPt z σ s ∈ V := by
    have hall := ray_subset_region J.left hS₁ hV hnσ hT hbackD happV
    filter_upwards [Ioo_mem_nhdsGT hT] with s hs
    have := hall (T - s) (by linarith [hs.2]) (by linarith [hs.1])
    rwa [hback, show T - (T - s) = s by ring] at this
  refine ⟨V, hV, hzV, ?_⟩
  have happV' : ∀ᶠ s in 𝓝[>] (0 : ℝ),
      rayPt (sidePt (chainModel J.left).W (i + 6) t₂) (-σ) s ∈ V := by
    rw [hpt₂']; exact happV
  have hFs' : F₁plus J S₁ ⊆ (chainModel J.whole).Adm := hFs
  have hS₁' : S₁ ⊆ (chainModel J.left).Adm := hS₁
  rcases ht₂.lt_or_eq with htpos | ht0
  · -- inside a walk edge: the position itself
    have ht' : t₂ ∈ Ioo (0 : ℝ) 1 := ⟨htpos, ht₂1⟩
    obtain ⟨hcutW, hfW⟩ := approach_edge hM hFs' hFf hG hPn ht' hnσ hsecW happW
    obtain ⟨-, hfV⟩ := approach_edge hM₂ hS₁' hS₁f hV hp₂ ht' hnσ hsec₂ happV'
    exact ⟨d, hd, t₂, ht', hcutW, hfW, by rw [hpos₂]; exact hfV⟩
  -- at a walk vertex: a side where both walks face the regions
  subst ht0
  obtain ⟨hd0, hdL⟩ := hsecd rfl
  have hP1 : 1 ≤ P := by
    by_contra hP0
    have hP0' : P = 0 := by omega
    have h0 := (J.whole.sidePt_box J.whole.sideBeta 0).1
    have h1 : sidePt (chainModel J.whole).W P 0 =
        (J.whole.top.1 + 0 * (-J.whole.radius - J.whole.top.1), J.whole.radius) := by
      rw [hP0']; try exact h0
    have hy := congrArg Prod.snd (hptW.symm.trans h1)
    simp only at hy
    have := J.whole.top_snd_lt_radius
    rw [hwy] at hy
    linarith
  have hvv : (chainModel J.whole).W.vtx P = (chainModel J.left).W.vtx (i + 6) := by
    rw [← Chazelle.Chain.sidePt_zero, ← Chazelle.Chain.sidePt_zero, hptW, hpt₂']
  have hbb : (chainModel J.whole).W.vtx ((P + 1) % (chainModel J.whole).W.n) =
      (chainModel J.left).W.vtx ((i + 6 + 1) % (chainModel J.left).W.n) := by
    have := hCorr.sideNext_eq hd
    rw [hpos₂] at this
    exact this
  have haa : (chainModel J.whole).W.vtx ((P + (chainModel J.whole).W.n - 1) %
      (chainModel J.whole).W.n) = (chainModel J.left).W.vtx ((i + 6 + (chainModel J.left).W.n - 1) %
      (chainModel J.left).W.n) := by
    have := hCorr.sidePrev_eq hd (t := 0) hsecd
    rw [hpos₂] at this
    unfold sidePrev at this
    rw [ite_eq_left rfl, ite_eq_left rfl] at this
    exact this
  obtain ⟨hWnc, hWc⟩ := approach_vertex hM hFs' hFf hG hPn hP1 hnσ hsecW happW
  obtain ⟨hVnc, hVc⟩ := approach_vertex hM₂ hS₁' hS₁f hV hp₂ (by omega) hnσ hsec₂ happV'
  rw [hbb, haa, hvv] at hWc
  have key : (∀ᶠ s in 𝓝[>] (0 : ℝ), (chainModel J.whole).Faces P s G ∧
        (chainModel J.left).Faces (i + 6) s V) ∨
      (∀ᶠ s in 𝓝[>] (0 : ℝ), (chainModel J.whole).Faces (P - 1) (1 - s) G ∧
        (chainModel J.left).Faces (i + 6 - 1) (1 - s) V) := by
    by_cases hcW : (chainModel J.whole).IsCut (F₁plus J S₁) ((P : ℝ) + 0)
    · obtain ⟨hd1, hA, hB⟩ := hWc hcW
      rcases hd1 with h | h
      · left
        have h2 : ∀ᶠ s in 𝓝[>] (0 : ℝ), (chainModel J.left).Faces (i + 6) s V := by
          by_cases hc2 : (chainModel J.left).IsCut S₁ (((i + 6 : ℕ) : ℝ) + 0)
          · exact (hVc hc2).2.1 h
          · exact (hVnc hc2).1
        exact (hA h).and h2
      · right
        have h2 : ∀ᶠ s in 𝓝[>] (0 : ℝ), (chainModel J.left).Faces (i + 6 - 1) (1 - s) V := by
          by_cases hc2 : (chainModel J.left).IsCut S₁ (((i + 6 : ℕ) : ℝ) + 0)
          · exact (hVc hc2).2.2 h
          · exact (hVnc hc2).2
        exact (hB h).and h2
    · by_cases hc2 : (chainModel J.left).IsCut S₁ (((i + 6 : ℕ) : ℝ) + 0)
      · obtain ⟨hd2, hA2, hB2⟩ := hVc hc2
        rcases hd2 with h | h
        · left; exact (hWnc hcW).1.and (hA2 h)
        · right; exact (hWnc hcW).2.and (hB2 h)
      · left; exact (hWnc hcW).1.and (hVnc hc2).1
  rcases key with key | key
  · obtain ⟨s, ⟨⟨hfW, hfV⟩, hnc⟩, hs⟩ := ((key.and
      (eventually_not_cut_after hM hFs' hFf (P : ℝ))).and (Ioo_mem_nhdsGT one_pos)).exists
    exact ⟨d, hd, s, hs, hnc, hfW, by rw [hpos₂]; exact hfV⟩
  · obtain ⟨s, ⟨⟨hfW, hfV⟩, hnc⟩, hs⟩ := ((key.and
      (eventually_not_cut_before hM hFs' hFf (P : ℝ))).and (Ioo_mem_nhdsGT one_pos)).exists
    have hn0 : 0 < (chainModel J.whole).W.n := hCorr.n_pos
    have hPm : (6 + tpos J.whole (J.m₁ + 2 * J.m₂) + (d - 1)) % (chainModel J.whole).W.n = P - 1 := by
      rw [← mod_pred_mod hn0 _ (show 1 ≤ d by omega)]
      exact prev_mod hPn hP1
    have hdq1 : dq (lL1 J) (lδ J) (d - 1) = dq (lL1 J) (lδ J) d - 1 := by
      unfold dq; split_ifs <;> omega
    have hdq0 : 1 ≤ dq (lL1 J) (lδ J) d := by unfold dq; split_ifs <;> omega
    have hPm₂ : (6 + tpos J.left J.m₁ + dq (lL1 J) (lδ J) (d - 1)) % (chainModel J.left).W.n =
        i + 6 - 1 := by
      rw [hdq1, ← mod_pred_mod hCorr.n₂_pos _ hdq0, hpos₂]
      exact prev_mod hp₂ (by omega)
    refine ⟨d - 1, by omega, 1 - s, ⟨by linarith [hs.2], by linarith [hs.1]⟩, ?_, ?_, ?_⟩
    · rw [hPm, Nat.cast_sub hP1]
      push_cast
      rw [show (P : ℝ) - 1 + (1 - s) = P - s by ring]
      exact hnc
    · rw [hPm]; exact hfW
    · rw [hPm₂]; exact hfV

end Query
section Answer

variable (J : Merge.Junction)


/-- **Answering a query from the label of its region** (below both tops).  Let the initial part of
the ray from `z` lie in the region `U₁` of `S₂` (model of `C₂`) and in the region `G` of `F₂⁺`
(model of `C`), and let `lab` be the label of `G` whenever `G` has one.  If `L₁`, `L₂` contain the
arcs of `U₁` and of `lab` (and possibly further pairs), the direction is free for `C` and the
first hit of the ray on the union of these arcs is the first hit of `C`. -/
theorem answer_of_labelL (hP : J.P.Simple) (hT1 : TopStrict J.left) {Q : Polygon}
    {S₂ S₁ : Set (Set Point)} (hS₂ : (chainModel J.right).ChordFamily Q S₂)
    (hS₁ : (chainModel J.left).ChordFamily Q S₁) {U₁ : Set Point}
    (hU₁ : U₁ ∈ (chainModel J.right).regions S₂) {G : Set Point}
    (hG : G ∈ (chainModel J.whole).regions (F₁plus J S₁)) {z : Point}
    (hz₁ : z.2 ≤ J.right.top.2) (hz₂ : z.2 ≤ J.left.top.2) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (h₁ : ∀ᶠ t in 𝓝[>] (0 : ℝ), rayPt z σ t ∈ U₁) (hG' : ∀ᶠ t in 𝓝[>] (0 : ℝ), rayPt z σ t ∈ G)
    {lab : Set Point}
    (hlab : ∀ V ∈ (chainModel J.left).regions S₁, LLabel J S₁ G V → V = lab)
    (L₁ L₂ : List (ℝ × ℝ))
    (hL₁' : ∀ a b, (chainModel J.right).IsArc S₂ U₁ a b → (a, b) ∈ L₁)
    (hL₂' : ∀ a b, (chainModel J.left).IsArc S₁ lab a b → (a, b) ∈ L₂) :
    Merge.FreeAt J.whole z σ ∧
      FirstHit (arcsOf (chainModel J.right) L₁ ∪ arcsOf (chainModel J.left) L₂) z σ
        (J.whole.hitParam z σ) := by
  have hGd : G ∈ regionsIn J.whole.dom (F₁plus J S₁) := hG
  have hGfree : G ⊆ freeIn J.whole.dom (F₁plus J S₁) := Chazelle.Chain.regionsIn_subset hGd
  have hfree : Merge.FreeAt J.whole z σ := hG'.mono fun t ht => (hGfree ht).1
  refine ⟨hfree, ?_⟩
  have hz' : z.2 ≤ J.whole.top.2 := hz₂.trans J.left_top_le
  obtain ⟨hT, hwD, hdom⟩ := Merge.hit_of_freeAt J.whole hz' hσ hfree
  set T := J.whole.hitParam z σ with hTdef
  have hP₁ : J.right.P.Simple := hP
  have hP₂ : J.left.P.Simple := hP
  have hy : ∀ t, (rayPt z σ t).2 = z.2 := fun t => rfl
  -- before `T` the ray avoids every arc
  have havoid : ∀ t, 0 < t → t < T →
      rayPt z σ t ∉ arcsOf (chainModel J.right) L₁ ∪ arcsOf (chainModel J.left) L₂ := by
    intro t h0 h1 hmem
    have hx := hdom t h0 h1
    rcases hmem with hm | hm
    · simp only [arcsOf, mem_iUnion] at hm
      obtain ⟨ab, -, hab⟩ := hm
      exact arcSet_subset_compl_dom J.right hP₁ _ _ hab
        (dom_right J hx (by rw [hy]; exact hz₁))
    · simp only [arcsOf, mem_iUnion] at hm
      obtain ⟨ab, -, hab⟩ := hm
      exact arcSet_subset_compl_dom J.left hP₂ _ _ hab
        (dom_left J hx (by rw [hy]; exact hz₂))
  refine ⟨hT, ?_, havoid⟩
  by_cases hcase : rayPt z σ T ∈ J.left.set ∧ rayPt z σ T ∉ J.right.set
  · -- the hit is on `C₁`: the label is the region of the ray
    obtain ⟨V, hV, hzV, hlV⟩ :=
      query_left J hP hT1 hS₁.2.1 hS₁.1 hG hz₂ hσ hG' hcase.1 hcase.2
    have hVl := hlab V hV hlV
    subst hVl
    have hF₂ := firstHit_arcs J.left hP₂ hS₁ hV hz₂ hσ hzV L₂ hL₂'
    have hfree₂ : Merge.FreeAt J.left z σ := by
      filter_upwards [hfree] with t ht
      exact dom_left J ht (by rw [hy]; exact hz₂)
    obtain ⟨hT₂, hw₂D, hdom₂⟩ := Merge.hit_of_freeAt J.left hz₂ hσ hfree₂
    have hTT : J.left.hitParam z σ = T := by
      rcases lt_trichotomy (J.left.hitParam z σ) T with h | h | h
      · exact absurd (dom_left J (hdom _ hT₂ h) (by rw [hy]; exact hz₂)) hw₂D
      · exact h
      · exact absurd hcase.1 (J.left.not_mem_set_of_mem_dom (hdom₂ T hT h))
    right
    rw [← hTT]
    exact hF₂.2.1
  · -- otherwise the hit is off the domain of `C₂`
    have hF₁ := firstHit_arcs J.right hP₁ hS₂ hU₁ hz₁ hσ h₁ L₁ hL₁'
    have hfree₁ : Merge.FreeAt J.right z σ :=
      h₁.mono fun t ht => (Chazelle.Chain.regionsIn_subset hU₁ ht).1
    obtain ⟨hT₁, hw₁D, hdom₁⟩ := Merge.hit_of_freeAt J.right hz₁ hσ hfree₁
    have hwD₁ : rayPt z σ T ∉ J.right.dom := by
      intro hmem
      rcases (Merge.not_mem_dom_iff J.whole (p := rayPt z σ T) (by rw [hy]; exact hz')).1 hwD
        with h | h
      · apply h
        rw [← FuseMath.radius_of_P J (C' := J.right) rfl]
        exact J.right.dom_subset_box hmem
      · rw [J.whole_set] at h
        rcases h with h | h
        · exact hcase ⟨h, fun h' => J.right.not_mem_set_of_mem_dom hmem h'⟩
        · exact J.right.not_mem_set_of_mem_dom hmem h
    have hTT : J.right.hitParam z σ = T := by
      rcases lt_trichotomy (J.right.hitParam z σ) T with h | h | h
      · exact absurd (dom_right J (hdom _ hT₁ h) (by rw [hy]; exact hz₁)) hw₁D
      · exact h
      · exact absurd (hdom₁ T hT h) hwD₁
    left
    rw [← hTT]
    exact hF₁.2.1

end Answer

end Sweep

end

end Chazelle.Core
