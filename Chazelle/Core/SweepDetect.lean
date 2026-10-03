module

public import Chazelle.Core.SweepLocal

/-!
# The sweep (WP-D), part 13: detection shots (soundness)

The event loop of the sweep finds the next event on the walk of `C₁` by shooting, in the model of
`C₁`, from an endpoint `a` of a candidate chord of `S₂` at the arcs of the current region `U` of
`S₁` (the region of the current window).  The first hit `w` on those arcs need not be the first
point of the walk hit by the ray: the ray may leave the domain before `w` and re-enter it.

* `not_mem_dom_of_boundary`: a point of the ray that is a limit of points of a region but is not
  in it lies off the domain (it is not on a chord: a horizontal ray meets a chord only along it).
* `ray_in_region_of_firstHit` (**soundness of a detection shot**): if the ray arrives at the first
  hit `w` on the arcs of `U` from inside `U`, the whole ray before `w` lies in `U`; so `w` is the
  first point of the walk hit by the ray, and the segment from `a` to `w` is free.
-/

namespace Chazelle.Core

@[expose] public section

open Set Filter Topology Metric
open Chazelle.Chain (freeIn regionsIn)
open Chazelle.Visibility (rayPt rayPt_fst rayPt_snd)
open Chazelle.Geometry (lerp point_ext)

namespace Sweep

section ChainModel

variable (C : Chain)

/-- The ray points from a later origin, backwards. -/
theorem rayPt_back (a : Point) (σ τ' s : ℝ) :
    rayPt (rayPt a σ τ') (-σ) s = rayPt a σ (τ' - s) := by
  apply point_ext <;> simp [rayPt] <;> ring

/-- **A limit point of a region on a horizontal ray is off the domain** (or in the region): if the
ray points just after `s₀` lie in the region `U` of an admissible family, and the point at `s₀`
is not in `U`, then it is off the domain. -/
theorem not_mem_dom_of_boundary (hP : C.P.Simple) {Q : Polygon} {F : Set (Set Point)}
    (hFam : (chainModel C).ChordFamily Q F) {U : Set Point}
    (hU : U ∈ (chainModel C).regions F) {a : Point} {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {s₀ : ℝ}
    (hafter : ∀ᶠ s in 𝓝[>] s₀, rayPt a σ s ∈ U) (hnot : rayPt a σ s₀ ∉ U) :
    rayPt a σ s₀ ∉ C.dom := by
  have hM : WalkAx (chainModel C) := FactsChain.walkAx C hP
  have hsys := hM.sys F hFam.2.1 hFam.1
  set w := rayPt a σ s₀ with hw
  intro hwD
  by_cases hwc : w ∈ ⋃₀ F
  · -- `w` on a chord: it is inside the chord, so the ray runs along the chord near `w`
    obtain ⟨e, heF, hwe⟩ := hwc
    have hUfree : U ⊆ freeIn C.dom F := Chazelle.Chain.regionsIn_subset hU
    obtain ⟨ea, eb, hab, hcab, hy, -, hwa, hwb⟩ := hM.ends _ (hFam.2.1 heF)
    obtain ⟨⟨pA, tA, hAt, hApt⟩, -⟩ := hwa
    obtain ⟨⟨pB, tB, hBt, hBpt⟩, -⟩ := hwb
    have hAD : ea ∉ C.dom := by
      rw [← hApt]; exact hM.trace pA hAt.1 tA hAt.2.1 (le_of_lt hAt.2.2.1)
    have hBD : eb ∉ C.dom := by
      rw [← hBpt]; exact hM.trace pB hBt.1 tB hBt.2.1 (le_of_lt hBt.2.2.1)
    rw [hcab] at hwe
    obtain ⟨u, hu0, hu1, hu⟩ := Geometry.mem_segment_iff_lerp.1 hwe
    have hu0' : 0 < u := by
      rcases hu0.lt_or_eq with h | h
      · exact h
      · exfalso; rw [← h, Geometry.lerp_zero] at hu; exact hAD (hu ▸ hwD)
    have hu1' : u < 1 := by
      rcases hu1.lt_or_eq with h | h
      · exact h
      · exfalso; rw [h, Geometry.lerp_one] at hu; exact hBD (hu ▸ hwD)
    have hd : eb.1 - ea.1 ≠ 0 := by
      intro h0
      exact hab (Prod.ext (by linarith) hy)
    have hw1 : w.1 = ea.1 + u * (eb.1 - ea.1) := by
      rw [hu]; simp [Geometry.lerp_fst]
    have hw2 : w.2 = ea.2 := by
      rw [hu]; simp [Geometry.lerp_snd, hy]
    set v : ℝ → ℝ := fun s => u + σ * (s - s₀) / (eb.1 - ea.1) with hv
    have hvc : ContinuousAt v s₀ := by rw [hv]; fun_prop
    have hvs₀ : v s₀ = u := by simp [hv]
    have hev : ∀ᶠ s in 𝓝[>] s₀, v s ∈ Ioo (0 : ℝ) 1 :=
      nhdsWithin_le_nhds (hvc.tendsto.eventually (by rw [hvs₀]; exact Ioo_mem_nhds hu0' hu1'))
    obtain ⟨s, hsU, hsv⟩ := (hafter.and hev).exists
    apply (hUfree hsU).2
    refine ⟨e, heF, ?_⟩
    rw [hcab]
    refine Geometry.mem_segment_iff_lerp.2 ⟨v s, le_of_lt hsv.1, le_of_lt hsv.2, ?_⟩
    have hwx : w.1 = a.1 + σ * s₀ := by simp [hw, rayPt]
    have hwy : w.2 = a.2 := by simp [hw, rayPt]
    have key : v s * (eb.1 - ea.1) = u * (eb.1 - ea.1) + σ * (s - s₀) := by
      simp only [hv]; field_simp
    apply point_ext
    · simp only [Geometry.lerp_fst, rayPt_fst]
      linarith
    · simp only [Geometry.lerp_snd, rayPt_snd]
      rw [← hy]; linarith
  · -- `w` free: its region is open and meets `U`
    have hwfree : w ∈ freeIn C.dom F := ⟨hwD, hwc⟩
    have hU' : connectedComponentIn (freeIn C.dom F) w ∈ regionsIn C.dom F :=
      Chazelle.Chain.mem_regionsIn hwfree
    have hopen : IsOpen (connectedComponentIn (freeIn C.dom F) w) :=
      hsys.regionsIn_open subset_rfl hU'
    have hwmem : w ∈ connectedComponentIn (freeIn C.dom F) w := mem_connectedComponentIn hwfree
    have hc : ContinuousAt (fun s => rayPt a σ s) s₀ := by
      unfold rayPt; fun_prop
    have hev : ∀ᶠ s in 𝓝[>] s₀, rayPt a σ s ∈ connectedComponentIn (freeIn C.dom F) w :=
      nhdsWithin_le_nhds (hc.tendsto.eventually (hopen.mem_nhds hwmem))
    obtain ⟨s, hsU, hsV⟩ := (hafter.and hev).exists
    rcases Chazelle.Chain.regionsIn_eq_or_disjoint (hU : U ∈ regionsIn C.dom F) hU' with h | h
    · exact hnot (h ▸ hwmem)
    · exact Set.disjoint_left.1 h hsU hsV

/-- **Soundness of a detection shot.**  Let `w = rayPt a σ τ` be the first hit of the ray from
`a` on the union of a list of subarcs containing every arc of the region `U` (and possibly
more), and let the ray arrive at `w` from inside `U`.  Then the ray lies in `U` all the way from
`a` to `w`.  (Otherwise, at the last point before `w` where the ray is not in `U`, it would enter
`U` from the walk, at a point of an arc of `U`: an earlier hit.) -/
theorem ray_in_region_of_firstHit (hP : C.P.Simple) {Q : Polygon} {F : Set (Set Point)}
    (hFam : (chainModel C).ChordFamily Q F) {U : Set Point}
    (hU : U ∈ (chainModel C).regions F) {a : Point} (ha : a.2 ≤ C.top.2) {σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) (L : List (ℝ × ℝ))
    (hL : ∀ x y, (chainModel C).IsArc F U x y → (x, y) ∈ L) {τ : ℝ}
    (hhit : FirstHit (⋃ ab ∈ L, (chainModel C).arcSet ab.1 ab.2) a σ τ)
    (harr : ∀ᶠ s in 𝓝[<] τ, rayPt a σ s ∈ U) :
    ∀ s, 0 < s → s < τ → rayPt a σ s ∈ U := by
  have hU' : U ∈ regionsIn C.dom F := hU
  have hUD : U ⊆ C.dom := fun x hx => (Chazelle.Chain.regionsIn_subset hU' hx).1
  by_contra hne
  push Not at hne
  obtain ⟨s₁, hs₁0, hs₁τ, hs₁U⟩ := hne
  set S := {s : ℝ | 0 < s ∧ s < τ ∧ rayPt a σ s ∉ U} with hSdef
  have hS₁ : s₁ ∈ S := ⟨hs₁0, hs₁τ, hs₁U⟩
  have hbdd : BddAbove S := ⟨τ, fun s hs => le_of_lt hs.2.1⟩
  set s₀ := sSup S with hs₀
  have hs₁le : s₁ ≤ s₀ := le_csSup hbdd hS₁
  obtain ⟨l, hlτ, hl⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 harr
  have hSl : ∀ s ∈ S, s ≤ l := by
    intro s hs
    by_contra hsl
    push Not at hsl
    exact hs.2.2 (hl ⟨hsl, hs.2.1⟩)
  have hs₀l : s₀ ≤ l := csSup_le ⟨s₁, hS₁⟩ hSl
  have hs₀τ : s₀ < τ := lt_of_le_of_lt hs₀l hlτ
  have hs₀0 : 0 < s₀ := lt_of_lt_of_le hs₁0 hs₁le
  -- after `s₀` the ray is in `U`
  have hafter : ∀ s, s₀ < s → s < τ → rayPt a σ s ∈ U := by
    intro s h1 h2
    by_contra hs
    exact absurd (le_csSup hbdd ⟨lt_trans hs₀0 h1, h2, hs⟩) (not_le.2 h1)
  have hafterF : ∀ᶠ s in 𝓝[>] s₀, rayPt a σ s ∈ U := by
    filter_upwards [Ioo_mem_nhdsGT hs₀τ] with s hs
    exact hafter s hs.1 hs.2
  -- at `s₀` the ray is not in `U`
  have hnot : rayPt a σ s₀ ∉ U := by
    intro hin
    have hsys := (FactsChain.walkAx C hP).sys F hFam.2.1 hFam.1
    have hUo : IsOpen U := hsys.regionsIn_open subset_rfl hU'
    have hc : ContinuousAt (fun s => rayPt a σ s) s₀ := by
      unfold rayPt; fun_prop
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (hc.tendsto.eventually (hUo.mem_nhds hin))
    obtain ⟨s, hsS, hs⟩ := exists_lt_of_lt_csSup ⟨s₁, hS₁⟩ (show s₀ - ε < s₀ by linarith)
    have hss : s ≤ s₀ := le_csSup hbdd hsS
    exact hsS.2.2 (hball (Metric.mem_ball.2 (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)))
  have hwD := not_mem_dom_of_boundary C hP hFam hU hσ hafterF hnot
  -- the backward ray from a point after `s₀` exits the domain at `s₀`
  set τ' := (s₀ + τ) / 2 with hτ'
  have hτ'1 : s₀ < τ' := by rw [hτ']; linarith
  have hτ'2 : τ' < τ := by rw [hτ']; linarith
  set z := rayPt a σ τ' with hz
  have hnσ : -σ = 1 ∨ -σ = -1 := by rcases hσ with rfl | rfl <;> norm_num
  have hz2 : z.2 ≤ C.top.2 := by rw [hz, rayPt_snd]; exact ha
  have hini : ∀ᶠ s in 𝓝[>] (0 : ℝ), rayPt z (-σ) s ∈ U := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < τ' - s₀ by linarith)] with s hs
    rw [hz, rayPt_back]
    exact hafter _ (by linarith [hs.2]) (by linarith [hs.1])
  obtain ⟨x, y, harc, hmem⟩ := local_shoot C hP hFam hU hz2 hnσ hini
  have hfree : Merge.FreeAt C z (-σ) := hini.mono fun s hs => hUD hs
  obtain ⟨hT, hTD, hTdom⟩ := Merge.hit_of_freeAt C hz2 hnσ hfree
  have hTeq : C.hitParam z (-σ) = τ' - s₀ := by
    rcases lt_trichotomy (C.hitParam z (-σ)) (τ' - s₀) with h | h | h
    · exfalso
      apply hTD
      rw [hz, rayPt_back]
      exact hUD (hafter _ (by linarith) (by linarith))
    · exact h
    · exfalso
      have := hTdom (τ' - s₀) (by linarith) h
      rw [hz, rayPt_back, show τ' - (τ' - s₀) = s₀ by ring] at this
      exact hwD this
  rw [hTeq, hz, rayPt_back, show τ' - (τ' - s₀) = s₀ by ring] at hmem
  refine hhit.2.2 s₀ hs₀0 hs₀τ ?_
  simp only [mem_iUnion]
  exact ⟨(x, y), hL x y harc, hmem⟩

end ChainModel

end Sweep

end

end Chazelle.Core
