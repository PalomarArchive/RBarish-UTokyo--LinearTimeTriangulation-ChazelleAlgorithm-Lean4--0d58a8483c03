module

public import Chazelle.Core.SweepMachine15

/-!
# The sweep (WP-D), part 32: the abstract machine, one chord inside a walk edge

* `unique_at_edge`: at a position inside a walk edge at most one admissible chord is attached
  (both would leave the position in the only horizontal direction of the left half-plane of the
  edge, and would overlap).  So at a box-wall end of a top chord or of a wall piece the chord is
  alone, and `sideLabel_faced` applies.
-/

namespace Chazelle.Core

@[expose] public section

open Set Filter Topology Metric
open Chazelle.Chain (SideAttach sideInArc sidePt sideLeft sideCross freeIn regionsIn)
open Chazelle.Visibility (rayPt rayPt_fst rayPt_snd hseg)
open Chazelle.Geometry (lerp point_ext)
open WalkEmbed

namespace Sweep

/-- The horizontal direction in which an admissible chord leaves a position inside a walk edge: the
left half-plane of the edge contains `(w.1 + s·dir, w.2)` for small `s`. -/
theorem attach_edge_dir (C : Chain) (hP : C.P.Simple) {e : Set Point}
    (he : e ∈ Merge.augChords C) {p : ℕ} {t : ℝ} (ht0 : 0 < t)
    (hA : SideAttach (chainModel C).W e p t) :
    ∃ dir : ℝ, (dir = 1 ∨ dir = -1) ∧
      0 < dir * (((chainModel C).W.vtx p).2 - ((chainModel C).W.vtx ((p + 1) % (chainModel C).W.n)).2) ∧
      ∃ δ > (0 : ℝ), ∀ s, 0 ≤ s → s < δ →
        (((sidePt (chainModel C).W p t).1 + dir * s, (sidePt (chainModel C).W p t).2) : Point) ∈ e := by
  have hM : WalkAx (chainModel C) := FactsChain.walkAx C hP
  obtain ⟨hp, -, ht1, hwe, r₀, hr₀, hnear⟩ := hA
  set w := sidePt (chainModel C).W p t with hw
  have hwD : w ∉ C.dom := hM.trace p hp t ht0.le ht1.le
  obtain ⟨y, l, r, hH, -, rfl, -, -⟩ := Merge.augChords_spec he
  have hlr := hH.lt
  obtain ⟨hwy, hwl, hwr⟩ := hwe
  have hne := hM.nd p hp
  set u := (chainModel C).W.vtx p with hu
  set v := (chainModel C).W.vtx ((p + 1) % (chainModel C).W.n) with hv
  have hedge : ∀ x, sideLeft (chainModel C).W p t x ↔ 0 < det u v x :=
    fun x => Chazelle.Chain.sideLeft_edge hne ⟨ht0, ht1⟩ x
  have hwlerp : w = lerp u v t := rfl
  have hshift : ∀ α, det u v ((w.1 + α, w.2) : Point) = -α * (v.2 - u.2) := by
    intro α; rw [hwlerp]; exact det_lerp_shift u v t α
  set δ := min r₀ (r - l) / 2 with hδ
  have hδ0 : 0 < δ := by have : 0 < min r₀ (r - l) := lt_min hr₀ (by linarith); linarith
  have hδr : δ < r₀ := by have := min_le_left r₀ (r - l); linarith
  have hδl : δ < r - l := by have := min_le_right r₀ (r - l); linarith
  have hdist : ∀ α, |α| = δ → dist ((w.1 + α, w.2) : Point) w < r₀ := by
    intro α hα
    rw [Prod.dist_eq]
    simp only [sub_self, dist_self, Real.dist_eq, add_sub_cancel_left]
    rw [hα, max_eq_left hδ0.le]; exact hδr
  rcases hwl.lt_or_eq with hl | hl
  · rcases hwr.lt_or_eq with hr | hr
    · exfalso
      apply hwD
      rw [show w = ((w.1, y) : Point) from Prod.ext rfl hwy]
      exact hH.open_mem _ hl hr
    · -- `w` is the right end: the chord leaves it to the left
      have hx : sideLeft (chainModel C).W p t ((w.1 + -δ, w.2) : Point) :=
        hnear _ ⟨by simpa using hwy, by linarith, by linarith⟩
          (fun h => by have := congrArg Prod.fst h; simp at this; linarith)
          (hdist _ (by rw [abs_neg, abs_of_pos hδ0]))
      rw [hedge, hshift] at hx
      refine ⟨-1, Or.inr rfl, by nlinarith, r - l, by linarith, fun s hs0 hs1 => ?_⟩
      exact ⟨by simpa using hwy, by linarith, by linarith⟩
  · have hx : sideLeft (chainModel C).W p t ((w.1 + δ, w.2) : Point) :=
      hnear _ ⟨by simpa using hwy, by linarith, by linarith⟩
        (fun h => by have := congrArg Prod.fst h; simp at this; linarith)
        (hdist _ (abs_of_pos hδ0))
    rw [hedge, hshift] at hx
    refine ⟨1, Or.inl rfl, by nlinarith, r - l, by linarith, fun s hs0 hs1 => ?_⟩
    exact ⟨by simpa using hwy, by linarith, by linarith⟩

/-- **At most one chord inside a walk edge.** -/
theorem unique_at_edge (C : Chain) (hP : C.P.Simple) {e e' : Set Point}
    (he : e ∈ Merge.augChords C) (he' : e' ∈ Merge.augChords C) {p : ℕ} {t : ℝ} (ht0 : 0 < t)
    (hA : SideAttach (chainModel C).W e p t) (hA' : SideAttach (chainModel C).W e' p t) :
    e' = e := by
  obtain ⟨dir, hdir, hpos, δ, hδ, hmem⟩ := attach_edge_dir C hP he ht0 hA
  obtain ⟨dir', hdir', hpos', δ', hδ', hmem'⟩ := attach_edge_dir C hP he' ht0 hA'
  have hdd : dir = dir' := by
    rcases hdir with rfl | rfl <;> rcases hdir' with rfl | rfl <;> first | rfl | nlinarith
  subst hdd
  set w := sidePt (chainModel C).W p t
  obtain ⟨y, l, r, hH, -, heq, -, -⟩ := Merge.augChords_spec he
  obtain ⟨y', l', r', hH', -, heq', -, -⟩ := Merge.augChords_spec he'
  set s := min δ δ' / 2 with hs
  have hs0 : 0 < s := by have := lt_min hδ hδ'; linarith
  have hsδ : s < δ := by have := min_le_left δ δ'; linarith
  have hsδ' : s < δ' := by have := min_le_right δ δ'; linarith
  have h1 := hmem s hs0.le hsδ
  have h2 := hmem' s hs0.le hsδ'
  rw [heq] at h1
  rw [heq'] at h2
  have h5 := hmem (s / 2) (by linarith) (by linarith)
  have h6 := hmem' (s / 2) (by linarith) (by linarith)
  rw [heq] at h5
  rw [heq'] at h6
  rcases Chazelle.Chain.hchordIn_inter hH hH' h1 h2 with ⟨rfl, rfl, rfl⟩ | ⟨h3, -⟩
  · rw [heq, heq']
  rcases Chazelle.Chain.hchordIn_inter hH hH' h5 h6 with ⟨rfl, rfl, rfl⟩ | ⟨h7, -⟩
  · rw [heq, heq']
  exfalso
  have hM : WalkAx (chainModel C) := FactsChain.walkAx C hP
  have hwD : w ∉ C.dom := hM.trace p hA.1 t hA.2.1 hA.2.2.1.le
  have h0 := hmem 0 le_rfl hδ
  rw [heq] at h0
  obtain ⟨h0y, h0l, h0r⟩ := h0
  simp only [mul_zero, add_zero] at h0l h0r
  have hw : w.1 = l ∨ w.1 = r := by
    rcases h0l.lt_or_eq with hl | hl
    · rcases h0r.lt_or_eq with hr | hr
      · exfalso
        apply hwD
        rw [show w = ((w.1, y) : Point) from Prod.ext rfl (by simpa using h0y)]
        exact hH.open_mem _ hl hr
      · exact Or.inr hr
    · exact Or.inl hl.symm
  have e3 : w.1 + dir * s = l ∨ w.1 + dir * s = r := by
    rcases h3 with h3 | h3 <;> have := congrArg Prod.fst h3 <;> simp only at this
    · exact Or.inl this
    · exact Or.inr this
  have e7 : w.1 + dir * (s / 2) = l ∨ w.1 + dir * (s / 2) = r := by
    rcases h7 with h7 | h7 <;> have := congrArg Prod.fst h7 <;> simp only at this
    · exact Or.inl this
    · exact Or.inr this
  rcases hdir with rfl | rfl <;> rcases hw with hw | hw <;> rcases e3 with e3 | e3 <;>
    rcases e7 with e7 | e7 <;> linarith

end Sweep

end

end Chazelle.Core
