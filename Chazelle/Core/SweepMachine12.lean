module

public import Chazelle.Core.SweepMachine11

/-!
# The sweep (WP-D), part 28: the abstract machine, the label of a query region

From the state of the machine at an event key `K` (`AfterOK`: the label is valid for the region
faced just after `K`):

* `valid_after_pos`: the label is valid for the region faced just after any later position `z`
  up to the next cut (queries between two events, at walk vertices included);
* `valid_before_key`: the label is valid for the region faced just before the next cut key (a
  query sitting on an event key and leaving on the side of the previous walk edge).
-/

namespace Chazelle.Core

@[expose] public section

open Set Filter Topology Metric
open Chazelle.Chain (SideAttach sideInArc sidePt sideLeft sideCross freeIn regionsIn)
open WalkEmbed

namespace Sweep

section Machine

variable (J : Merge.Junction)

/-- **The label is valid just after every later position up to the next cut.** -/
theorem valid_after_pos (hP : J.P.Simple) {S₂ : Set (Set Point)}
    (hS₂ : S₂ ⊆ Merge.augChords J.right) (hS₂f : S₂.Finite) {pK : ℕ} {tK : ℝ}
    (hpK : pK < (chainModel J.whole).W.n) (htK0 : 0 ≤ tK) (htK1 : tK < 1) {L : Set Point}
    (hOK : AfterOK J S₂ pK tK L) {p : ℕ} {t : ℝ} (hp : p < (chainModel J.whole).W.n)
    (ht0 : 0 ≤ t) (ht1 : t < 1)
    (hnc : ¬ (chainModel J.whole).IsCut (F₂plus J S₂) ((p : ℝ) + t))
    (hlt : off (chainModel J.whole).W.n ((6 + tpos J.whole J.m₁ : ℕ) : ℝ) ((pK : ℝ) + tK) <
      off (chainModel J.whole).W.n ((6 + tpos J.whole J.m₁ : ℕ) : ℝ) ((p : ℝ) + t))
    (hgap : ∀ x, (chainModel J.whole).IsCut (F₂plus J S₂) x → 0 ≤ x →
      x < (chainModel J.whole).W.n →
      ¬ (off (chainModel J.whole).W.n ((6 + tpos J.whole J.m₁ : ℕ) : ℝ) ((pK : ℝ) + tK) <
          off (chainModel J.whole).W.n ((6 + tpos J.whole J.m₁ : ℕ) : ℝ) x ∧
        off (chainModel J.whole).W.n ((6 + tpos J.whole J.m₁ : ℕ) : ℝ) x <
          off (chainModel J.whole).W.n ((6 + tpos J.whole J.m₁ : ℕ) : ℝ) ((p : ℝ) + t)))
    {U : Set Point} (hU : U ∈ (chainModel J.whole).regions (F₂plus J S₂))
    (hW : AfterFaces (chainModel J.whole) p t U) : Valid J S₂ U L := by
  have hC := corr_right0 J hP hS₂ hS₂f
  have hM := hC.hM
  set n := (chainModel J.whole).W.n with hndef
  set g := 6 + tpos J.whole J.m₁ with hgdef
  obtain ⟨δ, hδ, hδ1, hncs, -⟩ := after_region_exists hM hC.hF hC.hfin hC.hg hp ht0 ht1
  obtain ⟨δ', hδ', hW'⟩ := hW
  set s := min δ δ' / 2 with hs
  have hs0 : 0 < s := by have := lt_min hδ hδ'; linarith
  have hsδ : s < δ := by have := min_le_left δ δ'; linarith
  have hsδ' : s < δ' := by have := min_le_right δ δ'; linarith
  have hts : t + s < 1 := by linarith
  have hfs := hW' s hs0 hsδ' hts
  have hncs' : ¬ (chainModel J.whole).IsCut (F₂plus J S₂) ((p : ℝ) + (t + s)) := hncs s ⟨hs0, hsδ⟩
  have hoff := off_add_small hC.hg hp ht0 hs0.le hts
  refine valid_of_afterOK J hP hS₂ hS₂f hpK htK0 htK1 hOK hp ⟨by linarith, hts⟩ hncs' hU hfs
    (by rw [hoff]; linarith) ?_
  intro x hx hx0 hxn ⟨h1, h2⟩
  rw [hoff] at h2
  rcases lt_trichotomy (off (n : ℝ) (g : ℝ) x) (off (n : ℝ) (g : ℝ) ((p : ℝ) + t)) with h3 | h3 | h3
  · exact hgap x hx hx0 hxn ⟨h1, h3⟩
  · have hk0 : (0 : ℝ) ≤ (p : ℝ) + t := by positivity
    have hkn : (p : ℝ) + t < n := by
      have : (p : ℝ) + 1 ≤ n := by exact_mod_cast hp
      linarith
    have := off_inj (Nat.cast_nonneg _) (by exact_mod_cast hC.hg) hx0 hxn hk0 hkn h3
    exact hnc (this ▸ hx)
  · set u := off (n : ℝ) (g : ℝ) x - off (n : ℝ) (g : ℝ) ((p : ℝ) + t) with hu
    have hxe := eq_of_off_small hC.hg hp ht0 (u := u) (by linarith) (by linarith) hx0 hxn
      (by rw [hu]; ring)
    exact hncs u ⟨by linarith, by linarith⟩ (by rw [← add_assoc, ← hxe]; exact hx)

/-- **The label is valid just before the next cut key.** -/
theorem valid_before_key (hP : J.P.Simple) {S₂ : Set (Set Point)}
    (hS₂ : S₂ ⊆ Merge.augChords J.right) (hS₂f : S₂.Finite) {pK : ℕ} {tK : ℝ}
    (hpK : pK < (chainModel J.whole).W.n) (htK0 : 0 ≤ tK) (htK1 : tK < 1) {L : Set Point}
    (hOK : AfterOK J S₂ pK tK L) {p : ℕ} {t : ℝ} (hp : p < (chainModel J.whole).W.n)
    (ht0 : 0 ≤ t) (ht1 : t < 1)
    (hlt : off (chainModel J.whole).W.n ((6 + tpos J.whole J.m₁ : ℕ) : ℝ) ((pK : ℝ) + tK) <
      off (chainModel J.whole).W.n ((6 + tpos J.whole J.m₁ : ℕ) : ℝ) ((p : ℝ) + t))
    (hgap : ∀ x, (chainModel J.whole).IsCut (F₂plus J S₂) x → 0 ≤ x →
      x < (chainModel J.whole).W.n →
      ¬ (off (chainModel J.whole).W.n ((6 + tpos J.whole J.m₁ : ℕ) : ℝ) ((pK : ℝ) + tK) <
          off (chainModel J.whole).W.n ((6 + tpos J.whole J.m₁ : ℕ) : ℝ) x ∧
        off (chainModel J.whole).W.n ((6 + tpos J.whole J.m₁ : ℕ) : ℝ) x <
          off (chainModel J.whole).W.n ((6 + tpos J.whole J.m₁ : ℕ) : ℝ) ((p : ℝ) + t)))
    {U : Set Point} (hU : U ∈ (chainModel J.whole).regions (F₂plus J S₂))
    (hW : BeforeFaces (chainModel J.whole) p t U) : Valid J S₂ U L := by
  have hC := corr_right0 J hP hS₂ hS₂f
  have hM := hC.hM
  set n := (chainModel J.whole).W.n with hndef
  set g := 6 + tpos J.whole J.m₁ with hgdef
  -- a non-cut position just after `K` faces the region faced just after `K`
  obtain ⟨δ, hδ, hδ1, hncs, G₀, hG₀, hW₀⟩ :=
    after_region_exists hM hC.hF hC.hfin hC.hg hpK htK0 htK1
  have hV₀ := hOK G₀ hG₀ hW₀
  obtain ⟨δ₀, hδ₀, hW₀'⟩ := hW₀
  set s := min (min δ δ₀) (off (n : ℝ) (g : ℝ) ((p : ℝ) + t) -
    off (n : ℝ) (g : ℝ) ((pK : ℝ) + tK)) / 2 with hs
  have hm : 0 < min (min δ δ₀) (off (n : ℝ) (g : ℝ) ((p : ℝ) + t) -
      off (n : ℝ) (g : ℝ) ((pK : ℝ) + tK)) := lt_min (lt_min hδ hδ₀) (by linarith)
  have hs0 : 0 < s := by linarith
  have hsδ : s < δ := by
    have := min_le_left (min δ δ₀) (off (n : ℝ) (g : ℝ) ((p : ℝ) + t) -
      off (n : ℝ) (g : ℝ) ((pK : ℝ) + tK)); have := min_le_left δ δ₀; linarith
  have hsδ₀ : s < δ₀ := by
    have := min_le_left (min δ δ₀) (off (n : ℝ) (g : ℝ) ((p : ℝ) + t) -
      off (n : ℝ) (g : ℝ) ((pK : ℝ) + tK)); have := min_le_right δ δ₀; linarith
  have hsg : s < off (n : ℝ) (g : ℝ) ((p : ℝ) + t) - off (n : ℝ) (g : ℝ) ((pK : ℝ) + tK) := by
    have := min_le_right (min δ δ₀) (off (n : ℝ) (g : ℝ) ((p : ℝ) + t) -
      off (n : ℝ) (g : ℝ) ((pK : ℝ) + tK)); linarith
  have hts : tK + s < 1 := by linarith
  have hfs := hW₀' s hs0 hsδ₀ hts
  have hncs' : ¬ (chainModel J.whole).IsCut (F₂plus J S₂) ((pK : ℝ) + (tK + s)) :=
    hncs s ⟨hs0, hsδ⟩
  have hoff := off_add_small hC.hg hpK htK0 hs0.le hts
  -- the region before the next key is the region of that position
  have hB := before_faces_of_gap hM hC.hF hC.hfin (Nat.cast_nonneg _) (by exact_mod_cast hC.hg)
    hG₀ hpK ⟨by linarith, hts⟩ hncs' hfs hp ht0 ht1 (by rw [hoff]; linarith) (by
      intro x hx hx0 hxn ⟨h1, h2⟩
      rw [hoff] at h1
      exact hgap x hx hx0 hxn ⟨by linarith, h2⟩)
  rw [before_unique ht0 hU hG₀ hW hB]
  exact hV₀

end Machine

end Sweep

end

end Chazelle.Core
