module

public import Chazelle.Core.SweepMachine8

/-!
# The sweep (WP-D), part 25: the abstract machine, the rule for a fused chord

* `endpoint_attach`: an admissible chord of `C` is attached at a position of each of its ends.
* `stretch_decomp`: a position of the open right stretch is `(g + d, t)` with `d < L` and
  `(t = 0 → d ≠ 0)`.
* `sideLabel_piece` (**the rule for a fused chord**, design §9.4): the chord seen from an endpoint
  `a` of a chord `c ∈ S₂` (on `C₂`, neither the shared vertex nor the top of `C₂`) has, on each side
  `ρ`, the side label of the region of `S₂` on the side `ρ` of `c` (read from the `up`/`dn` field of
  the record of `c`).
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

/-- **An admissible chord is attached at a position of each of its ends.** -/
theorem endpoint_attach {M : Model} (hM : WalkAx M) {e : Set Point} (he : e ∈ M.Adm) {x : Point}
    (hx : x ∈ e) (hxD : x ∉ M.D) :
    ∃ (p : ℕ) (t : ℝ), SideAttach M.W e p t ∧ sidePt M.W p t = x := by
  obtain ⟨a, b, -, hcab, -, hopen, ⟨⟨pa, ta, hAa, hAa'⟩, -⟩, ⟨⟨pb, tb, hBb, hBb'⟩, -⟩⟩ := hM.ends e he
  by_cases hxa : x = a
  · exact ⟨pa, ta, hAa, by rw [hAa', hxa]⟩
  · rw [hcab] at hx
    have := seg_end hx hxD hopen hxa
    exact ⟨pb, tb, hBb, by rw [hBb', this]⟩

section Machine

variable (J : Merge.Junction)

/-- **A position of the open right stretch** is `(g + d, t)` with `d < L`, and `d ≠ 0` at a vertex. -/
theorem stretch_decomp (hP : J.P.Simple) {S₂ : Set (Set Point)}
    (hS₂ : S₂ ⊆ Merge.augChords J.right) (hS₂f : S₂.Finite) {p : ℕ}
    (hp : p < (chainModel J.whole).W.n) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1)
    (h0 : 0 < off (chainModel J.whole).W.n ((6 + tpos J.whole J.m₁ : ℕ) : ℝ) (p + t))
    (hL : off (chainModel J.whole).W.n ((6 + tpos J.whole J.m₁ : ℕ) : ℝ) (p + t) <
      ((rL1 J + rL2 J : ℕ) : ℝ)) :
    ∃ d, d < rL1 J + rL2 J ∧ (t = 0 → d ≠ 0) ∧
      p = (6 + tpos J.whole J.m₁ + d) % (chainModel J.whole).W.n := by
  have hC := corr_right0 J hP hS₂ hS₂f
  obtain ⟨hpd, hoff⟩ := hC.decomp hp ht0 ht1
  set d := dOf (chainModel J.whole).W.n (6 + tpos J.whole J.m₁) p
  rw [hoff] at h0 hL
  refine ⟨d, ?_, fun ht => ?_, hpd.symm⟩
  · have : (d : ℝ) < ((rL1 J + rL2 J : ℕ) : ℝ) := by linarith
    exact_mod_cast this
  · rw [ht, add_zero] at h0
    intro hd; rw [hd] at h0; simp at h0

/-- **The rule for a fused chord**: the chord seen from an endpoint `a` of `c ∈ S₂` (on `C₂`, not
the shared vertex, not the top of `C₂`) has on the side `ρ` the side label of the region of `S₂` on
the side `ρ` of `c`. -/
theorem sideLabel_piece (hP : J.P.Simple)
    {Q : Polygon} {S₂ : Set (Set Point)}
    (hS₂ : (chainModel J.right).ChordFamily Q S₂)
    (hF : (chainModel J.whole).ChordFamily Q (F₂plus J S₂)) {c : Set Point} (hc : c ∈ S₂)
    {a : Point} {σ : ℝ} (ha : (σ = 1 ∧ a = Merge.lend c) ∨ (σ = -1 ∧ a = Merge.rend c))
    (har : a ∈ J.right.set) (hav : a ≠ J.shared) (hat : a ≠ J.right.top)
    (hfree : FreeAt J.whole a σ) {ρ : ℝ} (hρ : ρ = 1 ∨ ρ = -1) {V : Set Point}
    (hV : V ∈ (chainModel J.right).regions S₂) (hVs : SideOf (chainModel J.right) ρ c V) :
    SideLabel J S₂ (Merge.shoot J.whole a σ) ρ V := by
  have hM : WalkAx (chainModel J.whole) := FactsChain.walkAx J.whole hP
  have hS₂a : S₂ ⊆ Merge.augChords J.right := hS₂.2.1
  -- the chord is in `F₂⁺` and inside `c`
  have hhF : Merge.shoot J.whole a σ ∈ F₂plus J S₂ := by
    left; left
    rcases ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · left; exact ⟨c, Or.inr hc, hfree, rfl⟩
    · right; exact ⟨c, Or.inr hc, hfree, rfl⟩
  have hsub : Merge.shoot J.whole a σ ⊆ c := by
    obtain ⟨y, l, r, hH, hy, hceq, hl, hr⟩ := Merge.augChords_spec (hS₂a hc)
    rcases ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [hl, hceq]
      exact Merge.shoot_subset_pos J.whole hH.lt (fun hd => hH.right_not (dom_right J hd hy))
    · rw [hr, hceq]
      exact Merge.shoot_subset_neg J.whole hH.lt (fun hd => hH.left_not (dom_right J hd hy))
  -- its attachment at `a`, on the open right stretch
  have haD : a ∉ J.whole.dom := fun hd =>
    J.whole.not_mem_set_of_mem_dom hd (J.right_set_subset har)
  obtain ⟨pB, tB, hB, hBa⟩ := endpoint_attach hM (F₂plus_subset J hS₂a hhF) (origin_mem J) haD
  obtain ⟨h0, hL⟩ := off_right_pt J hP hS₂a hS₂.1 hB.1 hB.2.1 hB.2.2.1
    (by rw [hBa]; exact har) (by rw [hBa]; exact hav)
  obtain ⟨d, hd, hd0, hpd⟩ := stretch_decomp J hP hS₂a hS₂.1 hB.1 hB.2.1 hB.2.2.1 h0 hL
  rw [hpd] at hB hBa
  have hsec : tB = 0 → d ≠ 0 ∧ d ≠ rL1 J := by
    intro ht
    refine ⟨hd0 ht, fun hdr => ?_⟩
    have hlt : rL1 J < rL1 J + rL2 J := by omega
    apply hat
    rw [← hBa, ht, hdr]
    exact sidePt_split J hP hS₂a hS₂.1 hlt
  exact sideLabel_fused J hP hS₂ hF hhF hc hsub hd hB.2.1 hB.2.2.1 hsec hB hρ hV hVs

end Machine

end Sweep

end

end Chazelle.Core
