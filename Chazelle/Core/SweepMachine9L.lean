module

public import Chazelle.Core.SweepMachine8L

/-!
# The sweep (WP-D), mirror of `SweepMachine9`

Mirror (sweep with `i = 1`, generated from `SweepMachine9.lean` by exchanging the roles of `C₁` and
`C₂`).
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

section Machine

variable (J : Merge.Junction)

/-- **A position of the open right stretch** is `(g + d, t)` with `d < L`, and `d ≠ 0` at a vertex. -/
theorem stretch_decompL (hP : J.P.Simple) (hT1 : TopStrict J.left) {S₁ : Set (Set Point)}
    (hS₁ : S₁ ⊆ Merge.augChords J.left) (hS₁f : S₁.Finite) {p : ℕ}
    (hp : p < (chainModel J.whole).W.n) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1)
    (h0 : 0 < off (chainModel J.whole).W.n ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) : ℕ) : ℝ) (p + t))
    (hL : off (chainModel J.whole).W.n ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) : ℕ) : ℝ) (p + t) <
      ((lL1 J + lL2 J : ℕ) : ℝ)) :
    ∃ d, d < lL1 J + lL2 J ∧ (t = 0 → d ≠ 0) ∧
      p = (6 + tpos J.whole (J.m₁ + 2 * J.m₂) + d) % (chainModel J.whole).W.n := by
  have hC := corr_left J hP hT1 hS₁ hS₁f
  obtain ⟨hpd, hoff⟩ := hC.decomp hp ht0 ht1
  set d := dOf (chainModel J.whole).W.n (6 + tpos J.whole (J.m₁ + 2 * J.m₂)) p
  rw [hoff] at h0 hL
  refine ⟨d, ?_, fun ht => ?_, hpd.symm⟩
  · have : (d : ℝ) < ((lL1 J + lL2 J : ℕ) : ℝ) := by linarith
    exact_mod_cast this
  · rw [ht, add_zero] at h0
    intro hd; rw [hd] at h0; simp at h0

/-- **The rule for a fused chord**: the chord seen from an endpoint `a` of `c ∈ S₁` (on `C₁`, not
the shared vertex, not the top of `C₁`) has on the side `ρ` the side label of the region of `S₁` on
the side `ρ` of `c`. -/
theorem sideLabel_pieceL (hP : J.P.Simple) (_hT2 : TopStrict J.right) (hT1 : TopStrict J.left)
    {Q : Polygon} {S₁ : Set (Set Point)}
    (hS₁ : (chainModel J.left).ChordFamily Q S₁)
    (hF : (chainModel J.whole).ChordFamily Q (F₁plus J S₁)) {c : Set Point} (hc : c ∈ S₁)
    {a : Point} {σ : ℝ} (ha : (σ = 1 ∧ a = Merge.lend c) ∨ (σ = -1 ∧ a = Merge.rend c))
    (har : a ∈ J.left.set) (hav : a ≠ J.shared) (hat : a ≠ J.left.top)
    (hfree : FreeAt J.whole a σ) {ρ : ℝ} (hρ : ρ = 1 ∨ ρ = -1) {V : Set Point}
    (hV : V ∈ (chainModel J.left).regions S₁) (hVs : SideOf (chainModel J.left) ρ c V) :
    SideLabelL J S₁ (Merge.shoot J.whole a σ) ρ V := by
  have hM : WalkAx (chainModel J.whole) := FactsChain.walkAx J.whole hP
  have hS₁a : S₁ ⊆ Merge.augChords J.left := hS₁.2.1
  -- the chord is in `F₂⁺` and inside `c`
  have hhF : Merge.shoot J.whole a σ ∈ F₁plus J S₁ := by
    left; left
    rcases ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · left; exact ⟨c, Or.inl hc, hfree, rfl⟩
    · right; exact ⟨c, Or.inl hc, hfree, rfl⟩
  have hsub : Merge.shoot J.whole a σ ⊆ c := by
    obtain ⟨y, l, r, hH, hy, hceq, hl, hr⟩ := Merge.augChords_spec (hS₁a hc)
    rcases ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [hl, hceq]
      exact Merge.shoot_subset_pos J.whole hH.lt (fun hd => hH.right_not (dom_left J hd hy))
    · rw [hr, hceq]
      exact Merge.shoot_subset_neg J.whole hH.lt (fun hd => hH.left_not (dom_left J hd hy))
  -- its attachment at `a`, on the open right stretch
  have haD : a ∉ J.whole.dom := fun hd =>
    J.whole.not_mem_set_of_mem_dom hd (J.left_set_subset har)
  obtain ⟨pB, tB, hB, hBa⟩ := endpoint_attach hM (F₁plus_subset J hS₁a hhF) (origin_memL J) haD
  obtain ⟨h0, hL⟩ := off_right_ptL J hP hT1 hS₁a hS₁.1 hB.1 hB.2.1 hB.2.2.1
    (by rw [hBa]; exact har) (by rw [hBa]; exact hav)
  obtain ⟨d, hd, hd0, hpd⟩ := stretch_decompL J hP hT1 hS₁a hS₁.1 hB.1 hB.2.1 hB.2.2.1 h0 hL
  rw [hpd] at hB hBa
  have hsec : tB = 0 → d ≠ 0 ∧ d ≠ lL1 J := by
    intro ht
    refine ⟨hd0 ht, fun hdr => ?_⟩
    have hlt : lL1 J < lL1 J + lL2 J := by omega
    apply hat
    rw [← hBa, ht, hdr]
    exact sidePt_splitL J hP hT1 hS₁a hS₁.1 hlt
  exact sideLabel_fusedL J hP hT1 hS₁ hF hhF hc hsub hd hB.2.1 hB.2.2.1 hsec hB hρ hV hVs

end Machine

end Sweep

end

end Chazelle.Core
