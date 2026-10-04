module

public import Chazelle.Core.SweepChainL
public import Chazelle.Core.SweepBracket

/-!
# The sweep (WP-D), mirror part 9: chain brackets (left side)

Mirror (sweep with `i = 1`, generated from `SweepBracket.lean` by exchanging the roles of `C₁` and `C₂`).
-/

namespace Chazelle.Core

@[expose] public section

open Set Filter Topology Metric
open Chazelle.Chain (SideAttach sideInArc sidePt sideLeft sideKey_inj)
open Chazelle.Jordan (offset)
open Chazelle.Geometry (lerp)
open WalkEmbed

namespace Sweep

/-! ## Walking along a chain with an invariant -/

section ChainWalk

variable (J : Merge.Junction)

/-- **An invariant propagated across ties** of the right stretch: if `Φ` holds for a chord `f`
at its near attachment, and `f'` is the other chord of the tie at the far attachment of `f`
(both in the right stretch), then `Φ` holds for `f'` at that attachment. -/
def PropagL (S₁ : Set (Set Point)) (Φ : Set Point → ℝ → Prop) : Prop :=
  ∀ (f f' : Set Point) (pn : ℕ) (tn : ℝ) (pf pb : ℕ) (tb : ℝ), f ∈ F₁plus J S₁ →
    f' ∈ F₁plus J S₁ → f' ≠ f → SideAttach (chainModel J.whole).W f pn tn →
    SideAttach (chainModel J.whole).W f pf 0 →
    sidePt (chainModel J.whole).W pn tn ≠ sidePt (chainModel J.whole).W pf 0 →
    SideAttach (chainModel J.whole).W f' pf 0 → SideAttach (chainModel J.whole).W f' pb tb →
    sidePt (chainModel J.whole).W pb tb ≠ sidePt (chainModel J.whole).W pf 0 →
    0 < off (chainModel J.whole).W.n ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) : ℕ) : ℝ) (pn + tn) →
    off (chainModel J.whole).W.n ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) : ℕ) : ℝ) (pn + tn) <
      ((lL1 J + lL2 J : ℕ) : ℝ) →
    0 < off (chainModel J.whole).W.n ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) : ℕ) : ℝ) (pf + 0) →
    off (chainModel J.whole).W.n ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) : ℕ) : ℝ) (pf + 0) <
      ((lL1 J + lL2 J : ℕ) : ℝ) →
    Φ f (off (chainModel J.whole).W.n ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) : ℕ) : ℝ) (pn + tn)) →
    Φ f' (off (chainModel J.whole).W.n ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) : ℕ) : ℝ) (pf + 0))

/-- **The end of a chain**: a chord `h` of `F₂⁺` with `G` on its side `ρ`, with near attachment
in the right stretch and far attachment outside it, oriented by `θ`, contained in a chord of
`S₁` with `V` on its side `ρ` (or ending at the shared vertex), satisfying the invariant `Φ` at
its near attachment. -/
def ChainEndL (S₁ : Set (Set Point)) (ρ θ : ℝ) (G V : Set Point)
    (Φ : Set Point → ℝ → Prop) : Prop :=
  ∃ h ∈ F₁plus J S₁, ∃ (ph : ℕ) (th : ℝ) (pz : ℕ) (tz : ℝ),
    SideAttach (chainModel J.whole).W h ph th ∧ SideAttach (chainModel J.whole).W h pz tz ∧
    sidePt (chainModel J.whole).W ph th ≠ sidePt (chainModel J.whole).W pz tz ∧
    SideOf (chainModel J.whole) ρ h G ∧
    0 < θ * ρ * ((sidePt (chainModel J.whole).W ph th).1 -
      (sidePt (chainModel J.whole).W pz tz).1) ∧
    ((∃ c ∈ S₁, h ⊆ c ∧ SideOf (chainModel J.left) ρ c V) ∨
      sidePt (chainModel J.whole).W pz tz = J.shared) ∧
    0 < off (chainModel J.whole).W.n ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) : ℕ) : ℝ) (ph + th) ∧
    off (chainModel J.whole).W.n ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) : ℕ) : ℝ) (ph + th) <
      ((lL1 J + lL2 J : ℕ) : ℝ) ∧
    ¬ (0 < off (chainModel J.whole).W.n ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) : ℕ) : ℝ) (pz + tz) ∧
      off (chainModel J.whole).W.n ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) : ℕ) : ℝ) (pz + tz) <
        ((lL1 J + lL2 J : ℕ) : ℝ)) ∧
    Φ h (off (chainModel J.whole).W.n ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) : ℕ) : ℝ) (ph + th))

/-- **Walking along a chain of an unlabelled region.**  Starting from a chord `f` of `F₂⁺` with
near attachment in the right stretch, `G` (without a label) on its side `ρ`, contained in a
chord of `S₁` with `V` on its side `ρ`, the chain of ties reaches a chord leaving the right
stretch (`ChainEndL`), and an invariant propagated across ties holds there. -/
theorem chain_genL (hP : J.P.Simple) (hT1 : TopStrict J.left) {Q : Polygon}
    {S₁ : Set (Set Point)} (hS₁ : (chainModel J.left).ChordFamily Q S₁)
    (hF : (chainModel J.whole).ChordFamily Q (F₁plus J S₁)) {ρ θ : ℝ} (hρ : ρ = 1 ∨ ρ = -1)
    (hθ : θ = 1 ∨ θ = -1) {G V : Set Point}
    (hG : G ∈ (chainModel J.whole).regions (F₁plus J S₁))
    (hV : V ∈ (chainModel J.left).regions S₁) (hU : ∀ V', ¬ LLabel J S₁ G V')
    (Φ : Set Point → ℝ → Prop) (hΦ : PropagL J S₁ Φ) :
    ∀ (N : ℕ) (f : Set Point) (pn : ℕ) (tn : ℝ) (pf : ℕ) (tf : ℝ),
      (beyond (F₁plus J S₁) (θ * ρ) (sidePt (chainModel J.whole).W pf tf)).ncard ≤ N →
      f ∈ F₁plus J S₁ → SideAttach (chainModel J.whole).W f pn tn →
      SideAttach (chainModel J.whole).W f pf tf →
      sidePt (chainModel J.whole).W pn tn ≠ sidePt (chainModel J.whole).W pf tf →
      SideOf (chainModel J.whole) ρ f G →
      0 < θ * ρ * ((sidePt (chainModel J.whole).W pn tn).1 -
        (sidePt (chainModel J.whole).W pf tf).1) →
      ((∃ c ∈ S₁, f ⊆ c ∧ SideOf (chainModel J.left) ρ c V) ∨
        sidePt (chainModel J.whole).W pf tf = J.shared) →
      0 < off (chainModel J.whole).W.n ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) : ℕ) : ℝ) (pn + tn) →
      off (chainModel J.whole).W.n ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) : ℕ) : ℝ) (pn + tn) <
        ((lL1 J + lL2 J : ℕ) : ℝ) →
      (tf = 0 → dOf (chainModel J.whole).W.n (6 + tpos J.whole (J.m₁ + 2 * J.m₂)) pf < lL1 J + lL2 J →
        dOf (chainModel J.whole).W.n (6 + tpos J.whole (J.m₁ + 2 * J.m₂)) pf ≠ lL1 J) →
      Φ f (off (chainModel J.whole).W.n ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) : ℕ) : ℝ) (pn + tn)) →
      ChainEndL J S₁ ρ θ G V Φ := by
  have hC := corr_left J hP hT1 hS₁.2.1 hS₁.1
  have hM := hC.hM
  have hFs : F₁plus J S₁ ⊆ (chainModel J.whole).Adm := hC.hF
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro f pn tn pf tf hN hf hfA hfF hNF hS hori htrack hn0 hnL hsplit hΦf
  set W := (chainModel J.whole).W with hWdef
  set g := 6 + tpos J.whole (J.m₁ + 2 * J.m₂) with hgdef
  set L := lL1 J + lL2 J with hLdef
  by_cases hin : 0 < off W.n (g : ℝ) (pf + tf) ∧ off W.n (g : ℝ) (pf + tf) < ((L : ℕ) : ℝ)
  swap
  · exact ⟨f, hf, pn, tn, pf, tf, hfA, hfF, hNF, hS, hori, htrack, hn0, hnL, hin, hΦf⟩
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
    refine ⟨fun h => ?_, hsplit htf hd'⟩
    subst htf
    rw [h] at hin1
    simp at hin1
  obtain ⟨c, hc, hfc, hVs⟩ := htrack.resolve_right fun hsh =>
    off_shared_outL J hP hT1 hS₁.2.1 hS₁.1 hfF.1 hfF.2.1 hfF.2.2.1 hsh hin
  rcases local_stepL J hP hT1 hS₁ hF hd' hfF.2.1 hfF.2.2.1 hsec' hf hc hfc hfF hρ hG hV hS hVs
    with hRL | ⟨htf0, f', hf', hne, hA', hS', hpart⟩
  · exact absurd hRL (hU V)
  subst htf0
  obtain ⟨pb, tb, hB, hBne⟩ := hM.other_attach (hFs hf') hA'
  set Pf := sidePt W ((g + d') % W.n) 0 with hPfdef
  set Pn := sidePt W pn tn with hPndef
  set Bp := sidePt W pb tb with hBpdef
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
  have hΦ' := hΦ f f' pn tn ((g + d') % W.n) pb tb hf hf' hne hfA hfF hNF hA' hB hBne hn0 hnL
    hin.1 hin.2 hΦf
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
    have hsplit' : tb = 0 → dOf W.n g pb < L → dOf W.n g pb ≠ lL1 J := by
      intro htb hlt'
      subst htb
      obtain ⟨hpb, -⟩ := hC.decomp hB.1 hB.2.1 hB.2.2.1
      have hB2 := hB
      rw [← hpb] at hB2
      have hne2 : sidePt W ((g + d') % W.n) 0 ≠ sidePt W ((g + dOf W.n g pb) % W.n) 0 := by
        rw [hpb]; exact Ne.symm hBne
      exact far_ne_splitL J hP hT1 hS₁.2.1 hS₁.1 hd' hlt' le_rfl zero_lt_one hf' hA' hB2 hne2
    exact ih _ (lt_of_lt_of_le hlt hN) f' ((g + d') % W.n) 0 pb tb le_rfl hf' hA' hB
      (Ne.symm hBne) hS' hori' (Or.inl ⟨c', hc', hfc', hVs'⟩) hin.1 hin.2 hsplit' hΦ'
  · -- the partner ends at the shared vertex
    have hBout := off_shared_outL J hP hT1 hS₁.2.1 hS₁.1 hB.1 hB.2.1 hB.2.2.1
      (hsh pb tb hB hBne)
    exact ⟨f', hf', (g + d') % W.n, 0, pb, tb, hA', hB, Ne.symm hBne, hS', hori',
      Or.inr (hsh pb tb hB hBne), hin.1, hin.2, hBout, hΦ'⟩

/-! ## The two invariants -/

/-- **The forward invariant**: chords of `F₂⁺` (other than `f`) with an attachment beyond `lo`
and one inside the right stretch have the latter before `o`. -/
def PhiIL (S₁ : Set (Set Point)) (lo : ℝ) (f : Set Point) (o : ℝ) : Prop :=
  ∀ e ∈ F₁plus J S₁, e ≠ f → ∀ (pw : ℕ) (tw : ℝ) (pb : ℕ) (tb : ℝ),
    SideAttach (chainModel J.whole).W e pw tw → SideAttach (chainModel J.whole).W e pb tb →
    sidePt (chainModel J.whole).W pw tw ≠ sidePt (chainModel J.whole).W pb tb →
    lo < off (chainModel J.whole).W.n ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) : ℕ) : ℝ) (pw + tw) →
    off (chainModel J.whole).W.n ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) : ℕ) : ℝ) (pb + tb) <
      ((lL1 J + lL2 J : ℕ) : ℝ) →
    off (chainModel J.whole).W.n ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) : ℕ) : ℝ) (pb + tb) < o

/-- **The backward invariant**: chords of `F₂⁺` (other than `f`) with an attachment in the `C₂`
part and one inside the right stretch before `o` have the latter before `oA` (weakly). -/
def PhiKL (S₁ : Set (Set Point)) (oA : ℝ) (f : Set Point) (o : ℝ) : Prop :=
  ∀ e ∈ F₁plus J S₁, e ≠ f → ∀ (pw : ℕ) (tw : ℝ) (pb : ℕ) (tb : ℝ),
    SideAttach (chainModel J.whole).W e pw tw → SideAttach (chainModel J.whole).W e pb tb →
    sidePt (chainModel J.whole).W pw tw ≠ sidePt (chainModel J.whole).W pb tb →
    ((lL1 J + lL2 J : ℕ) : ℝ) <
      off (chainModel J.whole).W.n ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) : ℕ) : ℝ) (pw + tw) →
    off (chainModel J.whole).W.n ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) : ℕ) : ℝ) (pb + tb) <
      ((lL1 J + lL2 J : ℕ) : ℝ) →
    off (chainModel J.whole).W.n ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) : ℕ) : ℝ) (pb + tb) ≤ o →
    off (chainModel J.whole).W.n ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) : ℕ) : ℝ) (pb + tb) ≤ oA

/-- The facts at a tie step: a chord with an attachment in the `C₂` part is not the chord `f`
arriving at the tie, is not attached at the tie unless it is `f'`, and the two attachments of
`f` have distinct offsets. -/
theorem tie_step_factsL (hP : J.P.Simple) (hT1 : TopStrict J.left) {Q : Polygon}
    {S₁ : Set (Set Point)} (hS₁ : (chainModel J.left).ChordFamily Q S₁)
    {f f' : Set Point} {pn : ℕ} {tn : ℝ} {pf : ℕ} (hf : f ∈ F₁plus J S₁)
    (hf' : f' ∈ F₁plus J S₁) (hne : f' ≠ f) (hfA : SideAttach (chainModel J.whole).W f pn tn)
    (hfF : SideAttach (chainModel J.whole).W f pf 0)
    (hNF : sidePt (chainModel J.whole).W pn tn ≠ sidePt (chainModel J.whole).W pf 0)
    (hA' : SideAttach (chainModel J.whole).W f' pf 0)
    (hnL : off (chainModel J.whole).W.n ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) : ℕ) : ℝ) (pn + tn) <
      ((lL1 J + lL2 J : ℕ) : ℝ))
    (hfL : off (chainModel J.whole).W.n ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) : ℕ) : ℝ) (pf + 0) <
      ((lL1 J + lL2 J : ℕ) : ℝ))
    {e : Set Point} (he : e ∈ F₁plus J S₁) (hne' : e ≠ f') {pw : ℕ} {tw : ℝ} {pb : ℕ} {tb : ℝ}
    (hW : SideAttach (chainModel J.whole).W e pw tw)
    (hB : SideAttach (chainModel J.whole).W e pb tb)
    (hoW : ((lL1 J + lL2 J : ℕ) : ℝ) <
      off (chainModel J.whole).W.n ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) : ℕ) : ℝ) (pw + tw)) :
    e ≠ f ∧
      off (chainModel J.whole).W.n ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) : ℕ) : ℝ) (pb + tb) ≠
        off (chainModel J.whole).W.n ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) : ℕ) : ℝ) (pf + 0) ∧
      off (chainModel J.whole).W.n ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) : ℕ) : ℝ) (pn + tn) ≠
        off (chainModel J.whole).W.n ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) : ℕ) : ℝ) (pf + 0) := by
  have hC := corr_left J hP hT1 hS₁.2.1 hS₁.1
  have hM := hC.hM
  have hFs : F₁plus J S₁ ⊆ (chainModel J.whole).Adm := hC.hF
  have hg0 : (0 : ℝ) ≤ ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) : ℕ) : ℝ) := Nat.cast_nonneg _
  have hgn : ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) : ℕ) : ℝ) < (chainModel J.whole).W.n := by
    exact_mod_cast hC.hg
  obtain ⟨n0, n1⟩ := Corr.key_mem hfA.1 hfA.2.1 hfA.2.2.1
  obtain ⟨f0, f1⟩ := Corr.key_mem hfF.1 hfF.2.1 hfF.2.2.1
  obtain ⟨b0, b1⟩ := Corr.key_mem hB.1 hB.2.1 hB.2.2.1
  have hef : e ≠ f := by
    rintro rfl
    rcases key_of_two hM (hFs he) hfA hfF hNF hW with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> linarith
  refine ⟨hef, fun heq => ?_, fun heq => ?_⟩
  · have hk := off_inj hg0 hgn b0 b1 f0 f1 heq
    obtain ⟨rfl, rfl⟩ := sideKey_inj hB.2.1 hB.2.2.1 hfF.2.1 hfF.2.2.1 hk
    rcases tie_third hM hFs hf hf' he (Ne.symm hne) hfF hA' hB with h | h
    · exact hef h
    · exact hne' h
  · exact WalkAx.key_ne_of_pt_ne hfA hfF hNF (off_inj hg0 hgn n0 n1 f0 f1 heq)

/-- The forward invariant propagates across ties. -/
theorem propag_IL (hP : J.P.Simple) (hT1 : TopStrict J.left) {Q : Polygon}
    {S₁ : Set (Set Point)} (hS₁ : (chainModel J.left).ChordFamily Q S₁)
    (hF : (chainModel J.whole).ChordFamily Q (F₁plus J S₁)) {lo : ℝ}
    (hlo : ((lL1 J + lL2 J : ℕ) : ℝ) ≤ lo) : PropagL J S₁ (PhiIL J S₁ lo) := by
  intro f f' pn tn pf pb tb hf hf' hne hfA hfF hNF hA' hB hBne hn0 hnL hf0 hfL hΦ e he hne'
    pw tw pb' tb' hW hB' hWB hoW hoB
  have hC := corr_left J hP hT1 hS₁.2.1 hS₁.1
  have hg0 : (0 : ℝ) ≤ ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) : ℕ) : ℝ) := Nat.cast_nonneg _
  have hgn : ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) : ℕ) : ℝ) < (chainModel J.whole).W.n := by
    exact_mod_cast hC.hg
  obtain ⟨hef, hBF, hNFo⟩ := tie_step_factsL J hP hT1 hS₁ hf hf' hne hfA hfF hNF hA' hnL hfL he
    hne' hW hB' (lt_of_le_of_lt hlo hoW)
  have h1 := hΦ e he hef pw tw pb' tb' hW hB' hWB hoW hoB
  rcases lt_or_gt_of_ne hNFo with h | h
  · linarith
  · by_contra hc
    push Not at hc
    have := no_cross_off hC.hM hC.hF hF.1 hf he (Ne.symm hef) hfF hfA (Ne.symm hNF) hB' hW hg0
      hgn h (lt_of_le_of_ne hc (Ne.symm hBF)) h1
    linarith [this.2]

/-- The backward invariant propagates across ties. -/
theorem propag_KL (hP : J.P.Simple) (hT1 : TopStrict J.left) {Q : Polygon}
    {S₁ : Set (Set Point)} (hS₁ : (chainModel J.left).ChordFamily Q S₁)
    (hF : (chainModel J.whole).ChordFamily Q (F₁plus J S₁)) (oA : ℝ) :
    PropagL J S₁ (PhiKL J S₁ oA) := by
  intro f f' pn tn pf pb tb hf hf' hne hfA hfF hNF hA' hB hBne hn0 hnL hf0 hfL hΦ e he hne'
    pw tw pb' tb' hW hB' hWB hoW hoB hle
  have hC := corr_left J hP hT1 hS₁.2.1 hS₁.1
  have hg0 : (0 : ℝ) ≤ ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) : ℕ) : ℝ) := Nat.cast_nonneg _
  have hgn : ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) : ℕ) : ℝ) < (chainModel J.whole).W.n := by
    exact_mod_cast hC.hg
  obtain ⟨hef, hBF, hNFo⟩ := tie_step_factsL J hP hT1 hS₁ hf hf' hne hfA hfF hNF hA' hnL hfL he
    hne' hW hB' hoW
  have hlt := lt_of_le_of_ne hle hBF
  rcases lt_or_gt_of_ne hNFo with h | h
  · by_cases hb : off (chainModel J.whole).W.n ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) : ℕ) : ℝ) (pb' + tb') ≤
        off (chainModel J.whole).W.n ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) : ℕ) : ℝ) (pn + tn)
    · exact hΦ e he hef pw tw pb' tb' hW hB' hWB hoW hoB hb
    · push Not at hb
      exfalso
      have := no_cross_off hC.hM hC.hF hF.1 hf he (Ne.symm hef) hfA hfF hNF hB' hW hg0 hgn h
        hb hlt
      linarith [this.2]
  · exact hΦ e he hef pw tw pb' tb' hW hB' hWB hoW hoB (by linarith)

/-! ## The ends of a chain -/

/-- **The backward end** of a chain (orientation `-1`) lies in the `C₂` part before every
non-cut position facing `G` there. -/
theorem back_endL (hP : J.P.Simple) (hT1 : TopStrict J.left) {Q : Polygon}
    {S₁ : Set (Set Point)} (hS₁ : (chainModel J.left).ChordFamily Q S₁) {ρ : ℝ}
    (hρ : ρ = 1 ∨ ρ = -1) {G : Set Point} (hG : G ∈ (chainModel J.whole).regions (F₁plus J S₁))
    {h : Set Point} (hh : h ∈ F₁plus J S₁) {ph pz : ℕ} {th tz : ℝ}
    (hPa : SideAttach (chainModel J.whole).W h ph th)
    (hZa : SideAttach (chainModel J.whole).W h pz tz)
    (hne : sidePt (chainModel J.whole).W ph th ≠ sidePt (chainModel J.whole).W pz tz)
    (hS : SideOf (chainModel J.whole) ρ h G)
    (hori : 0 < -1 * ρ * ((sidePt (chainModel J.whole).W ph th).1 -
      (sidePt (chainModel J.whole).W pz tz).1))
    (hPL : off (chainModel J.whole).W.n ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) : ℕ) : ℝ) (ph + th) <
      ((lL1 J + lL2 J : ℕ) : ℝ))
    (hZout : ¬ (0 < off (chainModel J.whole).W.n ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) : ℕ) : ℝ) (pz + tz) ∧
      off (chainModel J.whole).W.n ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) : ℕ) : ℝ) (pz + tz) <
        ((lL1 J + lL2 J : ℕ) : ℝ)))
    {p₀ : ℕ} {t₀ : ℝ} (hp₀ : p₀ < (chainModel J.whole).W.n) (ht₀ : t₀ ∈ Ioo (0 : ℝ) 1)
    (hnc₀ : ¬ (chainModel J.whole).IsCut (F₁plus J S₁) (p₀ + t₀))
    (hfG₀ : (chainModel J.whole).Faces p₀ t₀ G)
    (ho₀ : ((lL1 J + lL2 J : ℕ) : ℝ) <
      off (chainModel J.whole).W.n ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) : ℕ) : ℝ) (p₀ + t₀)) :
    ((lL1 J + lL2 J : ℕ) : ℝ) ≤
        off (chainModel J.whole).W.n ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) : ℕ) : ℝ) (pz + tz) ∧
      off (chainModel J.whole).W.n ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) : ℕ) : ℝ) (pz + tz) <
        off (chainModel J.whole).W.n ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) : ℕ) : ℝ) (p₀ + t₀) := by
  have hC := corr_left J hP hT1 hS₁.2.1 hS₁.1
  have hg0 : (0 : ℝ) ≤ ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) : ℕ) : ℝ) := Nat.cast_nonneg _
  have hgn : ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) : ℕ) : ℝ) < (chainModel J.whole).W.n := by
    exact_mod_cast hC.hg
  have hsa := (side_arc hC.hM hC.hF hh hPa hZa hne hρ hG hS hori hp₀ ht₀ hfG₀).2 rfl
  obtain ⟨kP0, kP1⟩ := Corr.key_mem hPa.1 hPa.2.1 hPa.2.2.1
  obtain ⟨kZ0, kZ1⟩ := Corr.key_mem hZa.1 hZa.2.1 hZa.2.2.1
  obtain ⟨kx0, kx1⟩ := Corr.key_mem hp₀ ht₀.1.le ht₀.2
  have hZ0 := off_nonneg kZ0 hgn
  have hP0 := off_nonneg kP0 hgn
  have hLZ : ((lL1 J + lL2 J : ℕ) : ℝ) ≤
      off (chainModel J.whole).W.n ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) : ℕ) : ℝ) (pz + tz) := by
    by_contra hlt
    push Not at hlt
    rcases hZ0.lt_or_eq with hpos | hzero
    · exact hZout ⟨hpos, hlt⟩
    · apply hsa
      rcases hP0.lt_or_eq with hP0' | hP0'
      · exact (sideInArc_rev_iff_off hg0 hgn kZ0 kZ1 kP0 kP1 kx0 kx1 (by linarith)).2
          (Or.inr (by linarith))
      · exfalso
        have hk := off_inj hg0 hgn kP0 kP1 kZ0 kZ1 (by linarith)
        exact hne (by obtain ⟨rfl, rfl⟩ := sideKey_inj hPa.2.1 hPa.2.2.1 hZa.2.1 hZa.2.2.1 hk; rfl)
  refine ⟨hLZ, ?_⟩
  have hPZ : off (chainModel J.whole).W.n ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) : ℕ) : ℝ) (ph + th) <
      off (chainModel J.whole).W.n ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) : ℕ) : ℝ) (pz + tz) := by linarith
  have hle : off (chainModel J.whole).W.n ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) : ℕ) : ℝ) (pz + tz) ≤
      off (chainModel J.whole).W.n ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) : ℕ) : ℝ) (p₀ + t₀) := by
    by_contra hc
    push Not at hc
    exact hsa ((sideInArc_iff_off hg0 hgn kP0 kP1 kZ0 kZ1 kx0 kx1 hPZ).2 ⟨by linarith, hc⟩)
  rcases hle.lt_or_eq with hq | hq
  · exact hq
  · exact absurd ⟨h, hh, pz, tz, hZa, (off_inj hg0 hgn kZ0 kZ1 kx0 kx1 hq).symm⟩ hnc₀

/-- **The forward end** of a chain (orientation `1`) is the shared vertex copy at offset `0`, or
lies in the `C₂` part after every non-cut position facing `G` there. -/
theorem fwd_endL (hP : J.P.Simple) (hT1 : TopStrict J.left) {Q : Polygon}
    {S₁ : Set (Set Point)} (hS₁ : (chainModel J.left).ChordFamily Q S₁) {ρ : ℝ}
    (hρ : ρ = 1 ∨ ρ = -1) {G : Set Point} (hG : G ∈ (chainModel J.whole).regions (F₁plus J S₁))
    {h : Set Point} (hh : h ∈ F₁plus J S₁) {ph pz : ℕ} {th tz : ℝ}
    (hPa : SideAttach (chainModel J.whole).W h ph th)
    (hZa : SideAttach (chainModel J.whole).W h pz tz)
    (hne : sidePt (chainModel J.whole).W ph th ≠ sidePt (chainModel J.whole).W pz tz)
    (hS : SideOf (chainModel J.whole) ρ h G)
    (hori : 0 < 1 * ρ * ((sidePt (chainModel J.whole).W ph th).1 -
      (sidePt (chainModel J.whole).W pz tz).1))
    (hPL : off (chainModel J.whole).W.n ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) : ℕ) : ℝ) (ph + th) <
      ((lL1 J + lL2 J : ℕ) : ℝ))
    (hZout : ¬ (0 < off (chainModel J.whole).W.n ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) : ℕ) : ℝ) (pz + tz) ∧
      off (chainModel J.whole).W.n ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) : ℕ) : ℝ) (pz + tz) <
        ((lL1 J + lL2 J : ℕ) : ℝ)))
    {p₀ : ℕ} {t₀ : ℝ} (hp₀ : p₀ < (chainModel J.whole).W.n) (ht₀ : t₀ ∈ Ioo (0 : ℝ) 1)
    (hnc₀ : ¬ (chainModel J.whole).IsCut (F₁plus J S₁) (p₀ + t₀))
    (hfG₀ : (chainModel J.whole).Faces p₀ t₀ G)
    (_ho₀ : ((lL1 J + lL2 J : ℕ) : ℝ) <
      off (chainModel J.whole).W.n ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) : ℕ) : ℝ) (p₀ + t₀)) :
    off (chainModel J.whole).W.n ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) : ℕ) : ℝ) (pz + tz) = 0 ∨
      (((lL1 J + lL2 J : ℕ) : ℝ) ≤
          off (chainModel J.whole).W.n ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) : ℕ) : ℝ) (pz + tz) ∧
        off (chainModel J.whole).W.n ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) : ℕ) : ℝ) (p₀ + t₀) <
          off (chainModel J.whole).W.n ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) : ℕ) : ℝ) (pz + tz)) := by
  have hC := corr_left J hP hT1 hS₁.2.1 hS₁.1
  have hg0 : (0 : ℝ) ≤ ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) : ℕ) : ℝ) := Nat.cast_nonneg _
  have hgn : ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) : ℕ) : ℝ) < (chainModel J.whole).W.n := by
    exact_mod_cast hC.hg
  have hsa := (side_arc hC.hM hC.hF hh hPa hZa hne hρ hG hS hori hp₀ ht₀ hfG₀).1 rfl
  obtain ⟨kP0, kP1⟩ := Corr.key_mem hPa.1 hPa.2.1 hPa.2.2.1
  obtain ⟨kZ0, kZ1⟩ := Corr.key_mem hZa.1 hZa.2.1 hZa.2.2.1
  obtain ⟨kx0, kx1⟩ := Corr.key_mem hp₀ ht₀.1.le ht₀.2
  have hZ0 := off_nonneg kZ0 hgn
  rcases hZ0.lt_or_eq with hpos | hzero
  · right
    have hLZ : ((lL1 J + lL2 J : ℕ) : ℝ) ≤
        off (chainModel J.whole).W.n ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) : ℕ) : ℝ) (pz + tz) := by
      by_contra hlt
      push Not at hlt
      exact hZout ⟨hpos, hlt⟩
    refine ⟨hLZ, ?_⟩
    have hPZ : off (chainModel J.whole).W.n ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) : ℕ) : ℝ) (ph + th) <
        off (chainModel J.whole).W.n ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) : ℕ) : ℝ) (pz + tz) := by linarith
    have hle : off (chainModel J.whole).W.n ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) : ℕ) : ℝ) (p₀ + t₀) ≤
        off (chainModel J.whole).W.n ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) : ℕ) : ℝ) (pz + tz) := by
      by_contra hc
      push Not at hc
      exact hsa ((sideInArc_rev_iff_off hg0 hgn kP0 kP1 kZ0 kZ1 kx0 kx1 hPZ).2 (Or.inr hc))
    rcases hle.lt_or_eq with hq | hq
    · exact hq
    · exact absurd ⟨h, hh, pz, tz, hZa, off_inj hg0 hgn kx0 kx1 kZ0 kZ1 hq⟩ hnc₀
  · exact Or.inl hzero.symm

/-- **The conclusion of the bracketL lemma** for a non-cut position with offset `o₀` in the `C₂`
part facing a region without a label: a chord `h` of `F₂⁺` (in a chord of `S₁` with `V` on the
side of the region, or ending at the shared vertex) is attached at a key `Z` after `o₀` (or at
offset `0`), and no chord of `F₂⁺` with an attachment inside the right stretch (not at offset
`0`) has an attachment between `o₀` and `Z`. -/
def BracketConclL (S₁ : Set (Set Point)) (ρ : ℝ) (V : Set Point) (o₀ : ℝ) : Prop :=
  ∃ h ∈ F₁plus J S₁, ∃ (pz : ℕ) (tz : ℝ), SideAttach (chainModel J.whole).W h pz tz ∧
    ((∃ c ∈ S₁, h ⊆ c ∧ SideOf (chainModel J.left) ρ c V) ∨
      sidePt (chainModel J.whole).W pz tz = J.shared) ∧
    (off (chainModel J.whole).W.n ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) : ℕ) : ℝ) (pz + tz) = 0 ∨
      (((lL1 J + lL2 J : ℕ) : ℝ) ≤
          off (chainModel J.whole).W.n ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) : ℕ) : ℝ) (pz + tz) ∧
        o₀ < off (chainModel J.whole).W.n ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) : ℕ) : ℝ) (pz + tz))) ∧
    ∀ e ∈ F₁plus J S₁, ∀ (pw : ℕ) (tw : ℝ) (pb : ℕ) (tb : ℝ),
      SideAttach (chainModel J.whole).W e pw tw → SideAttach (chainModel J.whole).W e pb tb →
      sidePt (chainModel J.whole).W pw tw ≠ sidePt (chainModel J.whole).W pb tb →
      o₀ < off (chainModel J.whole).W.n ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) : ℕ) : ℝ) (pw + tw) →
      (off (chainModel J.whole).W.n ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) : ℕ) : ℝ) (pz + tz) = 0 ∨
        off (chainModel J.whole).W.n ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) : ℕ) : ℝ) (pw + tw) <
          off (chainModel J.whole).W.n ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) : ℕ) : ℝ) (pz + tz)) →
      off (chainModel J.whole).W.n ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) : ℕ) : ℝ) (pb + tb) <
        ((lL1 J + lL2 J : ℕ) : ℝ) →
      off (chainModel J.whole).W.n ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) : ℕ) : ℝ) (pb + tb) ≠ 0 → False

/-- **The bracketL lemma, from a tie.**  Let `fb`, `ff` be the two chords of `F₂⁺` of a tie at a
position `A` inside the right stretch, with the region `G` (without a label) on their side `ρ`,
`fb` oriented by `-1` and `ff` by `1`, each contained in a chord of `S₁` with `V` on its side `ρ`
(or ending at the shared vertex).  Then for every non-cut position of the `C₂` part facing `G`,
the conclusion `BracketConclL` holds. -/
theorem bracket_coreL (hP : J.P.Simple) (hT1 : TopStrict J.left) {Q : Polygon}
    {S₁ : Set (Set Point)} (hS₁ : (chainModel J.left).ChordFamily Q S₁)
    (hF : (chainModel J.whole).ChordFamily Q (F₁plus J S₁)) {ρ : ℝ} (hρ : ρ = 1 ∨ ρ = -1)
    {G V : Set Point} (hG : G ∈ (chainModel J.whole).regions (F₁plus J S₁))
    (hV : V ∈ (chainModel J.left).regions S₁) (hU : ∀ V', ¬ LLabel J S₁ G V')
    {fb ff : Set Point} (hfb : fb ∈ F₁plus J S₁) (hff : ff ∈ F₁plus J S₁) (hbf : fb ≠ ff)
    {pa : ℕ}
    (hA0 : 0 < off (chainModel J.whole).W.n ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) : ℕ) : ℝ) (pa + 0))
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
    (hbT : (∃ c ∈ S₁, fb ⊆ c ∧ SideOf (chainModel J.left) ρ c V) ∨
      sidePt (chainModel J.whole).W pbb tbb = J.shared)
    (hfT : (∃ c ∈ S₁, ff ⊆ c ∧ SideOf (chainModel J.left) ρ c V) ∨
      sidePt (chainModel J.whole).W pff tff = J.shared)
    (hbsplit : tbb = 0 → dOf (chainModel J.whole).W.n (6 + tpos J.whole (J.m₁ + 2 * J.m₂)) pbb <
      lL1 J + lL2 J → dOf (chainModel J.whole).W.n (6 + tpos J.whole (J.m₁ + 2 * J.m₂)) pbb ≠ lL1 J)
    (hfsplit : tff = 0 → dOf (chainModel J.whole).W.n (6 + tpos J.whole (J.m₁ + 2 * J.m₂)) pff <
      lL1 J + lL2 J → dOf (chainModel J.whole).W.n (6 + tpos J.whole (J.m₁ + 2 * J.m₂)) pff ≠ lL1 J)
    {p₀ : ℕ} {t₀ : ℝ} (hp₀ : p₀ < (chainModel J.whole).W.n) (ht₀ : t₀ ∈ Ioo (0 : ℝ) 1)
    (hnc₀ : ¬ (chainModel J.whole).IsCut (F₁plus J S₁) (p₀ + t₀))
    (hfG₀ : (chainModel J.whole).Faces p₀ t₀ G)
    (ho₀ : ((lL1 J + lL2 J : ℕ) : ℝ) <
      off (chainModel J.whole).W.n ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) : ℕ) : ℝ) (p₀ + t₀)) :
    BracketConclL J S₁ ρ V
      (off (chainModel J.whole).W.n ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) : ℕ) : ℝ) (p₀ + t₀)) := by
  have hC := corr_left J hP hT1 hS₁.2.1 hS₁.1
  have hM := hC.hM
  have hFs : F₁plus J S₁ ⊆ (chainModel J.whole).Adm := hC.hF
  have hg0 : (0 : ℝ) ≤ ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) : ℕ) : ℝ) := Nat.cast_nonneg _
  have hgn : ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) : ℕ) : ℝ) < (chainModel J.whole).W.n := by
    exact_mod_cast hC.hg
  set o := off (chainModel J.whole).W.n ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) : ℕ) : ℝ) with hodef
  set L : ℝ := ((lL1 J + lL2 J : ℕ) : ℝ) with hLdef
  set o₀ := o (p₀ + t₀) with ho₀def
  set oA := o (pa + 0) with hoAdef
  -- the backward run
  obtain ⟨hb, hhb, pP, tP, pZ, tZ, hPa, hZa, hPZ, hSb, horib, -, hP0, hPL, hZout, hΦb⟩ :=
    chain_genL J hP hT1 hS₁ hF hρ (Or.inr rfl) hG hV hU (PhiKL J S₁ oA)
      (propag_KL J hP hT1 hS₁ hF oA) _ fb pa 0 pbb tbb le_rfl hfb hbA hbB hbne hbS hbo hbT hA0
      hAL hbsplit (fun _ _ _ _ _ _ _ _ _ _ _ _ hle => hle)
  obtain ⟨hLZb, hZb0⟩ := back_endL J hP hT1 hS₁ hρ hG hhb hPa hZa hPZ hSb horib hPL hZout hp₀ ht₀
    hnc₀ hfG₀ ho₀
  obtain ⟨kP0, kP1⟩ := Corr.key_mem hPa.1 hPa.2.1 hPa.2.2.1
  obtain ⟨kA0, kA1⟩ := Corr.key_mem hbA.1 hbA.2.1 hbA.2.2.1
  -- the far attachment of `fb` is before `o₀`
  have hfbfar : ∀ (pw : ℕ) (tw : ℝ), SideAttach (chainModel J.whole).W fb pw tw →
      o₀ < o (pw + tw) → False := by
    intro pw tw hW hoW
    rcases key_of_two hM (hFs hfb) hbA hbB hbne hW with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · linarith
    · have hout : ¬ (0 < o (pw + tw) ∧ o (pw + tw) < L) := fun h => by linarith [h.2]
      have := back_endL J hP hT1 hS₁ hρ hG hfb hbA hbB hbne hbS hbo hAL hout hp₀ ht₀ hnc₀ hfG₀ ho₀
      linarith [this.2]
  -- the base of the forward run
  have hbase : PhiIL J S₁ o₀ ff oA := by
    intro e he hne pw tw pb tb hW hB hWB hoW hoB
    have heb : e ≠ fb := fun h => hfbfar pw tw (h ▸ hW) hoW
    have hehb : e ≠ hb := by
      rintro rfl
      rcases key_of_two hM (hFs he) hPa hZa hPZ hW with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> linarith
    obtain ⟨kB0, kB1⟩ := Corr.key_mem hB.1 hB.2.1 hB.2.2.1
    have hBP : o (pb + tb) ≤ o (pP + tP) := by
      by_contra hc
      push Not at hc
      have := no_cross_off hM hFs hF.1 hhb he (Ne.symm hehb) hPa hZa hPZ hB hW hg0 hgn
        (by linarith) hc (by linarith)
      linarith [this.2]
    have hle := hΦb e he hehb pw tw pb tb hW hB hWB (by linarith) hoB hBP
    rcases hle.lt_or_eq with h | h
    · exact h
    · exfalso
      have hk := off_inj hg0 hgn kB0 kB1 kA0 kA1 h
      obtain ⟨rfl, rfl⟩ := sideKey_inj hB.2.1 hB.2.2.1 hbA.2.1 hbA.2.2.1 hk
      rcases tie_third hM hFs hff hfb he (Ne.symm hbf) hfA hbA hB with h' | h'
      · exact hne h'
      · exact heb h'
  -- the forward run
  obtain ⟨hf, hhf, qP, sP, qZ, sZ, hQa, hZa', hQZ, hSf, horif, hTf, hQ0, hQL, hZout', hΦf⟩ :=
    chain_genL J hP hT1 hS₁ hF hρ (Or.inl rfl) hG hV hU (PhiIL J S₁ o₀)
      (propag_IL J hP hT1 hS₁ hF ho₀.le) _ ff pa 0 pff tff le_rfl hff hfA hfF hfne hfS hfo hfT hA0
      hAL hfsplit hbase
  have hfe := fwd_endL J hP hT1 hS₁ hρ hG hhf hQa hZa' hQZ hSf horif hQL hZout' hp₀ ht₀ hnc₀ hfG₀
    ho₀
  refine ⟨hf, hhf, qZ, sZ, hZa', hTf, hfe, ?_⟩
  intro e he pw tw pb tb hW hB hWB hoW hoZ hoB hB0
  obtain ⟨kB0, kB1⟩ := Corr.key_mem hB.1 hB.2.1 hB.2.2.1
  have hehf : e ≠ hf := by
    rintro rfl
    rcases key_of_two hM (hFs he) hQa hZa' hQZ hW with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · linarith
    · rcases hoZ with h | h <;> linarith
  have h1 := hΦf e he hehf pw tw pb tb hW hB hWB hoW hoB
  rcases hfe with hz | ⟨hLz, hz⟩
  · have hB0' : 0 < o (pb + tb) := lt_of_le_of_ne (off_nonneg kB0 hgn) (Ne.symm hB0)
    have := no_cross_off hM hFs hF.1 hhf he (Ne.symm hehf) hZa' hQa (Ne.symm hQZ) hB hW hg0 hgn
      (by rw [hz]; exact hQ0) (by rw [hz]; exact hB0') h1
    linarith [this.2]
  · rcases hoZ with h | h
    · linarith
    · have := no_cross_off hM hFs hF.1 hhf he (Ne.symm hehf) hQa hZa' hQZ hW hB hg0 hgn
        (by linarith) (by linarith) h
      linarith [this.1]

/-- **The bracketL lemma.**  Let `G` be a region of `F₂⁺` without a label, on the side `ρ` of a
chord `e ⊆ c ∈ S₁` of `F₂⁺` attached at a position of the right stretch (not the base or the
split vertex), with `V` on the side `ρ` of `c`.  Then for every non-cut position of the `C₂` part
facing `G`, the next chord of `F₂⁺` with an attachment in the right stretch is a chord in a
chord of `S₁` with `V` on the side of `G` (or ends at the shared vertex) — `BracketConclL`. -/
theorem bracketL (hP : J.P.Simple) (hT1 : TopStrict J.left) {Q : Polygon}
    {S₁ : Set (Set Point)} (hS₁ : (chainModel J.left).ChordFamily Q S₁)
    (hF : (chainModel J.whole).ChordFamily Q (F₁plus J S₁)) {ρ : ℝ} (hρ : ρ = 1 ∨ ρ = -1)
    {G V : Set Point} (hG : G ∈ (chainModel J.whole).regions (F₁plus J S₁))
    (hV : V ∈ (chainModel J.left).regions S₁) (hU : ∀ V', ¬ LLabel J S₁ G V')
    {e c : Set Point} (he : e ∈ F₁plus J S₁) (hc : c ∈ S₁) (hec : e ⊆ c) {d : ℕ}
    (hd : d < lL1 J + lL2 J) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1)
    (hsec : t = 0 → d ≠ 0 ∧ d ≠ lL1 J)
    (heA : SideAttach (chainModel J.whole).W e
      ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) + d) % (chainModel J.whole).W.n) t)
    (hGs : SideOf (chainModel J.whole) ρ e G) (hVs : SideOf (chainModel J.left) ρ c V)
    {p₀ : ℕ} {t₀ : ℝ} (hp₀ : p₀ < (chainModel J.whole).W.n) (ht₀ : t₀ ∈ Ioo (0 : ℝ) 1)
    (hnc₀ : ¬ (chainModel J.whole).IsCut (F₁plus J S₁) (p₀ + t₀))
    (hfG₀ : (chainModel J.whole).Faces p₀ t₀ G)
    (ho₀ : ((lL1 J + lL2 J : ℕ) : ℝ) <
      off (chainModel J.whole).W.n ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) : ℕ) : ℝ) (p₀ + t₀)) :
    BracketConclL J S₁ ρ V
      (off (chainModel J.whole).W.n ((6 + tpos J.whole (J.m₁ + 2 * J.m₂) : ℕ) : ℝ) (p₀ + t₀)) := by
  have hC := corr_left J hP hT1 hS₁.2.1 hS₁.1
  have hM := hC.hM
  have hFs : F₁plus J S₁ ⊆ (chainModel J.whole).Adm := hC.hF
  rcases local_stepL J hP hT1 hS₁ hF hd ht0 ht1 hsec he hc hec heA hρ hG hV hGs hVs with
    hRL | ⟨rfl, f', hf', hne, hA', hS', hpart⟩
  · exact absurd hRL (hU V)
  have hd0 : d ≠ 0 := (hsec rfl).1
  set W := (chainModel J.whole).W with hWdef
  set g := 6 + tpos J.whole (J.m₁ + 2 * J.m₂) with hgdef
  set A := (g + d) % W.n with hAdef
  obtain ⟨pb, tb, hB, hBne⟩ := hM.other_attach (hFs he) heA
  obtain ⟨pb', tb', hB', hBne'⟩ := hM.other_attach (hFs hf') hA'
  obtain ⟨-, hy, -⟩ := hM.attach_seg (hFs he) heA hB (Ne.symm hBne)
  obtain ⟨-, hy', -⟩ := hM.attach_seg (hFs hf') hA' hB' (Ne.symm hBne')
  have h1 : (sidePt W pb tb).1 ≠ (sidePt W A 0).1 :=
    fun h => hBne (Geometry.point_ext h hy.symm)
  have h1' : (sidePt W pb' tb').1 ≠ (sidePt W A 0).1 :=
    fun h => hBne' (Geometry.point_ext h hy'.symm)
  have hopp := tie_opposite hM hFs he hf' hne heA hA' hB.2.2.2.1 hB'.2.2.2.1 h1 h1'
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
  have hoA := hC.off_M hd (t := 0) le_rfl zero_lt_one
  have hA0 : 0 < off W.n (g : ℝ) ((A : ℝ) + 0) := by
    rw [hoA]
    have : (1 : ℝ) ≤ d := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hd0
    linarith
  have hAL : off W.n (g : ℝ) ((A : ℝ) + 0) < ((lL1 J + lL2 J : ℕ) : ℝ) := by
    rw [hoA]
    have : (d : ℝ) + 1 ≤ ((lL1 J + lL2 J : ℕ) : ℝ) := by exact_mod_cast hd
    linarith
  have hsplit : ∀ {f : Set Point} {q : ℕ} {s : ℝ}, f ∈ F₁plus J S₁ → SideAttach W f A 0 →
      SideAttach W f q s → sidePt W q s ≠ sidePt W A 0 →
      s = 0 → dOf W.n g q < lL1 J + lL2 J → dOf W.n g q ≠ lL1 J := by
    intro f q s hf hfA hfQ hne2 hs hlt
    subst hs
    obtain ⟨hq, -⟩ := hC.decomp hfQ.1 hfQ.2.1 hfQ.2.2.1
    have hfQ2 := hfQ
    rw [← hq] at hfQ2
    have hne3 : sidePt W A 0 ≠ sidePt W ((g + dOf W.n g q) % W.n) 0 := by
      rw [hq]; exact Ne.symm hne2
    exact far_ne_splitL J hP hT1 hS₁.2.1 hS₁.1 hd hlt le_rfl zero_lt_one hf hfA hfQ2 hne3
  have hTf' : (∃ c ∈ S₁, f' ⊆ c ∧ SideOf (chainModel J.left) ρ c V) ∨
      sidePt W pb' tb' = J.shared := by
    rcases hpart with h | h
    · exact Or.inl h
    · exact Or.inr (h pb' tb' hB' hBne')
  rcases hθ with rfl | rfl
  · exact bracket_coreL J hP hT1 hS₁ hF hρ hG hV hU hf' he hne hA0 hAL hA' heA hB' hB
      (Ne.symm hBne') (Ne.symm hBne) hS' hGs (by linarith) hori hTf'
      (Or.inl ⟨c, hc, hec, hVs⟩) (hsplit hf' hA' hB' hBne') (hsplit he heA hB hBne) hp₀ ht₀
      hnc₀ hfG₀ ho₀
  · exact bracket_coreL J hP hT1 hS₁ hF hρ hG hV hU he hf' (Ne.symm hne) hA0 hAL heA hA' hB hB'
      (Ne.symm hBne) (Ne.symm hBne') hGs hS' hori (by linarith)
      (Or.inl ⟨c, hc, hec, hVs⟩) hTf' (hsplit he heA hB hBne) (hsplit hf' hA' hB' hBne') hp₀ ht₀
      hnc₀ hfG₀ ho₀

end ChainWalk

end Sweep

end

end Chazelle.Core
