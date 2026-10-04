module

public import Chazelle.Core.SweepChain

/-!
# The sweep (WP-D), part 9: chain brackets (events in unlabelled regions)

A region `G` of `F₂⁺` without a label (`∀ V, ¬ RLabel J S₂ G V`) that lies on the side `ρ` of a
fused chord `e ⊆ c ∈ S₂` attached in the right stretch is the middle region of a *chain*: the
collinear chords of `F₂⁺` through ties at `C₂` vertices, all with `G` on their side `ρ` and all
contained in chords of `S₂` with the same region `V` of `S₂` on their side `ρ` (`local_step`).
The chain leaves the right stretch at its two ends `Z₂`, `Z₁`, and it acts as a *bracket*: the
positions of the `C₁` part faced by `G` lie between `Z₂` and `Z₁`, and no chord of `F₂⁺` with an
attachment in `[0, L]` (offsets from the base of the right stretch) is attached strictly between
them, except at the shared vertex.  So the first such cut after a position faced by `G` is the
end `Z₁` of the chain, made by a chord whose chord of `S₂` has `V` on the side of `G`: the sweep
finds it among the pieces of the exit chords of its label `V`.

* `side_arc`: walk order in offsets (`sideInArc_rev_iff_off`, `no_cross_off` are in
  `SweepLabelGap`).
* `chain_gen`: the walk along a chain with an invariant propagated across ties.
-/

namespace Chazelle.Core

@[expose] public section

open Set Filter Topology Metric
open Chazelle.Chain (SideAttach sideInArc sidePt sideLeft sideKey_inj)
open Chazelle.Jordan (offset)
open Chazelle.Geometry (lerp)
open WalkEmbed

namespace Sweep

/-- **The side of a chord confines the positions facing it** (the core of `chord_bound`): if `G`
is on the side `ρ` of `f`, attached at `N` and `Fr`, with orientation `θ`, then no position
facing `G` lies in the cyclic interval from `Fr` to `N` (`θ = 1`) or from `N` to `Fr`
(`θ = -1`). -/
theorem side_arc {M : Model} (hM : WalkAx M) {F : Set (Set Point)} (hF : F ⊆ M.Adm)
    {f : Set Point} (hf : f ∈ F) {pn pf : ℕ} {tn tf : ℝ} (hN : SideAttach M.W f pn tn)
    (hFr : SideAttach M.W f pf tf) (hNF : sidePt M.W pn tn ≠ sidePt M.W pf tf) {ρ : ℝ}
    (hρ : ρ = 1 ∨ ρ = -1) {G : Set Point} (hG : G ∈ M.regions F) (hS : SideOf M ρ f G)
    {θ : ℝ} (hori : 0 < θ * ρ * ((sidePt M.W pn tn).1 - (sidePt M.W pf tf).1)) {p : ℕ}
    (hp : p < M.W.n) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (hfG : M.Faces p t G) :
    (θ = 1 → ¬ sideInArc (pf + tf) (pn + tn) (p + t)) ∧
      (θ = -1 → ¬ sideInArc (pn + tn) (pf + tf) (p + t)) := by
  obtain ⟨hfseg, hy, hopen, -, -⟩ := hM.attach_seg (hF hf) hN hFr hNF
  have hmid : lerp (sidePt M.W pn tn) (sidePt M.W pf tf) (1 / 2) ∈ f := by
    rw [hfseg]; exact Geometry.lerp_mem_segment _ _ (by norm_num) (by norm_num)
  have hmidD := hopen (1 / 2) ⟨by norm_num, by norm_num⟩
  have hsym : lerp (sidePt M.W pf tf) (sidePt M.W pn tn) (1 / 2) =
      lerp (sidePt M.W pn tn) (sidePt M.W pf tf) (1 / 2) := by
    apply Geometry.point_ext <;> simp [Geometry.lerp] <;> ring
  constructor
  · intro hθ1
    subst hθ1
    have hleft := left_of_side hρ hS (a := sidePt M.W pf tf) (b := sidePt M.W pn tn) hy.symm
      (by rw [hsym]; exact hmid) (by rw [hsym]; exact hmidD) (by linarith)
    exact fun hin => hM.not_left_of_after hF hf hFr hN (Ne.symm hNF) hG hp ht hin hfG hleft
  · intro hθ1
    subst hθ1
    have hleft := left_of_side hρ hS (a := sidePt M.W pn tn) (b := sidePt M.W pf tf) hy hmid
      hmidD (by linarith)
    exact fun hin => hM.not_left_of_after hF hf hN hFr hNF hG hp ht hin hfG hleft

/-- **A third chord at a tie** is one of the two chords of the tie. -/
theorem tie_third {M : Model} (hM : WalkAx M) {F : Set (Set Point)} (hF : F ⊆ M.Adm)
    {c c' e : Set Point} (hc : c ∈ F) (hc' : c' ∈ F) (he : e ∈ F) (hne : c ≠ c') {p : ℕ}
    {t : ℝ} (hA : SideAttach M.W c p t) (hA' : SideAttach M.W c' p t)
    (hE : SideAttach M.W e p t) : e = c ∨ e = c' := by
  rcases hM.tie_pair hF hc hc' hne hA hA' with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · obtain ⟨-, -, h⟩ := hM.tie_shape hF hc hc' hA hA' h1 h2
    exact h e he hE
  · obtain ⟨-, -, h⟩ := hM.tie_shape hF hc' hc hA' hA h2 h1
    rcases h e he hE with h | h
    · exact Or.inr h
    · exact Or.inl h

/-- A key of a chord is one of two given keys of it with distinct points. -/
theorem key_of_two {M : Model} (hM : WalkAx M) {c : Set Point} (hc : c ∈ M.Adm)
    {pa pb p : ℕ} {ta tb t : ℝ} (hA : SideAttach M.W c pa ta) (hB : SideAttach M.W c pb tb)
    (hAB : sidePt M.W pa ta ≠ sidePt M.W pb tb) (hP : SideAttach M.W c p t) :
    (p = pa ∧ t = ta) ∨ (p = pb ∧ t = tb) := by
  obtain ⟨hseg, -, hopen, -, -⟩ := hM.attach_seg hc hA hB hAB
  rw [hseg] at hP
  have hP' := hP
  rw [← hseg] at hP'
  rcases hM.attach_endpoint hopen hP with h | h
  · exact Or.inl (hM.attach_unique hc hP' hA h)
  · exact Or.inr (hM.attach_unique hc hP' hB h)

/-! ## Walking along a chain with an invariant -/

section ChainWalk

variable (J : Merge.Junction)

/-- **An invariant propagated across ties** of the right stretch: if `Φ` holds for a chord `f`
at its near attachment, and `f'` is the other chord of the tie at the far attachment of `f`
(both in the right stretch), then `Φ` holds for `f'` at that attachment. -/
def Propag (S₂ : Set (Set Point)) (Φ : Set Point → ℝ → Prop) : Prop :=
  ∀ (f f' : Set Point) (pn : ℕ) (tn : ℝ) (pf pb : ℕ) (tb : ℝ), f ∈ F₂plus J S₂ →
    f' ∈ F₂plus J S₂ → f' ≠ f → SideAttach (chainModel J.whole).W f pn tn →
    SideAttach (chainModel J.whole).W f pf 0 →
    sidePt (chainModel J.whole).W pn tn ≠ sidePt (chainModel J.whole).W pf 0 →
    SideAttach (chainModel J.whole).W f' pf 0 → SideAttach (chainModel J.whole).W f' pb tb →
    sidePt (chainModel J.whole).W pb tb ≠ sidePt (chainModel J.whole).W pf 0 →
    0 < off (chainModel J.whole).W.n ((6 + tpos J.whole J.m₁ : ℕ) : ℝ) (pn + tn) →
    off (chainModel J.whole).W.n ((6 + tpos J.whole J.m₁ : ℕ) : ℝ) (pn + tn) <
      ((rL1 J + rL2 J : ℕ) : ℝ) →
    0 < off (chainModel J.whole).W.n ((6 + tpos J.whole J.m₁ : ℕ) : ℝ) (pf + 0) →
    off (chainModel J.whole).W.n ((6 + tpos J.whole J.m₁ : ℕ) : ℝ) (pf + 0) <
      ((rL1 J + rL2 J : ℕ) : ℝ) →
    Φ f (off (chainModel J.whole).W.n ((6 + tpos J.whole J.m₁ : ℕ) : ℝ) (pn + tn)) →
    Φ f' (off (chainModel J.whole).W.n ((6 + tpos J.whole J.m₁ : ℕ) : ℝ) (pf + 0))

/-- **The end of a chain**: a chord `h` of `F₂⁺` with `G` on its side `ρ`, with near attachment
in the right stretch and far attachment outside it, oriented by `θ`, contained in a chord of
`S₂` with `V` on its side `ρ` (or ending at the shared vertex), satisfying the invariant `Φ` at
its near attachment. -/
def ChainEnd (S₂ : Set (Set Point)) (ρ θ : ℝ) (G V : Set Point)
    (Φ : Set Point → ℝ → Prop) : Prop :=
  ∃ h ∈ F₂plus J S₂, ∃ (ph : ℕ) (th : ℝ) (pz : ℕ) (tz : ℝ),
    SideAttach (chainModel J.whole).W h ph th ∧ SideAttach (chainModel J.whole).W h pz tz ∧
    sidePt (chainModel J.whole).W ph th ≠ sidePt (chainModel J.whole).W pz tz ∧
    SideOf (chainModel J.whole) ρ h G ∧
    0 < θ * ρ * ((sidePt (chainModel J.whole).W ph th).1 -
      (sidePt (chainModel J.whole).W pz tz).1) ∧
    ((∃ c ∈ S₂, h ⊆ c ∧ SideOf (chainModel J.right) ρ c V) ∨
      sidePt (chainModel J.whole).W pz tz = J.shared) ∧
    0 < off (chainModel J.whole).W.n ((6 + tpos J.whole J.m₁ : ℕ) : ℝ) (ph + th) ∧
    off (chainModel J.whole).W.n ((6 + tpos J.whole J.m₁ : ℕ) : ℝ) (ph + th) <
      ((rL1 J + rL2 J : ℕ) : ℝ) ∧
    ¬ (0 < off (chainModel J.whole).W.n ((6 + tpos J.whole J.m₁ : ℕ) : ℝ) (pz + tz) ∧
      off (chainModel J.whole).W.n ((6 + tpos J.whole J.m₁ : ℕ) : ℝ) (pz + tz) <
        ((rL1 J + rL2 J : ℕ) : ℝ)) ∧
    Φ h (off (chainModel J.whole).W.n ((6 + tpos J.whole J.m₁ : ℕ) : ℝ) (ph + th))

/-- **Walking along a chain of an unlabelled region.**  Starting from a chord `f` of `F₂⁺` with
near attachment in the right stretch, `G` (without a label) on its side `ρ`, contained in a
chord of `S₂` with `V` on its side `ρ`, the chain of ties reaches a chord leaving the right
stretch (`ChainEnd`), and an invariant propagated across ties holds there. -/
theorem chain_gen (hP : J.P.Simple) (hT2 : TopStrict J.right) {Q : Polygon}
    {S₂ : Set (Set Point)} (hS₂ : (chainModel J.right).ChordFamily Q S₂)
    (hF : (chainModel J.whole).ChordFamily Q (F₂plus J S₂)) {ρ θ : ℝ} (hρ : ρ = 1 ∨ ρ = -1)
    (hθ : θ = 1 ∨ θ = -1) {G V : Set Point}
    (hG : G ∈ (chainModel J.whole).regions (F₂plus J S₂))
    (hV : V ∈ (chainModel J.right).regions S₂) (hU : ∀ V', ¬ RLabel J S₂ G V')
    (Φ : Set Point → ℝ → Prop) (hΦ : Propag J S₂ Φ) :
    ∀ (N : ℕ) (f : Set Point) (pn : ℕ) (tn : ℝ) (pf : ℕ) (tf : ℝ),
      (beyond (F₂plus J S₂) (θ * ρ) (sidePt (chainModel J.whole).W pf tf)).ncard ≤ N →
      f ∈ F₂plus J S₂ → SideAttach (chainModel J.whole).W f pn tn →
      SideAttach (chainModel J.whole).W f pf tf →
      sidePt (chainModel J.whole).W pn tn ≠ sidePt (chainModel J.whole).W pf tf →
      SideOf (chainModel J.whole) ρ f G →
      0 < θ * ρ * ((sidePt (chainModel J.whole).W pn tn).1 -
        (sidePt (chainModel J.whole).W pf tf).1) →
      ((∃ c ∈ S₂, f ⊆ c ∧ SideOf (chainModel J.right) ρ c V) ∨
        sidePt (chainModel J.whole).W pf tf = J.shared) →
      0 < off (chainModel J.whole).W.n ((6 + tpos J.whole J.m₁ : ℕ) : ℝ) (pn + tn) →
      off (chainModel J.whole).W.n ((6 + tpos J.whole J.m₁ : ℕ) : ℝ) (pn + tn) <
        ((rL1 J + rL2 J : ℕ) : ℝ) →
      (tf = 0 → dOf (chainModel J.whole).W.n (6 + tpos J.whole J.m₁) pf < rL1 J + rL2 J →
        dOf (chainModel J.whole).W.n (6 + tpos J.whole J.m₁) pf ≠ rL1 J) →
      Φ f (off (chainModel J.whole).W.n ((6 + tpos J.whole J.m₁ : ℕ) : ℝ) (pn + tn)) →
      ChainEnd J S₂ ρ θ G V Φ := by
  have hC := corr_right0 J hP hS₂.2.1 hS₂.1
  have hM := hC.hM
  have hFs : F₂plus J S₂ ⊆ (chainModel J.whole).Adm := hC.hF
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro f pn tn pf tf hN hf hfA hfF hNF hS hori htrack hn0 hnL hsplit hΦf
  set W := (chainModel J.whole).W with hWdef
  set g := 6 + tpos J.whole J.m₁ with hgdef
  set L := rL1 J + rL2 J with hLdef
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
  have hsec' : tf = 0 → d' ≠ 0 ∧ d' ≠ rL1 J := by
    intro htf
    refine ⟨fun h => ?_, hsplit htf hd'⟩
    subst htf
    rw [h] at hin1
    simp at hin1
  obtain ⟨c, hc, hfc, hVs⟩ := htrack.resolve_right fun hsh =>
    off_shared_out J hP hS₂.2.1 hS₂.1 hfF.1 hfF.2.1 hfF.2.2.1 hsh hin
  rcases local_step J hP hT2 hS₂ hF hd' hfF.2.1 hfF.2.2.1 hsec' hf hc hfc hfF hρ hG hV hS hVs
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
    have hlt : (beyond (F₂plus J S₂) (θ * ρ) Bp).ncard <
        (beyond (F₂plus J S₂) (θ * ρ) Pf).ncard := by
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
    have hsplit' : tb = 0 → dOf W.n g pb < L → dOf W.n g pb ≠ rL1 J := by
      intro htb hlt'
      subst htb
      obtain ⟨hpb, -⟩ := hC.decomp hB.1 hB.2.1 hB.2.2.1
      have hB2 := hB
      rw [← hpb] at hB2
      have hne2 : sidePt W ((g + d') % W.n) 0 ≠ sidePt W ((g + dOf W.n g pb) % W.n) 0 := by
        rw [hpb]; exact Ne.symm hBne
      exact far_ne_split J hP hT2 hS₂.2.1 hS₂.1 hd' hlt' le_rfl zero_lt_one hf' hA' hB2 hne2
    exact ih _ (lt_of_lt_of_le hlt hN) f' ((g + d') % W.n) 0 pb tb le_rfl hf' hA' hB
      (Ne.symm hBne) hS' hori' (Or.inl ⟨c', hc', hfc', hVs'⟩) hin.1 hin.2 hsplit' hΦ'
  · -- the partner ends at the shared vertex
    have hBout := off_shared_out J hP hS₂.2.1 hS₂.1 hB.1 hB.2.1 hB.2.2.1
      (hsh pb tb hB hBne)
    exact ⟨f', hf', (g + d') % W.n, 0, pb, tb, hA', hB, Ne.symm hBne, hS', hori',
      Or.inr (hsh pb tb hB hBne), hin.1, hin.2, hBout, hΦ'⟩

/-! ## The two invariants -/

/-- **The forward invariant**: chords of `F₂⁺` (other than `f`) with an attachment beyond `lo`
and one inside the right stretch have the latter before `o`. -/
def PhiI (S₂ : Set (Set Point)) (lo : ℝ) (f : Set Point) (o : ℝ) : Prop :=
  ∀ e ∈ F₂plus J S₂, e ≠ f → ∀ (pw : ℕ) (tw : ℝ) (pb : ℕ) (tb : ℝ),
    SideAttach (chainModel J.whole).W e pw tw → SideAttach (chainModel J.whole).W e pb tb →
    sidePt (chainModel J.whole).W pw tw ≠ sidePt (chainModel J.whole).W pb tb →
    lo < off (chainModel J.whole).W.n ((6 + tpos J.whole J.m₁ : ℕ) : ℝ) (pw + tw) →
    off (chainModel J.whole).W.n ((6 + tpos J.whole J.m₁ : ℕ) : ℝ) (pb + tb) <
      ((rL1 J + rL2 J : ℕ) : ℝ) →
    off (chainModel J.whole).W.n ((6 + tpos J.whole J.m₁ : ℕ) : ℝ) (pb + tb) < o

/-- **The backward invariant**: chords of `F₂⁺` (other than `f`) with an attachment in the `C₁`
part and one inside the right stretch before `o` have the latter before `oA` (weakly). -/
def PhiK (S₂ : Set (Set Point)) (oA : ℝ) (f : Set Point) (o : ℝ) : Prop :=
  ∀ e ∈ F₂plus J S₂, e ≠ f → ∀ (pw : ℕ) (tw : ℝ) (pb : ℕ) (tb : ℝ),
    SideAttach (chainModel J.whole).W e pw tw → SideAttach (chainModel J.whole).W e pb tb →
    sidePt (chainModel J.whole).W pw tw ≠ sidePt (chainModel J.whole).W pb tb →
    ((rL1 J + rL2 J : ℕ) : ℝ) <
      off (chainModel J.whole).W.n ((6 + tpos J.whole J.m₁ : ℕ) : ℝ) (pw + tw) →
    off (chainModel J.whole).W.n ((6 + tpos J.whole J.m₁ : ℕ) : ℝ) (pb + tb) <
      ((rL1 J + rL2 J : ℕ) : ℝ) →
    off (chainModel J.whole).W.n ((6 + tpos J.whole J.m₁ : ℕ) : ℝ) (pb + tb) ≤ o →
    off (chainModel J.whole).W.n ((6 + tpos J.whole J.m₁ : ℕ) : ℝ) (pb + tb) ≤ oA

/-- The facts at a tie step: a chord with an attachment in the `C₁` part is not the chord `f`
arriving at the tie, is not attached at the tie unless it is `f'`, and the two attachments of
`f` have distinct offsets. -/
theorem tie_step_facts (hP : J.P.Simple) {Q : Polygon}
    {S₂ : Set (Set Point)} (hS₂ : (chainModel J.right).ChordFamily Q S₂)
    {f f' : Set Point} {pn : ℕ} {tn : ℝ} {pf : ℕ} (hf : f ∈ F₂plus J S₂)
    (hf' : f' ∈ F₂plus J S₂) (hne : f' ≠ f) (hfA : SideAttach (chainModel J.whole).W f pn tn)
    (hfF : SideAttach (chainModel J.whole).W f pf 0)
    (hNF : sidePt (chainModel J.whole).W pn tn ≠ sidePt (chainModel J.whole).W pf 0)
    (hA' : SideAttach (chainModel J.whole).W f' pf 0)
    (hnL : off (chainModel J.whole).W.n ((6 + tpos J.whole J.m₁ : ℕ) : ℝ) (pn + tn) <
      ((rL1 J + rL2 J : ℕ) : ℝ))
    (hfL : off (chainModel J.whole).W.n ((6 + tpos J.whole J.m₁ : ℕ) : ℝ) (pf + 0) <
      ((rL1 J + rL2 J : ℕ) : ℝ))
    {e : Set Point} (he : e ∈ F₂plus J S₂) (hne' : e ≠ f') {pw : ℕ} {tw : ℝ} {pb : ℕ} {tb : ℝ}
    (hW : SideAttach (chainModel J.whole).W e pw tw)
    (hB : SideAttach (chainModel J.whole).W e pb tb)
    (hoW : ((rL1 J + rL2 J : ℕ) : ℝ) <
      off (chainModel J.whole).W.n ((6 + tpos J.whole J.m₁ : ℕ) : ℝ) (pw + tw)) :
    e ≠ f ∧
      off (chainModel J.whole).W.n ((6 + tpos J.whole J.m₁ : ℕ) : ℝ) (pb + tb) ≠
        off (chainModel J.whole).W.n ((6 + tpos J.whole J.m₁ : ℕ) : ℝ) (pf + 0) ∧
      off (chainModel J.whole).W.n ((6 + tpos J.whole J.m₁ : ℕ) : ℝ) (pn + tn) ≠
        off (chainModel J.whole).W.n ((6 + tpos J.whole J.m₁ : ℕ) : ℝ) (pf + 0) := by
  have hC := corr_right0 J hP hS₂.2.1 hS₂.1
  have hM := hC.hM
  have hFs : F₂plus J S₂ ⊆ (chainModel J.whole).Adm := hC.hF
  have hg0 : (0 : ℝ) ≤ ((6 + tpos J.whole J.m₁ : ℕ) : ℝ) := Nat.cast_nonneg _
  have hgn : ((6 + tpos J.whole J.m₁ : ℕ) : ℝ) < (chainModel J.whole).W.n := by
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
theorem propag_I (hP : J.P.Simple) {Q : Polygon}
    {S₂ : Set (Set Point)} (hS₂ : (chainModel J.right).ChordFamily Q S₂)
    (hF : (chainModel J.whole).ChordFamily Q (F₂plus J S₂)) {lo : ℝ}
    (hlo : ((rL1 J + rL2 J : ℕ) : ℝ) ≤ lo) : Propag J S₂ (PhiI J S₂ lo) := by
  intro f f' pn tn pf pb tb hf hf' hne hfA hfF hNF hA' hB hBne hn0 hnL hf0 hfL hΦ e he hne'
    pw tw pb' tb' hW hB' hWB hoW hoB
  have hC := corr_right0 J hP hS₂.2.1 hS₂.1
  have hg0 : (0 : ℝ) ≤ ((6 + tpos J.whole J.m₁ : ℕ) : ℝ) := Nat.cast_nonneg _
  have hgn : ((6 + tpos J.whole J.m₁ : ℕ) : ℝ) < (chainModel J.whole).W.n := by
    exact_mod_cast hC.hg
  obtain ⟨hef, hBF, hNFo⟩ := tie_step_facts J hP hS₂ hf hf' hne hfA hfF hNF hA' hnL hfL he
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
theorem propag_K (hP : J.P.Simple) {Q : Polygon}
    {S₂ : Set (Set Point)} (hS₂ : (chainModel J.right).ChordFamily Q S₂)
    (hF : (chainModel J.whole).ChordFamily Q (F₂plus J S₂)) (oA : ℝ) :
    Propag J S₂ (PhiK J S₂ oA) := by
  intro f f' pn tn pf pb tb hf hf' hne hfA hfF hNF hA' hB hBne hn0 hnL hf0 hfL hΦ e he hne'
    pw tw pb' tb' hW hB' hWB hoW hoB hle
  have hC := corr_right0 J hP hS₂.2.1 hS₂.1
  have hg0 : (0 : ℝ) ≤ ((6 + tpos J.whole J.m₁ : ℕ) : ℝ) := Nat.cast_nonneg _
  have hgn : ((6 + tpos J.whole J.m₁ : ℕ) : ℝ) < (chainModel J.whole).W.n := by
    exact_mod_cast hC.hg
  obtain ⟨hef, hBF, hNFo⟩ := tie_step_facts J hP hS₂ hf hf' hne hfA hfF hNF hA' hnL hfL he
    hne' hW hB' hoW
  have hlt := lt_of_le_of_ne hle hBF
  rcases lt_or_gt_of_ne hNFo with h | h
  · by_cases hb : off (chainModel J.whole).W.n ((6 + tpos J.whole J.m₁ : ℕ) : ℝ) (pb' + tb') ≤
        off (chainModel J.whole).W.n ((6 + tpos J.whole J.m₁ : ℕ) : ℝ) (pn + tn)
    · exact hΦ e he hef pw tw pb' tb' hW hB' hWB hoW hoB hb
    · push Not at hb
      exfalso
      have := no_cross_off hC.hM hC.hF hF.1 hf he (Ne.symm hef) hfA hfF hNF hB' hW hg0 hgn h
        hb hlt
      linarith [this.2]
  · exact hΦ e he hef pw tw pb' tb' hW hB' hWB hoW hoB (by linarith)

/-! ## The ends of a chain -/

/-- **The backward end** of a chain (orientation `-1`) lies in the `C₁` part before every
non-cut position facing `G` there. -/
theorem back_end (hP : J.P.Simple) {Q : Polygon}
    {S₂ : Set (Set Point)} (hS₂ : (chainModel J.right).ChordFamily Q S₂) {ρ : ℝ}
    (hρ : ρ = 1 ∨ ρ = -1) {G : Set Point} (hG : G ∈ (chainModel J.whole).regions (F₂plus J S₂))
    {h : Set Point} (hh : h ∈ F₂plus J S₂) {ph pz : ℕ} {th tz : ℝ}
    (hPa : SideAttach (chainModel J.whole).W h ph th)
    (hZa : SideAttach (chainModel J.whole).W h pz tz)
    (hne : sidePt (chainModel J.whole).W ph th ≠ sidePt (chainModel J.whole).W pz tz)
    (hS : SideOf (chainModel J.whole) ρ h G)
    (hori : 0 < -1 * ρ * ((sidePt (chainModel J.whole).W ph th).1 -
      (sidePt (chainModel J.whole).W pz tz).1))
    (hPL : off (chainModel J.whole).W.n ((6 + tpos J.whole J.m₁ : ℕ) : ℝ) (ph + th) <
      ((rL1 J + rL2 J : ℕ) : ℝ))
    (hZout : ¬ (0 < off (chainModel J.whole).W.n ((6 + tpos J.whole J.m₁ : ℕ) : ℝ) (pz + tz) ∧
      off (chainModel J.whole).W.n ((6 + tpos J.whole J.m₁ : ℕ) : ℝ) (pz + tz) <
        ((rL1 J + rL2 J : ℕ) : ℝ)))
    {p₀ : ℕ} {t₀ : ℝ} (hp₀ : p₀ < (chainModel J.whole).W.n) (ht₀ : t₀ ∈ Ioo (0 : ℝ) 1)
    (hnc₀ : ¬ (chainModel J.whole).IsCut (F₂plus J S₂) (p₀ + t₀))
    (hfG₀ : (chainModel J.whole).Faces p₀ t₀ G)
    (ho₀ : ((rL1 J + rL2 J : ℕ) : ℝ) <
      off (chainModel J.whole).W.n ((6 + tpos J.whole J.m₁ : ℕ) : ℝ) (p₀ + t₀)) :
    ((rL1 J + rL2 J : ℕ) : ℝ) ≤
        off (chainModel J.whole).W.n ((6 + tpos J.whole J.m₁ : ℕ) : ℝ) (pz + tz) ∧
      off (chainModel J.whole).W.n ((6 + tpos J.whole J.m₁ : ℕ) : ℝ) (pz + tz) <
        off (chainModel J.whole).W.n ((6 + tpos J.whole J.m₁ : ℕ) : ℝ) (p₀ + t₀) := by
  have hC := corr_right0 J hP hS₂.2.1 hS₂.1
  have hg0 : (0 : ℝ) ≤ ((6 + tpos J.whole J.m₁ : ℕ) : ℝ) := Nat.cast_nonneg _
  have hgn : ((6 + tpos J.whole J.m₁ : ℕ) : ℝ) < (chainModel J.whole).W.n := by
    exact_mod_cast hC.hg
  have hsa := (side_arc hC.hM hC.hF hh hPa hZa hne hρ hG hS hori hp₀ ht₀ hfG₀).2 rfl
  obtain ⟨kP0, kP1⟩ := Corr.key_mem hPa.1 hPa.2.1 hPa.2.2.1
  obtain ⟨kZ0, kZ1⟩ := Corr.key_mem hZa.1 hZa.2.1 hZa.2.2.1
  obtain ⟨kx0, kx1⟩ := Corr.key_mem hp₀ ht₀.1.le ht₀.2
  have hZ0 := off_nonneg kZ0 hgn
  have hP0 := off_nonneg kP0 hgn
  have hLZ : ((rL1 J + rL2 J : ℕ) : ℝ) ≤
      off (chainModel J.whole).W.n ((6 + tpos J.whole J.m₁ : ℕ) : ℝ) (pz + tz) := by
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
  have hPZ : off (chainModel J.whole).W.n ((6 + tpos J.whole J.m₁ : ℕ) : ℝ) (ph + th) <
      off (chainModel J.whole).W.n ((6 + tpos J.whole J.m₁ : ℕ) : ℝ) (pz + tz) := by linarith
  have hle : off (chainModel J.whole).W.n ((6 + tpos J.whole J.m₁ : ℕ) : ℝ) (pz + tz) ≤
      off (chainModel J.whole).W.n ((6 + tpos J.whole J.m₁ : ℕ) : ℝ) (p₀ + t₀) := by
    by_contra hc
    push Not at hc
    exact hsa ((sideInArc_iff_off hg0 hgn kP0 kP1 kZ0 kZ1 kx0 kx1 hPZ).2 ⟨by linarith, hc⟩)
  rcases hle.lt_or_eq with hq | hq
  · exact hq
  · exact absurd ⟨h, hh, pz, tz, hZa, (off_inj hg0 hgn kZ0 kZ1 kx0 kx1 hq).symm⟩ hnc₀

/-- **The forward end** of a chain (orientation `1`) is the shared vertex copy at offset `0`, or
lies in the `C₁` part after every non-cut position facing `G` there. -/
theorem fwd_end (hP : J.P.Simple) {Q : Polygon}
    {S₂ : Set (Set Point)} (hS₂ : (chainModel J.right).ChordFamily Q S₂) {ρ : ℝ}
    (hρ : ρ = 1 ∨ ρ = -1) {G : Set Point} (hG : G ∈ (chainModel J.whole).regions (F₂plus J S₂))
    {h : Set Point} (hh : h ∈ F₂plus J S₂) {ph pz : ℕ} {th tz : ℝ}
    (hPa : SideAttach (chainModel J.whole).W h ph th)
    (hZa : SideAttach (chainModel J.whole).W h pz tz)
    (hne : sidePt (chainModel J.whole).W ph th ≠ sidePt (chainModel J.whole).W pz tz)
    (hS : SideOf (chainModel J.whole) ρ h G)
    (hori : 0 < 1 * ρ * ((sidePt (chainModel J.whole).W ph th).1 -
      (sidePt (chainModel J.whole).W pz tz).1))
    (hPL : off (chainModel J.whole).W.n ((6 + tpos J.whole J.m₁ : ℕ) : ℝ) (ph + th) <
      ((rL1 J + rL2 J : ℕ) : ℝ))
    (hZout : ¬ (0 < off (chainModel J.whole).W.n ((6 + tpos J.whole J.m₁ : ℕ) : ℝ) (pz + tz) ∧
      off (chainModel J.whole).W.n ((6 + tpos J.whole J.m₁ : ℕ) : ℝ) (pz + tz) <
        ((rL1 J + rL2 J : ℕ) : ℝ)))
    {p₀ : ℕ} {t₀ : ℝ} (hp₀ : p₀ < (chainModel J.whole).W.n) (ht₀ : t₀ ∈ Ioo (0 : ℝ) 1)
    (hnc₀ : ¬ (chainModel J.whole).IsCut (F₂plus J S₂) (p₀ + t₀))
    (hfG₀ : (chainModel J.whole).Faces p₀ t₀ G)
    (_ho₀ : ((rL1 J + rL2 J : ℕ) : ℝ) <
      off (chainModel J.whole).W.n ((6 + tpos J.whole J.m₁ : ℕ) : ℝ) (p₀ + t₀)) :
    off (chainModel J.whole).W.n ((6 + tpos J.whole J.m₁ : ℕ) : ℝ) (pz + tz) = 0 ∨
      (((rL1 J + rL2 J : ℕ) : ℝ) ≤
          off (chainModel J.whole).W.n ((6 + tpos J.whole J.m₁ : ℕ) : ℝ) (pz + tz) ∧
        off (chainModel J.whole).W.n ((6 + tpos J.whole J.m₁ : ℕ) : ℝ) (p₀ + t₀) <
          off (chainModel J.whole).W.n ((6 + tpos J.whole J.m₁ : ℕ) : ℝ) (pz + tz)) := by
  have hC := corr_right0 J hP hS₂.2.1 hS₂.1
  have hg0 : (0 : ℝ) ≤ ((6 + tpos J.whole J.m₁ : ℕ) : ℝ) := Nat.cast_nonneg _
  have hgn : ((6 + tpos J.whole J.m₁ : ℕ) : ℝ) < (chainModel J.whole).W.n := by
    exact_mod_cast hC.hg
  have hsa := (side_arc hC.hM hC.hF hh hPa hZa hne hρ hG hS hori hp₀ ht₀ hfG₀).1 rfl
  obtain ⟨kP0, kP1⟩ := Corr.key_mem hPa.1 hPa.2.1 hPa.2.2.1
  obtain ⟨kZ0, kZ1⟩ := Corr.key_mem hZa.1 hZa.2.1 hZa.2.2.1
  obtain ⟨kx0, kx1⟩ := Corr.key_mem hp₀ ht₀.1.le ht₀.2
  have hZ0 := off_nonneg kZ0 hgn
  rcases hZ0.lt_or_eq with hpos | hzero
  · right
    have hLZ : ((rL1 J + rL2 J : ℕ) : ℝ) ≤
        off (chainModel J.whole).W.n ((6 + tpos J.whole J.m₁ : ℕ) : ℝ) (pz + tz) := by
      by_contra hlt
      push Not at hlt
      exact hZout ⟨hpos, hlt⟩
    refine ⟨hLZ, ?_⟩
    have hPZ : off (chainModel J.whole).W.n ((6 + tpos J.whole J.m₁ : ℕ) : ℝ) (ph + th) <
        off (chainModel J.whole).W.n ((6 + tpos J.whole J.m₁ : ℕ) : ℝ) (pz + tz) := by linarith
    have hle : off (chainModel J.whole).W.n ((6 + tpos J.whole J.m₁ : ℕ) : ℝ) (p₀ + t₀) ≤
        off (chainModel J.whole).W.n ((6 + tpos J.whole J.m₁ : ℕ) : ℝ) (pz + tz) := by
      by_contra hc
      push Not at hc
      exact hsa ((sideInArc_rev_iff_off hg0 hgn kP0 kP1 kZ0 kZ1 kx0 kx1 hPZ).2 (Or.inr hc))
    rcases hle.lt_or_eq with hq | hq
    · exact hq
    · exact absurd ⟨h, hh, pz, tz, hZa, off_inj hg0 hgn kx0 kx1 kZ0 kZ1 hq⟩ hnc₀
  · exact Or.inl hzero.symm

/-- **The conclusion of the bracket lemma** for a non-cut position with offset `o₀` in the `C₁`
part facing a region without a label: a chord `h` of `F₂⁺` (in a chord of `S₂` with `V` on the
side of the region, or ending at the shared vertex) is attached at a key `Z` after `o₀` (or at
offset `0`), and no chord of `F₂⁺` with an attachment inside the right stretch (not at offset
`0`) has an attachment between `o₀` and `Z`. -/
def BracketConcl (S₂ : Set (Set Point)) (ρ : ℝ) (V : Set Point) (o₀ : ℝ) : Prop :=
  ∃ h ∈ F₂plus J S₂, ∃ (pz : ℕ) (tz : ℝ), SideAttach (chainModel J.whole).W h pz tz ∧
    ((∃ c ∈ S₂, h ⊆ c ∧ SideOf (chainModel J.right) ρ c V) ∨
      sidePt (chainModel J.whole).W pz tz = J.shared) ∧
    (off (chainModel J.whole).W.n ((6 + tpos J.whole J.m₁ : ℕ) : ℝ) (pz + tz) = 0 ∨
      (((rL1 J + rL2 J : ℕ) : ℝ) ≤
          off (chainModel J.whole).W.n ((6 + tpos J.whole J.m₁ : ℕ) : ℝ) (pz + tz) ∧
        o₀ < off (chainModel J.whole).W.n ((6 + tpos J.whole J.m₁ : ℕ) : ℝ) (pz + tz))) ∧
    ∀ e ∈ F₂plus J S₂, ∀ (pw : ℕ) (tw : ℝ) (pb : ℕ) (tb : ℝ),
      SideAttach (chainModel J.whole).W e pw tw → SideAttach (chainModel J.whole).W e pb tb →
      sidePt (chainModel J.whole).W pw tw ≠ sidePt (chainModel J.whole).W pb tb →
      o₀ < off (chainModel J.whole).W.n ((6 + tpos J.whole J.m₁ : ℕ) : ℝ) (pw + tw) →
      (off (chainModel J.whole).W.n ((6 + tpos J.whole J.m₁ : ℕ) : ℝ) (pz + tz) = 0 ∨
        off (chainModel J.whole).W.n ((6 + tpos J.whole J.m₁ : ℕ) : ℝ) (pw + tw) <
          off (chainModel J.whole).W.n ((6 + tpos J.whole J.m₁ : ℕ) : ℝ) (pz + tz)) →
      off (chainModel J.whole).W.n ((6 + tpos J.whole J.m₁ : ℕ) : ℝ) (pb + tb) <
        ((rL1 J + rL2 J : ℕ) : ℝ) →
      off (chainModel J.whole).W.n ((6 + tpos J.whole J.m₁ : ℕ) : ℝ) (pb + tb) ≠ 0 → False

/-- **The bracket lemma, from a tie.**  Let `fb`, `ff` be the two chords of `F₂⁺` of a tie at a
position `A` inside the right stretch, with the region `G` (without a label) on their side `ρ`,
`fb` oriented by `-1` and `ff` by `1`, each contained in a chord of `S₂` with `V` on its side `ρ`
(or ending at the shared vertex).  Then for every non-cut position of the `C₁` part facing `G`,
the conclusion `BracketConcl` holds. -/
theorem bracket_core (hP : J.P.Simple) (hT2 : TopStrict J.right) {Q : Polygon}
    {S₂ : Set (Set Point)} (hS₂ : (chainModel J.right).ChordFamily Q S₂)
    (hF : (chainModel J.whole).ChordFamily Q (F₂plus J S₂)) {ρ : ℝ} (hρ : ρ = 1 ∨ ρ = -1)
    {G V : Set Point} (hG : G ∈ (chainModel J.whole).regions (F₂plus J S₂))
    (hV : V ∈ (chainModel J.right).regions S₂) (hU : ∀ V', ¬ RLabel J S₂ G V')
    {fb ff : Set Point} (hfb : fb ∈ F₂plus J S₂) (hff : ff ∈ F₂plus J S₂) (hbf : fb ≠ ff)
    {pa : ℕ}
    (hA0 : 0 < off (chainModel J.whole).W.n ((6 + tpos J.whole J.m₁ : ℕ) : ℝ) (pa + 0))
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
    (hbT : (∃ c ∈ S₂, fb ⊆ c ∧ SideOf (chainModel J.right) ρ c V) ∨
      sidePt (chainModel J.whole).W pbb tbb = J.shared)
    (hfT : (∃ c ∈ S₂, ff ⊆ c ∧ SideOf (chainModel J.right) ρ c V) ∨
      sidePt (chainModel J.whole).W pff tff = J.shared)
    (hbsplit : tbb = 0 → dOf (chainModel J.whole).W.n (6 + tpos J.whole J.m₁) pbb <
      rL1 J + rL2 J → dOf (chainModel J.whole).W.n (6 + tpos J.whole J.m₁) pbb ≠ rL1 J)
    (hfsplit : tff = 0 → dOf (chainModel J.whole).W.n (6 + tpos J.whole J.m₁) pff <
      rL1 J + rL2 J → dOf (chainModel J.whole).W.n (6 + tpos J.whole J.m₁) pff ≠ rL1 J)
    {p₀ : ℕ} {t₀ : ℝ} (hp₀ : p₀ < (chainModel J.whole).W.n) (ht₀ : t₀ ∈ Ioo (0 : ℝ) 1)
    (hnc₀ : ¬ (chainModel J.whole).IsCut (F₂plus J S₂) (p₀ + t₀))
    (hfG₀ : (chainModel J.whole).Faces p₀ t₀ G)
    (ho₀ : ((rL1 J + rL2 J : ℕ) : ℝ) <
      off (chainModel J.whole).W.n ((6 + tpos J.whole J.m₁ : ℕ) : ℝ) (p₀ + t₀)) :
    BracketConcl J S₂ ρ V
      (off (chainModel J.whole).W.n ((6 + tpos J.whole J.m₁ : ℕ) : ℝ) (p₀ + t₀)) := by
  have hC := corr_right0 J hP hS₂.2.1 hS₂.1
  have hM := hC.hM
  have hFs : F₂plus J S₂ ⊆ (chainModel J.whole).Adm := hC.hF
  have hg0 : (0 : ℝ) ≤ ((6 + tpos J.whole J.m₁ : ℕ) : ℝ) := Nat.cast_nonneg _
  have hgn : ((6 + tpos J.whole J.m₁ : ℕ) : ℝ) < (chainModel J.whole).W.n := by
    exact_mod_cast hC.hg
  set o := off (chainModel J.whole).W.n ((6 + tpos J.whole J.m₁ : ℕ) : ℝ) with hodef
  set L : ℝ := ((rL1 J + rL2 J : ℕ) : ℝ) with hLdef
  set o₀ := o (p₀ + t₀) with ho₀def
  set oA := o (pa + 0) with hoAdef
  -- the backward run
  obtain ⟨hb, hhb, pP, tP, pZ, tZ, hPa, hZa, hPZ, hSb, horib, -, hP0, hPL, hZout, hΦb⟩ :=
    chain_gen J hP hT2 hS₂ hF hρ (Or.inr rfl) hG hV hU (PhiK J S₂ oA)
      (propag_K J hP hS₂ hF oA) _ fb pa 0 pbb tbb le_rfl hfb hbA hbB hbne hbS hbo hbT hA0
      hAL hbsplit (fun _ _ _ _ _ _ _ _ _ _ _ _ hle => hle)
  obtain ⟨hLZb, hZb0⟩ := back_end J hP hS₂ hρ hG hhb hPa hZa hPZ hSb horib hPL hZout hp₀ ht₀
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
      have := back_end J hP hS₂ hρ hG hfb hbA hbB hbne hbS hbo hAL hout hp₀ ht₀ hnc₀ hfG₀ ho₀
      linarith [this.2]
  -- the base of the forward run
  have hbase : PhiI J S₂ o₀ ff oA := by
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
    chain_gen J hP hT2 hS₂ hF hρ (Or.inl rfl) hG hV hU (PhiI J S₂ o₀)
      (propag_I J hP hS₂ hF ho₀.le) _ ff pa 0 pff tff le_rfl hff hfA hfF hfne hfS hfo hfT hA0
      hAL hfsplit hbase
  have hfe := fwd_end J hP hS₂ hρ hG hhf hQa hZa' hQZ hSf horif hQL hZout' hp₀ ht₀ hnc₀ hfG₀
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

/-- **The bracket lemma.**  Let `G` be a region of `F₂⁺` without a label, on the side `ρ` of a
chord `e ⊆ c ∈ S₂` of `F₂⁺` attached at a position of the right stretch (not the base or the
split vertex), with `V` on the side `ρ` of `c`.  Then for every non-cut position of the `C₁` part
facing `G`, the next chord of `F₂⁺` with an attachment in the right stretch is a chord in a
chord of `S₂` with `V` on the side of `G` (or ends at the shared vertex) — `BracketConcl`. -/
theorem bracket (hP : J.P.Simple) (hT2 : TopStrict J.right) {Q : Polygon}
    {S₂ : Set (Set Point)} (hS₂ : (chainModel J.right).ChordFamily Q S₂)
    (hF : (chainModel J.whole).ChordFamily Q (F₂plus J S₂)) {ρ : ℝ} (hρ : ρ = 1 ∨ ρ = -1)
    {G V : Set Point} (hG : G ∈ (chainModel J.whole).regions (F₂plus J S₂))
    (hV : V ∈ (chainModel J.right).regions S₂) (hU : ∀ V', ¬ RLabel J S₂ G V')
    {e c : Set Point} (he : e ∈ F₂plus J S₂) (hc : c ∈ S₂) (hec : e ⊆ c) {d : ℕ}
    (hd : d < rL1 J + rL2 J) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1)
    (hsec : t = 0 → d ≠ 0 ∧ d ≠ rL1 J)
    (heA : SideAttach (chainModel J.whole).W e
      ((6 + tpos J.whole J.m₁ + d) % (chainModel J.whole).W.n) t)
    (hGs : SideOf (chainModel J.whole) ρ e G) (hVs : SideOf (chainModel J.right) ρ c V)
    {p₀ : ℕ} {t₀ : ℝ} (hp₀ : p₀ < (chainModel J.whole).W.n) (ht₀ : t₀ ∈ Ioo (0 : ℝ) 1)
    (hnc₀ : ¬ (chainModel J.whole).IsCut (F₂plus J S₂) (p₀ + t₀))
    (hfG₀ : (chainModel J.whole).Faces p₀ t₀ G)
    (ho₀ : ((rL1 J + rL2 J : ℕ) : ℝ) <
      off (chainModel J.whole).W.n ((6 + tpos J.whole J.m₁ : ℕ) : ℝ) (p₀ + t₀)) :
    BracketConcl J S₂ ρ V
      (off (chainModel J.whole).W.n ((6 + tpos J.whole J.m₁ : ℕ) : ℝ) (p₀ + t₀)) := by
  have hC := corr_right0 J hP hS₂.2.1 hS₂.1
  have hM := hC.hM
  have hFs : F₂plus J S₂ ⊆ (chainModel J.whole).Adm := hC.hF
  rcases local_step J hP hT2 hS₂ hF hd ht0 ht1 hsec he hc hec heA hρ hG hV hGs hVs with
    hRL | ⟨rfl, f', hf', hne, hA', hS', hpart⟩
  · exact absurd hRL (hU V)
  have hd0 : d ≠ 0 := (hsec rfl).1
  set W := (chainModel J.whole).W with hWdef
  set g := 6 + tpos J.whole J.m₁ with hgdef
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
  have hAL : off W.n (g : ℝ) ((A : ℝ) + 0) < ((rL1 J + rL2 J : ℕ) : ℝ) := by
    rw [hoA]
    have : (d : ℝ) + 1 ≤ ((rL1 J + rL2 J : ℕ) : ℝ) := by exact_mod_cast hd
    linarith
  have hsplit : ∀ {f : Set Point} {q : ℕ} {s : ℝ}, f ∈ F₂plus J S₂ → SideAttach W f A 0 →
      SideAttach W f q s → sidePt W q s ≠ sidePt W A 0 →
      s = 0 → dOf W.n g q < rL1 J + rL2 J → dOf W.n g q ≠ rL1 J := by
    intro f q s hf hfA hfQ hne2 hs hlt
    subst hs
    obtain ⟨hq, -⟩ := hC.decomp hfQ.1 hfQ.2.1 hfQ.2.2.1
    have hfQ2 := hfQ
    rw [← hq] at hfQ2
    have hne3 : sidePt W A 0 ≠ sidePt W ((g + dOf W.n g q) % W.n) 0 := by
      rw [hq]; exact Ne.symm hne2
    exact far_ne_split J hP hT2 hS₂.2.1 hS₂.1 hd hlt le_rfl zero_lt_one hf hfA hfQ2 hne3
  have hTf' : (∃ c ∈ S₂, f' ⊆ c ∧ SideOf (chainModel J.right) ρ c V) ∨
      sidePt W pb' tb' = J.shared := by
    rcases hpart with h | h
    · exact Or.inl h
    · exact Or.inr (h pb' tb' hB' hBne')
  rcases hθ with rfl | rfl
  · exact bracket_core J hP hT2 hS₂ hF hρ hG hV hU hf' he hne hA0 hAL hA' heA hB' hB
      (Ne.symm hBne') (Ne.symm hBne) hS' hGs (by linarith) hori hTf'
      (Or.inl ⟨c, hc, hec, hVs⟩) (hsplit hf' hA' hB' hBne') (hsplit he heA hB hBne) hp₀ ht₀
      hnc₀ hfG₀ ho₀
  · exact bracket_core J hP hT2 hS₂ hF hρ hG hV hU he hf' (Ne.symm hne) hA0 hAL heA hA' hB hB'
      (Ne.symm hBne) (Ne.symm hBne') hGs hS' hori (by linarith)
      (Or.inl ⟨c, hc, hec, hVs⟩) hTf' (hsplit he heA hB hBne) (hsplit hf' hA' hB' hBne') hp₀ ht₀
      hnc₀ hfG₀ ho₀

end ChainWalk

end Sweep

end

end Chazelle.Core
