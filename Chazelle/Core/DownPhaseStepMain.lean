module

public import Chazelle.Core.DownPhaseStepLocal
public import Chazelle.Core.DownPhaseExtractMain
public import Chazelle.Core.SpecPhases

/-!
# Down step, part 2: one level of the down phase, as a math theorem

For a nonempty interior chord family `S` of a simple polygon `Q` with degree `≤ d₀`, and, for every
region `R` of `S`, a chord gap `g R` and a chord family `F R` of the chain model of the host chain
`C_R = hostChain Q S R (g R)` with degree `≤ D` and `γ`-semigranular (what the merge chain of the
region produces), the family after the step,
`stepFam Q S F = S ∪ ⋃ R, kept R (F R)` (the chain chords meeting their region), satisfies
(**`downStep`**):

* (X1) it is a chord family of the interior model;
* (X3) its degree is at most `D + d₀`;
* (X2) it is `γ`-semigranular;
* (X4) its new chords are chords of the `F R`.

Proof: every region `V` of the new family lies in a region `R` of `S`; by independence across
regions (`DownPhaseStepLocal`) its exits and weight are those in `S ∪ kept R (F R)`, which are
bounded by the per-region extraction theorems (`Extract.deg_kept`, `Extract.weight_kept`).

`downStep_level`: the level instance (`d₀ = 4`, `D = D_H`, `γ₁ = 2 γ'_μ + 15`) and
`gamma1_le`: `γ₁ ≤ 2^(⌈βμ⌉ + 12)`.  Design: `docs/design-downphase-nf.md` §4.
-/

namespace Chazelle.Core

namespace DownStep

@[expose] public section

open Set Filter Topology
open Chazelle.Chain (ChordSystem freeIn regionsIn TouchesIn)
open DownHost

/-- **The family after one down step.** -/
def stepFam (Q : Polygon) (S : Set (Set Point)) (F : Set Point → Set (Set Point)) :
    Set (Set Point) :=
  S ∪ ⋃ R ∈ (interiorModel Q).regions S, Extract.kept R (F R)

/-- **The down step** (X1–X4 for all regions at once). -/
theorem downStep {Q : Polygon} {S : Set (Set Point)} (hQ : Q.Simple)
    (hFam : (interiorModel Q).ChordFamily Q S) (hne : S.Nonempty) {d₀ D γ : ℕ}
    (hdeg : (interiorModel Q).DegLe S d₀) (g : Set Point → ℕ) (F : Set Point → Set (Set Point))
    (hg : ∀ R ∈ (interiorModel Q).regions S,
      g R < nk (interiorModel Q) S R ∧ ChordGap (interiorModel Q) S R (g R))
    (hF : ∀ R (hR : R ∈ (interiorModel Q).regions S),
      (chainModel (hostChain Q S R (g R) (Extract.Ctx.three ⟨hQ, hFam, hne, hR⟩))).ChordFamily
        Q (F R) ∧
      (chainModel (hostChain Q S R (g R) (Extract.Ctx.three ⟨hQ, hFam, hne, hR⟩))).DegLe
        (F R) D ∧
      (chainModel (hostChain Q S R (g R) (Extract.Ctx.three ⟨hQ, hFam, hne, hR⟩))).Semigranular
        (F R) γ) :
    (interiorModel Q).ChordFamily Q (stepFam Q S F) ∧
      (interiorModel Q).DegLe (stepFam Q S F) (D + d₀) ∧
      (interiorModel Q).Semigranular (stepFam Q S F) γ ∧
      stepFam Q S F \ S ⊆ ⋃ R ∈ (interiorModel Q).regions S, F R := by
  set I := interiorModel Q with hI
  set T := stepFam Q S F with hT
  have hM : WalkAx I := walkAx_interiorModel hQ
  have hRfin : (I.regions S).Finite :=
    (hM.sys S hFam.2.1 hFam.1).regionsIn_finite hM.preconn hM.nonempty subset_rfl
  -- the kept chords of one region
  have hloc : ∀ R (hR : R ∈ I.regions S), ∀ c ∈ Extract.kept R (F R), c ∈ I.Adm ∧ c ∩ I.D ⊆ R :=
    fun R hR c hc => Extract.kept_local ⟨hQ, hFam, hne, hR⟩ (hg R hR).1 (hg R hR).2
      (hF R hR).1.2.1 hc
  have hmem : ∀ c, c ∈ T → c ∈ S ∨ ∃ R ∈ I.regions S, c ∈ Extract.kept R (F R) := by
    rintro c (hc | hc)
    · exact Or.inl hc
    · obtain ⟨R, hR, hcR⟩ := mem_iUnion₂.1 hc
      exact Or.inr ⟨R, hR, hcR⟩
  have hkT : ∀ R ∈ I.regions S, Extract.kept R (F R) ⊆ T := fun R hR c hc =>
    Or.inr (mem_iUnion₂.2 ⟨R, hR, hc⟩)
  -- (X1)
  have hTfin : T.Finite :=
    hFam.1.union (hRfin.biUnion fun R hR => (hF R hR).1.1.subset fun c hc => hc.1)
  have hTadm : T ⊆ I.Adm := fun c hc => by
    rcases hmem c hc with hcS | ⟨R, hR, hcR⟩
    · exact hFam.2.1 hcS
    · exact (hloc R hR c hcR).1
  have hX1 : I.ChordFamily Q T := by
    refine ⟨hTfin, hTadm, fun c hc => ?_⟩
    rcases hmem c hc with hcS | ⟨R, hR, hcR⟩
    · exact hFam.2.2 c hcS
    · exact (hF R hR).1.2.2 c hcR.1
  -- (X4)
  have hX4 : T \ S ⊆ ⋃ R ∈ I.regions S, F R := by
    rintro c ⟨hc, hcS⟩
    rcases hmem c hc with h | ⟨R, hR, hcR⟩
    · exact absurd h hcS
    · exact mem_iUnion₂.2 ⟨R, hR, hcR.1⟩
  -- the regions of `T`
  have hST : S ⊆ T := subset_union_left
  have key : ∀ V ∈ I.regions T, I.deg T V ≤ D + d₀ ∧ I.weight T V ≤ γ := by
    intro V hV
    obtain ⟨v, hv⟩ := Chazelle.Chain.regionsIn_nonempty hV
    have hVS : V ⊆ freeIn I.D S :=
      (Chazelle.Chain.regionsIn_subset hV).trans (Chazelle.Chain.freeIn_anti I.D hST)
    set R := connectedComponentIn (freeIn I.D S) v with hRdef
    have hR : R ∈ I.regions S := ⟨v, hVS hv, rfl⟩
    have hVR : V ⊆ R :=
      (Chazelle.Chain.regionsIn_isPreconnected hV).subset_connectedComponentIn hv hVS
    set G := S ∪ Extract.kept R (F R) with hG
    have hSG : S ⊆ G := subset_union_left
    have hGT : G ⊆ T := union_subset hST (hkT R hR)
    have hK : OutOther I.D S G T R := by
      intro c hc hcG
      rcases hmem c hc with hcS | ⟨R', hR', hcR'⟩
      · exact absurd (Or.inl hcS) hcG
      · refine ⟨R', hR', fun e => hcG (Or.inr (e ▸ hcR')), (hloc R' hR' c hcR').2⟩
    have hVG : V ∈ I.regions G := region_restrict hSG hGT hR hK hV hVR
    have X : Extract.Ctx Q S R := ⟨hQ, hFam, hne, hR⟩
    obtain ⟨U, hU, hVU⟩ := Extract.exists_chain_region (g := g R) (h3 := Extract.Ctx.three X) X
      hVG hVR
    have hsys := hM.sys T hTadm hTfin
    refine ⟨?_, ?_⟩
    · have hdegTG : I.deg T V = I.deg G V := by
        unfold Model.deg
        rw [exits_restrict hsys hST hGT hR hK hVR]
      rw [hdegTG]
      have h1 : I.deg G V ≤
          (chainModel (hostChain Q S R (g R) (Extract.Ctx.three X))).deg (F R) U + I.deg S R :=
        Extract.deg_kept X (hg R hR).1 (hg R hR).2 (hF R hR).1.2.1 (hF R hR).1.1 hVR hVU
      have h2 := (hF R hR).2.1 U hU
      have h3 := hdeg R hR
      omega
    · rw [weight_restrict hM hTadm hTfin hSG hGT hR hK hV hVR]
      exact (Extract.weight_kept X (hg R hR).1 (hg R hR).2 (hF R hR).1.2.1 (hF R hR).1.1 hU hVR
        hVU).trans ((hF R hR).2.2 U hU)
  exact ⟨hX1, fun V hV => (key V hV).1, fun V hV => (key V hV).2, hX4⟩

/-! ## The level instance -/

/-- The granularity after the merge chain of a region at merge grade `μ`: leaves `γ'_μ`, box
transport `2 γ'_μ`, at most `15` merges with `fuseLoss = 1`. -/
noncomputable def gamma1 (μ : ℕ) : ℕ := 2 * gradeGran μ + 15

/-- **The schedule**: `γ₁ ≤ 2^(⌈βμ⌉ + 12)`, the semigranularity bound (I2) of index `μ`. -/
theorem gamma1_le (μ : ℕ) : gamma1 μ ≤ 2 ^ (Cost.ceilBeta μ + 12) := by
  have h := gradeGran_le_real μ
  have hN : gradeGran μ ≤ 1201 * 2 ^ Cost.ceilBeta μ := by exact_mod_cast h
  have h1 : 1 ≤ 2 ^ Cost.ceilBeta μ := Nat.one_le_two_pow
  unfold gamma1
  rw [pow_add]
  omega

/-- **One level before restoration**: from a conformal (degree `≤ 4`) interior family, merged
region maps of degree `≤ D_H` and granularity `γ₁ = gamma1 μ` give a family of degree
`≤ D_H + 4` that is `2^(⌈βμ⌉ + 12)`-semigranular. -/
theorem downStep_level {Q : Polygon} {S : Set (Set Point)} (hQ : Q.Simple)
    (hFam : (interiorModel Q).ChordFamily Q S) (hne : S.Nonempty)
    (hdeg : (interiorModel Q).DegLe S 4) {DH μ : ℕ} (g : Set Point → ℕ)
    (F : Set Point → Set (Set Point))
    (hg : ∀ R ∈ (interiorModel Q).regions S,
      g R < nk (interiorModel Q) S R ∧ ChordGap (interiorModel Q) S R (g R))
    (hF : ∀ R (hR : R ∈ (interiorModel Q).regions S),
      (chainModel (hostChain Q S R (g R) (Extract.Ctx.three ⟨hQ, hFam, hne, hR⟩))).ChordFamily
        Q (F R) ∧
      (chainModel (hostChain Q S R (g R) (Extract.Ctx.three ⟨hQ, hFam, hne, hR⟩))).DegLe
        (F R) DH ∧
      (chainModel (hostChain Q S R (g R) (Extract.Ctx.three ⟨hQ, hFam, hne, hR⟩))).Semigranular
        (F R) (gamma1 μ)) :
    (interiorModel Q).ChordFamily Q (stepFam Q S F) ∧
      (interiorModel Q).DegLe (stepFam Q S F) (DH + 4) ∧
      (interiorModel Q).Semigranular (stepFam Q S F) (2 ^ (Cost.ceilBeta μ + 12)) ∧
      stepFam Q S F \ S ⊆ ⋃ R ∈ (interiorModel Q).regions S, F R := by
  obtain ⟨h1, h2, h3, h4⟩ := downStep hQ hFam hne hdeg g F hg hF
  exact ⟨h1, h2, fun V hV => (h3 V hV).trans (gamma1_le μ), h4⟩

end

end DownStep

end Chazelle.Core
