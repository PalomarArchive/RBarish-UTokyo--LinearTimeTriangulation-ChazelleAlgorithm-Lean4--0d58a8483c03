module

public import Chazelle.Core.SweepMachine20L

/-!
# The sweep (WP-D), mirror of `SweepMachine21`

Mirror (sweep with `i = 1`, generated from `SweepMachine21.lean` by exchanging the roles of `C₁` and
`C₂`).
-/

namespace Chazelle.Core

@[expose] public section

open Set Filter Topology Metric
open Chazelle.Chain (SideAttach sidePt sideLeft)
open Chazelle.Visibility (rayPt rayPt_fst rayPt_snd)
open Chazelle.Merge (FreeAt)
open WalkEmbed

namespace Sweep

section Machine

variable (J : Merge.Junction)

/-- A query of side `1` is not above the top of `C₂`. -/
theorem query_belowL (Q : Polygon) {q : ℕ × ℕ × ℕ} (hq : QueryOK J Q 1 q) :
    ((chainModel J.right).pos Q ⟨q.1, q.2.1⟩).2 ≤ J.right.top.2 := by
  have := hq.2.2.2.2.2.1
  simp only [sideChain_one] at this
  exact this

/-- **Answer when the direction is not free**: any flag other than `1`. -/
theorem seesInWhole_notFreeL (Q : Polygon) (q : ℕ × ℕ × ℕ) {z : Point} {σ : ℝ}
    (hzq : (chainModel J.right).pos Q ⟨q.1, q.2.1⟩ = z) (hσq : dirOf q.2.2 = σ)
    (hnf : ¬ FreeAt J.whole z σ) (r : ℕ × ℕ × ℕ × ℕ) (hr : r.1 ≠ 1) : SeesInWhole J Q 1 q r := by
  refine seesInWhole_of_answer J Q 1 q r ?_ ?_ <;> simp only [sideChain_one, hzq, hσq]
  · exact ⟨fun h => absurd h hr, fun h => absurd h hnf⟩
  · exact fun h => absurd h hr

/-- **Answer when the direction is free**: flag `1`, the first hit parameter `T` of `C`, and the
positions `pz`, `pw` of the walk of `C` (height code `h + 1`) of the query point and of the hit
point, at which the chord is attached; `lp` is the left one, `rp` the right one. -/
theorem seesInWhole_freeL (Q : Polygon) (q : ℕ × ℕ × ℕ) (hq : QueryOK J Q 1 q) {z : Point}
    {σ : ℝ} (hzq : (chainModel J.right).pos Q ⟨q.1, q.2.1⟩ = z) (hσq : dirOf q.2.2 = σ)
    (hfree : FreeAt J.whole z σ) {T : ℝ} (hT : J.whole.hitParam z σ = T) {h pz pw lp rp : ℕ}
    (hh : (Q.vtx h).2 = z.2)
    (hz : (chainModel J.whole).pos Q ⟨pz, h + 1⟩ = z)
    (hw : (chainModel J.whole).pos Q ⟨pw, h + 1⟩ = rayPt z σ T)
    (hAz : SideAttach (chainModel J.whole).W (Chazelle.segment z (rayPt z σ T)) pz
      ((chainModel J.whole).param Q ⟨pz, h + 1⟩))
    (hAw : SideAttach (chainModel J.whole).W (Chazelle.segment z (rayPt z σ T)) pw
      ((chainModel J.whole).param Q ⟨pw, h + 1⟩))
    (hlr : (σ = 1 → lp = pz ∧ rp = pw) ∧ (σ = -1 → lp = pw ∧ rp = pz)) :
    SeesInWhole J Q 1 q (1, h, lp, rp) := by
  have hσ : σ = 1 ∨ σ = -1 := hσq ▸ dirOf_cases q.2.2
  have hz₁ : z.2 ≤ J.right.top.2 := hzq ▸ query_belowL J Q hq
  obtain ⟨hT0, -, -⟩ := Merge.hit_of_freeAt J.whole (hz₁.trans J.right_top_le) hσ hfree
  rw [hT] at hT0
  obtain ⟨hs, hat⟩ := record_ok (chainModel J.whole) Q hσ hT0 hh hz hw hAz hAw hlr
  refine seesInWhole_of_answer J Q 1 q _ ?_ ?_ <;> simp only [sideChain_one, hzq, hσq]
  · exact ⟨fun _ => hfree, fun _ => trivial⟩
  · intro _
    refine ⟨?_, hat⟩
    rw [hs]
    unfold Merge.shoot
    rw [hT]

/-! ## The first hit of `C`, one theorem per kind of query -/

/-- **General query** (§9.5, last row): the ray starts in the region `G` of `F₂⁺`, whose labels are
all `λ` (the first half of `ValidL`); `A₁` is off the domain of `C₂` with the first hit of `C₂` on
it; the RAM's minimum `T` over `A₁` and the arcs `L₂` of `λ` in the model of `C₁` is the first
hit of `C`. -/
theorem hit_of_labelL (hP : J.P.Simple) (hT1 : TopStrict J.left) {Q : Polygon}
    {S₁ : Set (Set Point)} (hS₁ : (chainModel J.left).ChordFamily Q S₁) {G : Set Point}
    (hG : G ∈ (chainModel J.whole).regions (F₁plus J S₁)) {z : Point}
    (hz₁ : z.2 ≤ J.right.top.2) (hz₂ : z.2 ≤ J.left.top.2) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hG' : ∀ᶠ t in 𝓝[>] (0 : ℝ), rayPt z σ t ∈ G) {A₁ : Set Point}
    (hA₁ : A₁ ⊆ J.right.domᶜ) (hF₁ : FreeAt J.right z σ → FirstHit A₁ z σ (J.right.hitParam z σ))
    {lab : Set Point}
    (hlab : ∀ V ∈ (chainModel J.left).regions S₁, LLabel J S₁ G V → V = lab)
    (L₂ : List (ℝ × ℝ))
    (hL₂' : ∀ a b, (chainModel J.left).IsArc S₁ lab a b → (a, b) ∈ L₂) {T : ℝ}
    (hT : FirstHit (A₁ ∪ arcsOf (chainModel J.left) L₂) z σ T) :
    FreeAt J.whole z σ ∧ J.whole.hitParam z σ = T := by
  obtain ⟨hfree, hF⟩ := answer_of_label_genL J hP hT1 hS₁ hG hz₁ hz₂ hσ hG' hA₁ hF₁ hlab L₂ hL₂'
  exact ⟨hfree, firstHit_unique hF hT⟩

/-- **Two genuine first hits** (below both tops): the first hit of `C` is the smaller one. -/
theorem hit_of_genuineL {z : Point} (hz₁ : z.2 ≤ J.right.top.2) (hz₂ : z.2 ≤ J.left.top.2)
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {τ₁ τ₂ : ℝ} (h₁ : Genuine J.right z σ τ₁)
    (h₂ : Genuine J.left z σ τ₂) :
    FreeAt J.whole z σ ∧ J.whole.hitParam z σ = min τ₁ τ₂ :=
  whole_of_genuineL J hz₁ hz₂ hσ h₁ h₂

/-- **Above the top of `C₁`**: the genuine first hit of `C₂`. -/
theorem hit_aboveL {z : Point} (hz₁ : z.2 ≤ J.right.top.2) (hz₂ : J.left.top.2 < z.2) {σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) {τ₁ : ℝ} (h₁ : Genuine J.right z σ τ₁) :
    FreeAt J.whole z σ ∧ J.whole.hitParam z σ = τ₁ :=
  whole_of_genuine_aboveL J hz₁ hz₂ hσ h₁

/-- **Positions in both models** (box-gap and box-block queries, `boxTwin`): the first hit of `C`
is the smaller of the first hits of the shots in the two models. -/
theorem hit_two_positionsL (hP : J.P.Simple) {z : Point} (hz₁ : z.2 ≤ J.right.top.2)
    (hz₂ : z.2 ≤ J.left.top.2) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {p₁ p₂ : ℕ} {t₁ t₂ : ℝ}
    (hp₁ : p₁ < (chainModel J.right).W.n) (ht₁ : 0 ≤ t₁) (ht₁' : t₁ < 1)
    (hpt₁ : sidePt (chainModel J.right).W p₁ t₁ = z)
    (hsec₁ : sideLeft (chainModel J.right).W p₁ t₁ (rayPt z σ 1))
    (hp₂ : p₂ < (chainModel J.left).W.n) (ht₂ : 0 ≤ t₂) (ht₂' : t₂ < 1)
    (hpt₂ : sidePt (chainModel J.left).W p₂ t₂ = z)
    (hsec₂ : sideLeft (chainModel J.left).W p₂ t₂ (rayPt z σ 1)) {τ₁ τ₂ : ℝ}
    (hτ₁ : J.right.hitParam z σ = τ₁) (hτ₂ : J.left.hitParam z σ = τ₂) :
    FreeAt J.whole z σ ∧ J.whole.hitParam z σ = min τ₁ τ₂ := by
  obtain ⟨hf, he⟩ := answer_two_positionsL J hz₁ hz₂ hP hσ hp₁ ht₁ ht₁' hpt₁ hsec₁ hp₂ ht₂ ht₂'
    hpt₂ hsec₂
  exact ⟨hf, by rw [he, hτ₁, hτ₂]⟩

/-! ## The compositions -/

/-- The data of an answer record at the first hit parameter `T`: positions of the walk of `C` of the
query point and of the hit point (height code `h + 1`), at which the chord is attached. -/
def RecordDataL (Q : Polygon) (z : Point) (σ T : ℝ) (h pz pw lp rp : ℕ) : Prop :=
  (Q.vtx h).2 = z.2 ∧ (chainModel J.whole).pos Q ⟨pz, h + 1⟩ = z ∧
    (chainModel J.whole).pos Q ⟨pw, h + 1⟩ = rayPt z σ T ∧
    SideAttach (chainModel J.whole).W (Chazelle.segment z (rayPt z σ T)) pz
      ((chainModel J.whole).param Q ⟨pz, h + 1⟩) ∧
    SideAttach (chainModel J.whole).W (Chazelle.segment z (rayPt z σ T)) pw
      ((chainModel J.whole).param Q ⟨pw, h + 1⟩) ∧
    (σ = 1 → lp = pz ∧ rp = pw) ∧ (σ = -1 → lp = pw ∧ rp = pz)

/-- `SeesInWhole` from `FreeAt`, the first hit parameter and the record data. -/
theorem seesInWhole_of_hitL (Q : Polygon) (q : ℕ × ℕ × ℕ) (hq : QueryOK J Q 1 q) {z : Point}
    {σ : ℝ} (hzq : (chainModel J.right).pos Q ⟨q.1, q.2.1⟩ = z) (hσq : dirOf q.2.2 = σ) {T : ℝ}
    (hhit : FreeAt J.whole z σ ∧ J.whole.hitParam z σ = T) {h pz pw lp rp : ℕ}
    (hR : RecordDataL J Q z σ T h pz pw lp rp) : SeesInWhole J Q 1 q (1, h, lp, rp) := by
  obtain ⟨hh, hz, hw, hAz, hAw, hl, hr⟩ := hR
  exact seesInWhole_freeL J Q q hq hzq hσq hhit.1 hhit.2 hh hz hw hAz hAw ⟨hl, hr⟩

/-- **The general query, packaged.** -/
theorem seesInWhole_of_labelL (hP : J.P.Simple) (hT1 : TopStrict J.left) {Q : Polygon}
    {S₁ : Set (Set Point)} (hS₁ : (chainModel J.left).ChordFamily Q S₁) (q : ℕ × ℕ × ℕ)
    (hq : QueryOK J Q 1 q) {z : Point} {σ : ℝ}
    (hzq : (chainModel J.right).pos Q ⟨q.1, q.2.1⟩ = z) (hσq : dirOf q.2.2 = σ) {G : Set Point}
    (hG : G ∈ (chainModel J.whole).regions (F₁plus J S₁)) (hz₂ : z.2 ≤ J.left.top.2)
    (hG' : ∀ᶠ t in 𝓝[>] (0 : ℝ), rayPt z σ t ∈ G) {A₁ : Set Point}
    (hA₁ : A₁ ⊆ J.right.domᶜ) (hF₁ : FreeAt J.right z σ → FirstHit A₁ z σ (J.right.hitParam z σ))
    {lab : Set Point}
    (hlab : ∀ V ∈ (chainModel J.left).regions S₁, LLabel J S₁ G V → V = lab)
    (L₂ : List (ℝ × ℝ))
    (hL₂' : ∀ a b, (chainModel J.left).IsArc S₁ lab a b → (a, b) ∈ L₂) {T : ℝ}
    (hT : FirstHit (A₁ ∪ arcsOf (chainModel J.left) L₂) z σ T) {h pz pw lp rp : ℕ}
    (hR : RecordDataL J Q z σ T h pz pw lp rp) : SeesInWhole J Q 1 q (1, h, lp, rp) := by
  have hσ : σ = 1 ∨ σ = -1 := hσq ▸ dirOf_cases q.2.2
  have hz₁ : z.2 ≤ J.right.top.2 := hzq ▸ query_belowL J Q hq
  exact seesInWhole_of_hitL J Q q hq hzq hσq
    (hit_of_labelL J hP hT1 hS₁ hG hz₁ hz₂ hσ hG' hA₁ hF₁ hlab L₂ hL₂' hT) hR

/-- **Two genuine first hits, packaged.** -/
theorem seesInWhole_of_genuineL (Q : Polygon) (q : ℕ × ℕ × ℕ) (hq : QueryOK J Q 1 q) {z : Point}
    {σ : ℝ} (hzq : (chainModel J.right).pos Q ⟨q.1, q.2.1⟩ = z) (hσq : dirOf q.2.2 = σ)
    (hz₂ : z.2 ≤ J.left.top.2) {τ₁ τ₂ : ℝ} (h₁ : Genuine J.right z σ τ₁)
    (h₂ : Genuine J.left z σ τ₂) {h pz pw lp rp : ℕ}
    (hR : RecordDataL J Q z σ (min τ₁ τ₂) h pz pw lp rp) : SeesInWhole J Q 1 q (1, h, lp, rp) := by
  have hσ : σ = 1 ∨ σ = -1 := hσq ▸ dirOf_cases q.2.2
  have hz₁ : z.2 ≤ J.right.top.2 := hzq ▸ query_belowL J Q hq
  exact seesInWhole_of_hitL J Q q hq hzq hσq (hit_of_genuineL J hz₁ hz₂ hσ h₁ h₂) hR

/-- **A query above the top of `C₁`, packaged.** -/
theorem seesInWhole_aboveL (Q : Polygon) (q : ℕ × ℕ × ℕ) (hq : QueryOK J Q 1 q) {z : Point}
    {σ : ℝ} (hzq : (chainModel J.right).pos Q ⟨q.1, q.2.1⟩ = z) (hσq : dirOf q.2.2 = σ)
    (hz₂ : J.left.top.2 < z.2) {τ₁ : ℝ} (h₁ : Genuine J.right z σ τ₁) {h pz pw lp rp : ℕ}
    (hR : RecordDataL J Q z σ τ₁ h pz pw lp rp) : SeesInWhole J Q 1 q (1, h, lp, rp) := by
  have hσ : σ = 1 ∨ σ = -1 := hσq ▸ dirOf_cases q.2.2
  have hz₁ : z.2 ≤ J.right.top.2 := hzq ▸ query_belowL J Q hq
  exact seesInWhole_of_hitL J Q q hq hzq hσq (hit_aboveL J hz₁ hz₂ hσ h₁) hR

/-- **A query with positions in both models, packaged** (the position in the model of `C₂` is the
query itself; the one in the model of `C₁` is the output of `boxTwin`). -/
theorem seesInWhole_two_positionsL (hP : J.P.Simple) (Q : Polygon) (q : ℕ × ℕ × ℕ)
    (hq : QueryOK J Q 1 q) {z : Point} {σ : ℝ}
    (hzq : (chainModel J.right).pos Q ⟨q.1, q.2.1⟩ = z) (hσq : dirOf q.2.2 = σ)
    (hz₂ : z.2 ≤ J.left.top.2) {p₁ p₂ : ℕ} {t₁ t₂ : ℝ}
    (hp₁ : p₁ < (chainModel J.right).W.n) (ht₁ : 0 ≤ t₁) (ht₁' : t₁ < 1)
    (hpt₁ : sidePt (chainModel J.right).W p₁ t₁ = z)
    (hsec₁ : sideLeft (chainModel J.right).W p₁ t₁ (rayPt z σ 1))
    (hp₂ : p₂ < (chainModel J.left).W.n) (ht₂ : 0 ≤ t₂) (ht₂' : t₂ < 1)
    (hpt₂ : sidePt (chainModel J.left).W p₂ t₂ = z)
    (hsec₂ : sideLeft (chainModel J.left).W p₂ t₂ (rayPt z σ 1)) {τ₁ τ₂ : ℝ}
    (hτ₁ : J.right.hitParam z σ = τ₁) (hτ₂ : J.left.hitParam z σ = τ₂) {h pz pw lp rp : ℕ}
    (hR : RecordDataL J Q z σ (min τ₁ τ₂) h pz pw lp rp) : SeesInWhole J Q 1 q (1, h, lp, rp) := by
  have hσ : σ = 1 ∨ σ = -1 := hσq ▸ dirOf_cases q.2.2
  have hz₁ : z.2 ≤ J.right.top.2 := hzq ▸ query_belowL J Q hq
  exact seesInWhole_of_hitL J Q q hq hzq hσq
    (hit_two_positionsL J hP hz₁ hz₂ hσ hp₁ ht₁ ht₁' hpt₁ hsec₁ hp₂ ht₂ ht₂' hpt₂ hsec₂ hτ₁ hτ₂)
    hR

end Machine

end Sweep

end

end Chazelle.Core
