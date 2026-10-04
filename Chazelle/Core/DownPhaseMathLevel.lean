module

public import Chazelle.Core.DownPhaseDrvMStep
public import Chazelle.Core.DownPhaseDrvCount
public import Chazelle.Core.FactsL23
public import Chazelle.Core.RestoreRound

/-!
# Down phase, math (D10 rest): the chord count of one level

The count bound (I3) of the level invariant (design `docs/design-downphase-driver.md` §2.2, §4.3)
follows from three facts, proved here; the arithmetic is `DownPhaseMathCount`.

* **Lemma 2.3 per region** (`lemma23_chain`): a `γ`-granular chord family of degree `≤ D` of a
  chain of a simple host has `|F| (γ + 1) ≤ 140 (D + 2) (2 m + 1)` chords (the explicit constant of
  `lemma23`).
* **One level** (`level_count`): with region chains `C R` of at most `nk` (or, clockwise, the
  mirrored `nk`) points and `γ`-granular region maps `F R` of degree `≤ D_H`, the family after
  the extraction satisfies
  `|stepFam Q S F| (γ + 1) ≤ |S| (γ + 1) + 560 (D_H + 2) (n + 4 |S|)`
  (Σ over the regions of the host sizes is `≤ n + 4|S|`, `DownDrv.sum_nk_le`, in each
  orientation).
* **The restoration factor** (`round_ncard`): one restoration round (`Restore.RoundData`, at most
  one new chord per region) at most doubles the count: `|S ∪ E| ≤ 2 |S| + 1`;
  `rounds_ncard`: after `t` rounds, `|S_t| + 1 ≤ 2^t (|S_0| + 1)`.
* `level_bound` combines them into the hypothesis of `DownMath.cnt_step` with `A = 2^t`,
  `B = 560 (D_H + 2)`, `G = γ + 1`.
* `trans_count`: Lemma 2.3 for the top chain (the input of `DownMath.cnt_trans`).
-/

namespace Chazelle.Core

namespace DownMath

@[expose] public section

open Set
open Chazelle.Chain (regionsIn)
open DownHost DownStep Mir

/-! ## Lemma 2.3 in a chain model, explicit constant -/

theorem chainModel_size (C : Chain) : (chainModel C).size = 2 * C.m := by
  have hn : (chainModel C).W.n = 2 * C.m + 7 := C.sideWalk_n _
  unfold Model.size
  have : {p : ℕ | p < (chainModel C).W.n ∧ (chainModel C).counted p} =
      Set.Ico 6 (2 * C.m + 6) := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_Ico, hn]
    change p < 2 * C.m + 7 ∧ (6 ≤ p ∧ p < 2 * C.m + 6) ↔ _
    omega
  rw [this, Set.ncard_eq_toFinset_card', Set.toFinset_Ico, Nat.card_Ico]
  omega

/-- **Lemma 2.3 for a chain model** (explicit constant): `|F| (γ + 1) ≤ 140 (D + 2) (2 m + 1)`. -/
theorem lemma23_chain {C : Chain} (hP : C.P.Simple) {Q : Polygon} {F : Set (Set Point)}
    {γ D : ℕ} (hF : (chainModel C).ChordFamily Q F) (hdeg : (chainModel C).DegLe F D)
    (hgran : (chainModel C).Granular F γ) :
    F.ncard * (γ + 1) ≤ 140 * (D + 2) * (2 * C.m + 1) := by
  have hM : GoodModel (chainModel C) := Or.inl ⟨C, hP, rfl⟩
  have hW := walkAx_of_goodModel hM
  obtain ⟨hfin, hAdm, -⟩ := hF
  obtain ⟨hn, p₀, hp₀, hc₀⟩ := goodModel_walk _ hM
  rw [← chainModel_size]
  rcases Nat.eq_zero_or_pos γ with rfl | hγ
  · rcases F.eq_empty_or_nonempty with rfl | hne
    · simp
    · exact absurd hgran.1 (hW.not_semigranular_zero hAdm hfin hne hp₀ hc₀)
  · have h := hW.lemma23_walk hAdm hfin hdeg hgran
    calc F.ncard * (γ + 1) ≤ 2 * (F.ncard * γ) := by nlinarith
      _ ≤ 2 * (2 * (D + 2) * (5 * (chainModel C).W.n)) := Nat.mul_le_mul_left _ h
      _ ≤ 2 * (2 * (D + 2) * (5 * (7 * ((chainModel C).size + 1)))) := by gcongr
      _ = 140 * (D + 2) * ((chainModel C).size + 1) := by ring

/-! ## The host sizes -/

/-- The host chain of a region has `nk` points. -/
theorem hostChain_m_add_one {Q : Polygon} {S : Set (Set Point)} {R : Set Point} {g : ℕ}
    (h3 : 3 ≤ nk (interiorModel Q) S R) :
    (hostChain Q S R g h3).m + 1 = nk (interiorModel Q) S R := by
  rw [hostChain_m]; omega

/-- A chain whose mirror is the host chain of the mirrored region has that many points. -/
theorem chain_m_add_one_of_mir {Q : Polygon} {S : Set (Set Point)} {R : Set Point} {g : ℕ}
    {h3 : 3 ≤ nk (interiorModel Q.mir) (mirF S) (mir '' R)} {C : Chain}
    (hC : C.mir = hostChain Q.mir (mirF S) (mir '' R) g h3) :
    C.m + 1 = nk (interiorModel Q.mir) (mirF S) (mir '' R) := by
  rw [← chainMir_m, hC, hostChain_m_add_one]

theorem interiorModel_n (Q : Polygon) : (interiorModel Q).W.n = Q.n :=
  interiorWalk_n Q

/-- **The host sizes of the mirrored regions** sum to at most `n + 4 |S|`. -/
theorem sum_nk_mir_le {Q : Polygon} (hQ : Q.Simple) {S : Set (Set Point)}
    (hFam : (interiorModel Q).ChordFamily Q S) (T : Finset (Set Point))
    (hT : ∀ R ∈ T, R ∈ (interiorModel Q).regions S) :
    ∑ R ∈ T, nk (interiorModel Q.mir) (mirF S) (mir '' R) ≤ Q.n + 4 * S.ncard := by
  classical
  have hmir := modelMir_interior hQ
  have hQm : Q.mir.Simple := mir_simple Q hQ
  have hM' : WalkAx (interiorModel Q.mir) := walkAx_interiorModel hQm
  have hF' : mirF S ⊆ (interiorModel Q.mir).Adm := by
    rw [hmir.Adm]; exact mirF_subset.2 hFam.2.1
  have hfin' : (mirF S).Finite := mirF_finite.2 hFam.1
  have hsum := DownDrv.sum_nk_le hM' hF' hfin'
  have hsys' := hM'.sys _ hF' hfin'
  have hRfin' : ((interiorModel Q.mir).regions (mirF S)).Finite :=
    hsys'.regionsIn_finite hM'.preconn hM'.nonempty subset_rfl
  rw [finsum_mem_eq_finite_toFinset_sum _ hRfin'] at hsum
  have hncard : (mirF S).ncard = S.ncard :=
    Set.ncard_image_of_injective _ mirF_injective
  rw [interiorModel_n, mir_n, hncard] at hsum
  refine le_trans ?_ hsum
  rw [← Finset.sum_image (f := nk (interiorModel Q.mir) (mirF S))
    (fun R _ R' _ h => mirF_injective h)]
  apply Finset.sum_le_sum_of_subset
  intro R' hR'
  obtain ⟨R, hR, rfl⟩ := Finset.mem_image.1 hR'
  rw [Set.Finite.mem_toFinset, hmir.regions]
  exact ⟨R, hT R hR, rfl⟩

/-- **The host sizes** sum to at most `n + 4 |S|`. -/
theorem sum_nk_le' {Q : Polygon} (hQ : Q.Simple) {S : Set (Set Point)}
    (hFam : (interiorModel Q).ChordFamily Q S) (T : Finset (Set Point))
    (hT : ∀ R ∈ T, R ∈ (interiorModel Q).regions S) :
    ∑ R ∈ T, nk (interiorModel Q) S R ≤ Q.n + 4 * S.ncard := by
  have hM : WalkAx (interiorModel Q) := walkAx_interiorModel hQ
  have hsum := DownDrv.sum_nk_le hM hFam.2.1 hFam.1
  have hsys := hM.sys _ hFam.2.1 hFam.1
  have hRfin : ((interiorModel Q).regions S).Finite :=
    hsys.regionsIn_finite hM.preconn hM.nonempty subset_rfl
  rw [finsum_mem_eq_finite_toFinset_sum _ hRfin, interiorModel_n] at hsum
  refine le_trans (Finset.sum_le_sum_of_subset fun R hR => ?_) hsum
  rw [Set.Finite.mem_toFinset]; exact hT R hR

/-! ## One level -/

/-- **The chord count of one level** (Lemma 2.3 per region, summed).  For region chains `C R`
over simple hosts of at most `nk` points (counterclockwise) or at most the mirrored `nk` points
(clockwise), and `γ`-granular region maps `F R` of degree `≤ D_H`:
`|stepFam Q S F| (γ + 1) ≤ |S| (γ + 1) + 560 (D_H + 2) (n + 4 |S|)`. -/
theorem level_count {Q : Polygon} (hQ : Q.Simple) {S : Set (Set Point)}
    (hFam : (interiorModel Q).ChordFamily Q S) {DH γ : ℕ}
    (C : Set Point → Chain) (F : Set Point → Set (Set Point))
    (hC : ∀ R ∈ (interiorModel Q).regions S, (C R).P.Simple ∧
      ((C R).m + 1 ≤ nk (interiorModel Q) S R ∨
        (C R).m + 1 ≤ nk (interiorModel Q.mir) (mirF S) (mir '' R)))
    (hF : ∀ R ∈ (interiorModel Q).regions S,
      (chainModel (C R)).ChordFamily Q (F R) ∧ (chainModel (C R)).DegLe (F R) DH ∧
        (chainModel (C R)).Granular (F R) γ) :
    (stepFam Q S F).ncard * (γ + 1) ≤
      S.ncard * (γ + 1) + 560 * (DH + 2) * (Q.n + 4 * S.ncard) := by
  classical
  set I := interiorModel Q with hI
  have hM : WalkAx I := walkAx_interiorModel hQ
  have hsys := hM.sys S hFam.2.1 hFam.1
  have hRfin : (I.regions S).Finite := hsys.regionsIn_finite hM.preconn hM.nonempty subset_rfl
  set T := hRfin.toFinset with hTdef
  have hT : ∀ R ∈ T, R ∈ I.regions S := fun R hR => (Set.Finite.mem_toFinset hRfin).1 hR
  -- the union bound
  have hsub : stepFam Q S F ⊆ S ∪ ⋃ R ∈ T, F R := by
    rintro c (hc | hc)
    · exact Or.inl hc
    · obtain ⟨R, hR, hcR⟩ := mem_iUnion₂.1 hc
      exact Or.inr (mem_iUnion₂.2 ⟨R, (Set.Finite.mem_toFinset hRfin).2 hR, hcR.1⟩)
  have hUfin : (⋃ R ∈ T, F R).Finite :=
    Set.Finite.biUnion T.finite_toSet fun R hR => (hF R (hT R hR)).1.1
  have hU : (stepFam Q S F).ncard ≤ S.ncard + ∑ R ∈ T, (F R).ncard :=
    calc (stepFam Q S F).ncard ≤ (S ∪ ⋃ R ∈ T, F R).ncard :=
          Set.ncard_le_ncard hsub (hFam.1.union hUfin)
      _ ≤ S.ncard + (⋃ R ∈ T, F R).ncard := Set.ncard_union_le _ _
      _ ≤ S.ncard + ∑ R ∈ T, (F R).ncard :=
          Nat.add_le_add_left (Chazelle.Chain.ncard_biUnion_finset_le T F) _
  -- per region
  have hper : ∀ R ∈ T, (F R).ncard * (γ + 1) ≤
      280 * (DH + 2) * (nk I S R + nk (interiorModel Q.mir) (mirF S) (mir '' R)) := by
    intro R hR
    have hR' := hT R hR
    obtain ⟨hP, hm⟩ := hC R hR'
    obtain ⟨hFF, hdeg, hgran⟩ := hF R hR'
    have h23 := lemma23_chain hP hFF hdeg hgran
    have hm' : (C R).m + 1 ≤ nk I S R + nk (interiorModel Q.mir) (mirF S) (mir '' R) := by
      rcases hm with hm | hm <;> omega
    calc (F R).ncard * (γ + 1) ≤ 140 * (DH + 2) * (2 * (C R).m + 1) := h23
      _ ≤ 140 * (DH + 2) * (2 * (nk I S R + nk (interiorModel Q.mir) (mirF S) (mir '' R))) :=
          Nat.mul_le_mul_left _ (by omega)
      _ = 280 * (DH + 2) * (nk I S R + nk (interiorModel Q.mir) (mirF S) (mir '' R)) := by
          ring
  have hs1 := sum_nk_le' hQ hFam T hT
  have hs2 := sum_nk_mir_le hQ hFam T hT
  calc (stepFam Q S F).ncard * (γ + 1) ≤ (S.ncard + ∑ R ∈ T, (F R).ncard) * (γ + 1) :=
        Nat.mul_le_mul_right _ hU
    _ = S.ncard * (γ + 1) + ∑ R ∈ T, (F R).ncard * (γ + 1) := by
        rw [add_mul, Finset.sum_mul]
    _ ≤ S.ncard * (γ + 1) + ∑ R ∈ T,
          280 * (DH + 2) * (nk I S R + nk (interiorModel Q.mir) (mirF S) (mir '' R)) :=
        Nat.add_le_add_left (Finset.sum_le_sum hper) _
    _ = S.ncard * (γ + 1) + 280 * (DH + 2) *
          (∑ R ∈ T, nk I S R + ∑ R ∈ T, nk (interiorModel Q.mir) (mirF S) (mir '' R)) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib]
    _ ≤ S.ncard * (γ + 1) + 280 * (DH + 2) * ((Q.n + 4 * S.ncard) + (Q.n + 4 * S.ncard)) :=
        Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.add_le_add hs1 hs2)) _
    _ = S.ncard * (γ + 1) + 560 * (DH + 2) * (Q.n + 4 * S.ncard) := by ring

/-! ## Restoration rounds -/

/-- **One restoration round at most doubles the count**: a round adds at most one chord per
region, and a finite admissible family `S` has `|S| + 1` regions. -/
theorem round_ncard {M : Model} (hM : WalkAx M) {S E : Set (Set Point)} (hS : S ⊆ M.Adm)
    (hfin : S.Finite) (hE : Restore.RoundData M S E) : (S ∪ E).ncard ≤ 2 * S.ncard + 1 := by
  classical
  have hsys := hM.sys S hS hfin
  have hreg : (regionsIn M.D S).ncard = S.ncard + 1 :=
    hsys.ncard_regionsIn hM.preconn hM.nonempty subset_rfl
  have hRfin := hsys.regionsIn_finite hM.preconn hM.nonempty subset_rfl
  let f : Set Point → Set Point := fun e =>
    if h : ∃ R ∈ regionsIn M.D S, Restore.SplitsWell M S R e then h.choose else ∅
  have hf : ∀ e ∈ E, f e ∈ regionsIn M.D S ∧ Restore.SplitsWell M S (f e) e := by
    intro e he
    have h := hE.split e he
    simp only [f, dite_eq_left h]
    exact h.choose_spec
  have hE' : E.ncard ≤ (regionsIn M.D S).ncard :=
    Set.ncard_le_ncard_of_injOn f (fun e he => (hf e he).1)
      (fun e he e' he' h => hE.uniq e he e' he' (f e) (hf e he).1 (hf e he).2
        (h ▸ (hf e' he').2)) hRfin
  calc (S ∪ E).ncard ≤ S.ncard + E.ncard := Set.ncard_union_le _ _
    _ ≤ 2 * S.ncard + 1 := by omega

/-- **`t` restoration rounds** multiply the count (plus one) by at most `2^t`. -/
theorem rounds_ncard (K : ℕ → ℕ) (h : ∀ t, K (t + 1) ≤ 2 * K t + 1) (t : ℕ) :
    K t + 1 ≤ 2 ^ t * (K 0 + 1) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have := h t
    rw [pow_succ]
    calc K (t + 1) + 1 ≤ 2 * (K t + 1) := by omega
      _ ≤ 2 * (2 ^ t * (K 0 + 1)) := Nat.mul_le_mul_left _ ih
      _ = 2 ^ t * 2 * (K 0 + 1) := by ring

/-- **The level bound** in the form of `DownMath.cnt_step`: if one level gives `K₁` chords with
`K₁ (γ + 1) ≤ K (γ + 1) + B (n + 4 K)` and the restoration rounds give `K' + 1 ≤ A (K₁ + 1)`,
then `K' (γ + 1) ≤ A ((K + 1) (γ + 1) + B (n + 4 K))`. -/
theorem level_bound {K K₁ K' A B n γ : ℕ} (h1 : K₁ * (γ + 1) ≤ K * (γ + 1) + B * (n + 4 * K))
    (h2 : K' + 1 ≤ A * (K₁ + 1)) :
    K' * (γ + 1) ≤ A * ((K + 1) * (γ + 1) + B * (n + 4 * K)) := by
  calc K' * (γ + 1) ≤ (K' + 1) * (γ + 1) := Nat.mul_le_mul_right _ (Nat.le_succ _)
    _ ≤ A * (K₁ + 1) * (γ + 1) := Nat.mul_le_mul_right _ h2
    _ = A * (K₁ * (γ + 1) + (γ + 1)) := by ring
    _ ≤ A * (K * (γ + 1) + B * (n + 4 * K) + (γ + 1)) :=
        Nat.mul_le_mul_left _ (Nat.add_le_add_right h1 _)
    _ = A * ((K + 1) * (γ + 1) + B * (n + 4 * K)) := by ring

/-! ## The transition -/

/-- **Lemma 2.3 for the top chain**: a `γ'_p`-canonical map of the top chain (`m = n - 1`, cap
`4`) has `K₀ (γ'_p + 1) ≤ 840 (2 (n - 1) + 1)` chords (the hypothesis of
`DownMath.cnt_trans`). -/
theorem trans_count {C : Chain} (hP : C.P.Simple) {Q : Polygon} {N : NF} {γ : ℕ}
    (hN : IsCanonicalNF (chainModel C) Q N γ 4) :
    (N.F (chainModel C) Q).ncard * (γ + 1) ≤ 840 * (2 * C.m + 1) := by
  obtain ⟨hNF, hdeg, hgran, -⟩ := hN
  have := lemma23_chain hP hNF.1 hdeg hgran
  simpa using this

end

end DownMath

end Chazelle.Core
