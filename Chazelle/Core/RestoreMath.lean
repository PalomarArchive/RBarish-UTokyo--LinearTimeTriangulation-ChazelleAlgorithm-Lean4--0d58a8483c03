module

public import Chazelle.Core.GranRemove
public import Chazelle.Core.FactsInterior

/-!
# WP-E, part 1: the mathematics of conformality restoration (Lemmas 3.3, 3.4) for disk models

`RestoreSpec` (`Chazelle.Core.SpecMerge`) asks, from a γ-semigranular submap `S` of a good model
`M` whose full augmented maps have degree `≤ D` (`M.FullDegLe Q D`), for a finer submap `T ⊇ S`
of degree `≤ D` that is still γ-semigranular.  This file proves the mathematics of that step in
the language of the disk models (`Model`), on top of the Euclidean library
`Chazelle.Merge.Conformal` (`lemma_3_3`, `lemma_3_4`, the excess `potential`) and the arc/weight
facts of WP-F (`Chazelle.Core.GranRemove`).

## Results

* `semigranular_insert`, `semigranular_mono`: **adding chords never increases weights**: a
  γ-semigranular admissible family stays γ-semigranular when admissible chords are added (the
  two halves of a split region weigh at most the region, `Gran.weight_le_merged₁`, and the other
  regions keep their arcs, `Gran.weight_other`).
* `full_subset_adm`, `full_finite`, `fullSystem`: the full map of a good model is a finite
  admissible family, so `M.Full ∪ S` is a chord system of the domain for every finite admissible
  `S`.
* `exists_step` (**Lemma 3.3**): if a region `R` of the chord family `S` has more than `D` exit
  chords, some chord `e ∈ M.Full \ S` lies inside `R` and **splits it well**
  (`SplitsWell`: each of the two new regions keeps at least two exit chords of `R`).
* `potential_step`: **every** admissible chord that splits a region of degree `> D` well (not
  only the vertex chords of Lemma 3.3: Lemma 3.2 finds a point of one arc seeing another, which
  need not be a vertex) lowers the excess `Merge.potential M.D D S = Σ_R (deg R - D)` by at least
  one (`D ≥ 3`).
* `potential_le_two_mul`: the excess of `S` is at most `2 |S|`; `degLe_iff_potential_eq_zero`.
* `run_bound`: a run of `k` good steps from `S` has `k ≤ potential S ≤ 2 |S|`, stays admissible
  and γ-semigranular.
* `restore_exists` (**Lemma 3.4**): some `T` with `S ⊆ T ⊆ M.Full ∪ S`, `M.DegLe T D`,
  `M.Semigranular T γ` and `|T \ S| ≤ 2 |S|`; `restore_exists_family`: `T` is a chord family
  when the full map lies at vertex heights of `Q` (`FullHeights`, proved for the interior model
  of `Q`: `fullHeights_interior`).
-/

namespace Chazelle.Core

namespace Restore

@[expose] public section

open Set
open Chazelle.Chain (ChordSystem regionsIn TouchesIn)
open Chazelle.Merge (exitsIn potential ConfStep IsSplit)

variable {M : Model}

/-! ## Degrees as exit-chord counts -/

/-- The degree of a region of a model is its number of exit chords (`Merge.exitsIn`). -/
theorem deg_eq_exits (F : Set (Set Point)) (U : Set Point) :
    M.deg F U = (exitsIn M.D F U).ncard := rfl

/-- `DegLe` in terms of exit chords. -/
theorem degLe_iff {F : Set (Set Point)} {d : ℕ} :
    M.DegLe F d ↔ ∀ U ∈ regionsIn M.D F, (exitsIn M.D F U).ncard ≤ d := Iff.rfl

/-! ## Adding chords keeps semigranularity -/

/-- **Adding one admissible chord keeps γ-semigranularity**: the region split by the chord is
replaced by two regions whose arcs lie inside its arcs, and the other regions keep their arcs. -/
theorem semigranular_insert (hM : WalkAx M) {S : Set (Set Point)} (hS : S ⊆ M.Adm)
    (hfin : S.Finite) {e : Set Point} (he : e ∈ M.Adm) (heS : e ∉ S) {γ : ℕ}
    (h : M.Semigranular S γ) : M.Semigranular (insert e S) γ := by
  have hT : insert e S ⊆ M.Adm := insert_subset he hS
  have hTfin : (insert e S).Finite := hfin.insert e
  have hsys := hM.sys _ hT hTfin
  have heT : e ∈ insert e S := mem_insert e S
  have hsd : insert e S \ {e} = S := insert_sdiff_self_of_notMem heS
  obtain ⟨P, hP, heP⟩ := Merge.exists_region_of_chord hsys (subset_insert e S) heT heS
  obtain ⟨R₁, R₂, hs⟩ := Merge.exists_split hsys (subset_insert e S) heT heS hP heP
  have hs' : IsSplit M.D (insert e S \ {e}) e P R₁ R₂ := by rw [hsd]; exact hs
  have hPγ : M.weight (insert e S \ {e}) P ≤ γ := by rw [hsd]; exact h P hP
  intro U hU
  rcases Gran.split_cases heT hs' hU with rfl | rfl | ⟨hU', hUP⟩
  · exact (Gran.weight_le_merged₁ hM hT hTfin heT hs').trans hPγ
  · exact (Gran.weight_le_merged₂ hM hT hTfin heT hs').trans hPγ
  · have h1 : U ≠ R₁ := hs'.ne_of_mem_old hU' hUP
    have h2 : U ≠ R₂ := hs'.symm.ne_of_mem_old hU' hUP
    rw [← Gran.weight_other hM hT hTfin heT hs' hU h1 h2]
    rw [hsd] at hU' ⊢
    exact h U hU'

/-- **Adding any finite set of admissible chords keeps γ-semigranularity.** -/
theorem semigranular_mono (hM : WalkAx M) {S T : Set (Set Point)} (hST : S ⊆ T)
    (hT : T ⊆ M.Adm) (hTfin : T.Finite) {γ : ℕ} (h : M.Semigranular S γ) :
    M.Semigranular T γ := by
  suffices key : ∀ k, ∀ S : Set (Set Point), S ⊆ T → (T \ S).ncard ≤ k →
      M.Semigranular S γ → M.Semigranular T γ from key _ S hST le_rfl h
  intro k
  induction k with
  | zero =>
    intro S hST hk hS
    have he : T \ S = ∅ :=
      (ncard_eq_zero (hTfin.subset sdiff_subset)).1 (Nat.le_zero.1 hk)
    have : T = S := Subset.antisymm (sdiff_eq_empty.1 he) hST
    rw [this]; exact hS
  | succ k ih =>
    intro S hST hk hS
    by_cases he : (T \ S).Nonempty
    · obtain ⟨e, heT, heS⟩ := he
      have hins : insert e S ⊆ T := insert_subset heT hST
      refine ih (insert e S) hins ?_ ?_
      · have hsub : T \ insert e S ⊆ (T \ S) \ {e} := by
          rintro x ⟨hxT, hx⟩
          exact ⟨⟨hxT, fun h' => hx (Or.inr h')⟩, fun h' => hx (Or.inl h')⟩
        have h1 := ncard_le_ncard hsub ((hTfin.subset sdiff_subset).sdiff)
        have h2 := ncard_sdiff_singleton_add_one (show e ∈ T \ S from ⟨heT, heS⟩)
          (hTfin.subset sdiff_subset)
        omega
      · exact semigranular_insert hM (hST.trans hT) (hTfin.subset hST) (hT heT) heS hS
    · rw [not_nonempty_iff_eq_empty] at he
      have : T = S := Subset.antisymm (sdiff_eq_empty.1 he) hST
      rw [this]; exact hS

/-! ## The full map of a good model -/

/-- A vertex chord of a simple polygon is an admissible chord of its interior model. -/
theorem chords_subset_interiorAdm {Q : Polygon} (hQ : Q.Simple) :
    Visibility.chords Q ⊆ (interiorModel Q).Adm := by
  intro c hc
  obtain ⟨i, σ, -, -, -, rfl, hch⟩ := Visibility.chords_spec hQ hc
  refine ⟨_, _, _, ⟨hch.lt, fun h => h.2 hch.left_mem, fun h => h.2 hch.right_mem,
    fun x h1 h2 => hch.open_int x h1 h2⟩, Visibility.chordSet_eq_hseg Q i σ⟩

/-- **The full map of a good model is admissible.** -/
theorem full_subset_adm (hG : GoodModel M) : M.Full ⊆ M.Adm := by
  rcases hG with ⟨C, -, rfl⟩ | ⟨Q, hQ, rfl⟩
  · exact Merge.chords_subset_augChords C
  · exact chords_subset_interiorAdm hQ

/-- **The full map of a good model is finite.** -/
theorem full_finite (hG : GoodModel M) : M.Full.Finite := by
  rcases hG with ⟨C, -, rfl⟩ | ⟨Q, -, rfl⟩
  · exact C.chords_finite
  · exact Visibility.chords_finite Q

/-- For a finite admissible `S`, the augmented full map `M.Full ∪ S` is a chord system. -/
theorem fullSystem (hG : GoodModel M) {S : Set (Set Point)} (hS : S ⊆ M.Adm) (hfin : S.Finite) :
    ChordSystem M.D (M.Full ∪ S) :=
  (walkAx_of_goodModel hG).sys _ (union_subset (full_subset_adm hG) hS)
    ((full_finite hG).union hfin)

/-- The chords of the full map lie at vertex heights of `Q`. -/
def FullHeights (M : Model) (Q : Polygon) : Prop :=
  ∀ c ∈ M.Full, ∃ h, h < Q.n ∧ ∃ a b : ℝ, c = Visibility.hseg (Q.vtx h).2 a b

/-- The vertex chords of `Q` lie at vertex heights of `Q`. -/
theorem fullHeights_interior (Q : Polygon) : FullHeights (interiorModel Q) Q := by
  intro c hc
  obtain ⟨i, σ, hi, -, -, rfl⟩ := hc
  exact ⟨i, hi, _, _, Visibility.chordSet_eq_hseg Q i σ⟩

/-- A family of admissible chords at vertex heights, made of a chord family and chords of the
full map, is a chord family. -/
theorem chordFamily_of_subset (hG : GoodModel M) {Q : Polygon} (hH : FullHeights M Q)
    {S T : Set (Set Point)} (hS : M.ChordFamily Q S) (hT : T ⊆ M.Full ∪ S) :
    M.ChordFamily Q T := by
  refine ⟨((full_finite hG).union hS.1).subset hT,
    hT.trans (union_subset (full_subset_adm hG) hS.2.1), fun c hc => ?_⟩
  rcases hT hc with h | h
  · exact hH c h
  · exact hS.2.2 c h

/-! ## Good splitting steps -/

/-- **The chord `e` splits the region `R` of `S` well**: `e` is a new chord whose open part lies
in `R`, and each of the two regions of `insert e S` inside `R` is touched by at least two exit
chords of `R` (in the paper's words, `e` joins two nonconsecutive arcs of `R`). -/
def SplitsWell (M : Model) (S : Set (Set Point)) (R e : Set Point) : Prop :=
  e ∉ S ∧ e ∩ M.D ⊆ R ∧ ∀ P ∈ regionsIn M.D (insert e S), P ⊆ R → 2 ≤ (exitsIn M.D S P).ncard

/-- **Lemma 3.3 for good models.**  If a region `R` of the chord family `S` has more than `D`
exit chords while the augmented full maps have degree `≤ D`, then a chord of the full map splits
`R` well. -/
theorem exists_step (hG : GoodModel M) {Q : Polygon} {D : ℕ} (hfull : M.FullDegLe Q D)
    {S : Set (Set Point)} (hS : M.ChordFamily Q S) {R : Set Point} (hR : R ∈ regionsIn M.D S)
    (hdeg : D < (exitsIn M.D S R).ncard) : ∃ e ∈ M.Full, SplitsWell M S R e := by
  obtain ⟨e, he, heS, heR, hsplit⟩ := Merge.lemma_3_3 (fullSystem hG hS.2.1 hS.1)
    subset_union_right hR (fun U hU _ => hfull S hS U hU) hdeg
  exact ⟨e, he.resolve_right heS, heS, heR, hsplit⟩

/-- The excess `Σ_R (deg R - D)` of the regions of `S`. -/
noncomputable def excess (M : Model) (D : ℕ) (S : Set (Set Point)) : ℕ := potential M.D D S

/-- **Every good step lowers the excess** (`D ≥ 3`), whichever admissible chord is used. -/
theorem potential_step (hM : WalkAx M) {D : ℕ} (hD : 3 ≤ D) {S : Set (Set Point)}
    (hS : S ⊆ M.Adm) (hfin : S.Finite) {R : Set Point} (hR : R ∈ regionsIn M.D S)
    (hdeg : D < (exitsIn M.D S R).ncard) {e : Set Point} (he : e ∈ M.Adm)
    (hw : SplitsWell M S R e) : excess M D (insert e S) + 1 ≤ excess M D S := by
  obtain ⟨heS, heR, hsplit⟩ := hw
  have hF := hM.sys _ (insert_subset he hS) (hfin.insert e)
  exact Merge.potential_confStep hF hM.preconn hM.nonempty hD (subset_insert e S)
    ⟨R, hR, hdeg, e, mem_insert e S, heS, heR, rfl, hsplit⟩

/-- **The excess is at most twice the number of chords.** -/
theorem potential_le_two_mul (hM : WalkAx M) (D : ℕ) {S : Set (Set Point)} (hS : S ⊆ M.Adm)
    (hfin : S.Finite) : excess M D S ≤ 2 * S.ncard :=
  Merge.potential_le (hM.sys S hS hfin) hM.preconn hM.nonempty subset_rfl D

/-- **Degree `≤ D` iff the excess vanishes.** -/
theorem degLe_iff_potential_eq_zero (hM : WalkAx M) (D : ℕ) {S : Set (Set Point)}
    (hS : S ⊆ M.Adm) (hfin : S.Finite) : M.DegLe S D ↔ excess M D S = 0 :=
  (Merge.potential_eq_zero_iff (hM.sys S hS hfin) hM.preconn hM.nonempty subset_rfl D).symm

/-- **The two halves of a good split** have at least `3` and fewer than `deg R` exit chords. -/
theorem splitsWell_degrees (hM : WalkAx M) {S : Set (Set Point)} (hS : S ⊆ M.Adm)
    (hfin : S.Finite) {R : Set Point} (hR : R ∈ regionsIn M.D S) {e : Set Point}
    (he : e ∈ M.Adm) (hw : SplitsWell M S R e) :
    ∀ P ∈ regionsIn M.D (insert e S), P ⊆ R →
      3 ≤ (exitsIn M.D (insert e S) P).ncard ∧
        (exitsIn M.D (insert e S) P).ncard < (exitsIn M.D S R).ncard := by
  obtain ⟨heS, heR, hsplit⟩ := hw
  have hF := hM.sys _ (insert_subset he hS) (hfin.insert e)
  have hSF : S ⊆ insert e S := subset_insert e S
  have heF : e ∈ insert e S := mem_insert e S
  intro P hP hPR
  obtain ⟨R₁, R₂, h⟩ := Merge.exists_split hF hSF heF heS hR heR
  have e0 := h.ncard_exits hF hSF heF heS (subset_refl S)
  have e1 := h.exits_insert₁ hF hSF heF heS
  have e2 := h.exits_insert₂ hF hSF heF heS
  have b1 := hsplit R₁ h.mem₁ h.sub₁
  have b2 := hsplit R₂ h.mem₂ h.sub₂
  rcases h.eq_of_subset hP hPR with rfl | rfl <;> omega

/-- **A good step keeps the regions other than the split one**, with their exit chords. -/
theorem splitsWell_other (hM : WalkAx M) {S : Set (Set Point)} (hS : S ⊆ M.Adm)
    (hfin : S.Finite) {R : Set Point} (hR : R ∈ regionsIn M.D S) {e : Set Point}
    (he : e ∈ M.Adm) (hw : SplitsWell M S R e) {U : Set Point} (hU : U ∈ regionsIn M.D S)
    (hUR : U ≠ R) : U ∈ regionsIn M.D (insert e S) ∧
      exitsIn M.D (insert e S) U = exitsIn M.D S U := by
  obtain ⟨heS, heR, -⟩ := hw
  have hF := hM.sys _ (insert_subset he hS) (hfin.insert e)
  obtain ⟨R₁, R₂, h⟩ := Merge.exists_split hF (subset_insert e S) (mem_insert e S) heS hR heR
  exact ⟨h.mem_of_ne hU hUR, h.exits_other hF (subset_insert e S) hU hUR⟩

/-! ## Runs of good steps (Lemma 3.4) -/

/-- **A run of good steps** from `S` (each adding one admissible chord that splits some region
of degree `> D` well) has length at most the excess of `S`, hence at most `2 |S|`; it stays
admissible and γ-semigranular. -/
theorem run_bound (hM : WalkAx M) {D : ℕ} (hD : 3 ≤ D) (seq : ℕ → Set (Set Point)) (k : ℕ)
    (h0 : seq 0 ⊆ M.Adm) (h0fin : (seq 0).Finite)
    (hstep : ∀ i < k, ∃ R ∈ regionsIn M.D (seq i), D < (exitsIn M.D (seq i) R).ncard ∧
      ∃ e ∈ M.Adm, SplitsWell M (seq i) R e ∧ seq (i + 1) = insert e (seq i)) :
    seq k ⊆ M.Adm ∧ (seq k).Finite ∧ seq 0 ⊆ seq k ∧
      k + excess M D (seq k) ≤ excess M D (seq 0) ∧
      ∀ γ, M.Semigranular (seq 0) γ → M.Semigranular (seq k) γ := by
  induction k with
  | zero => exact ⟨h0, h0fin, subset_rfl, by simp, fun _ h => h⟩
  | succ k ih =>
    obtain ⟨hk, hkfin, h0k, hpot, hsg⟩ := ih fun i hi => hstep i (by omega)
    obtain ⟨R, hR, hdeg, e, he, hw, heq⟩ := hstep k (by omega)
    have h1 := potential_step hM hD hk hkfin hR hdeg he hw
    rw [heq]
    refine ⟨insert_subset he hk, hkfin.insert e, h0k.trans (subset_insert e _), by omega,
      fun γ hγ => semigranular_insert hM hk hkfin he hw.1 (hsg γ hγ)⟩

/-- **Lemma 3.4 for good models: conformality restoration exists.**  From a γ-semigranular chord
family `S` of a good model whose augmented full maps have degree `≤ D` (`D ≥ 3`), vertex chords
of the full map can be added until every region has at most `D` exit chords; at most `2 |S|`
chords are added and the result is still γ-semigranular. -/
theorem restore_exists (hG : GoodModel M) {Q : Polygon} {D γ : ℕ} (hD : 3 ≤ D)
    (hfull : M.FullDegLe Q D) {S : Set (Set Point)} (hS : M.ChordFamily Q S)
    (hsg : M.Semigranular S γ) :
    ∃ T, S ⊆ T ∧ T ⊆ M.Full ∪ S ∧ M.DegLe T D ∧ M.Semigranular T γ ∧
      (T \ S).ncard ≤ 2 * S.ncard := by
  have hM := walkAx_of_goodModel hG
  obtain ⟨T, -, hST, hT, hdeg, -, hcount⟩ := Merge.lemma_3_4 (fullSystem hG hS.2.1 hS.1)
    hM.preconn hM.nonempty hD (hfull S hS) subset_union_right
  have hTadm : T ⊆ M.Adm := hT.trans (union_subset (full_subset_adm hG) hS.2.1)
  have hTfin : T.Finite := ((full_finite hG).union hS.1).subset hT
  exact ⟨T, hST, hT, hdeg, semigranular_mono hM hST hTadm hTfin hsg, hcount⟩

/-- `restore_exists` with a chord family as result (the full map at vertex heights of `Q`). -/
theorem restore_exists_family (hG : GoodModel M) {Q : Polygon} {D γ : ℕ} (hD : 3 ≤ D)
    (hH : FullHeights M Q) (hfull : M.FullDegLe Q D) {S : Set (Set Point)}
    (hS : M.ChordFamily Q S) (hsg : M.Semigranular S γ) :
    ∃ T, S ⊆ T ∧ M.ChordFamily Q T ∧ M.DegLe T D ∧ M.Semigranular T γ ∧
      (T \ S).ncard ≤ 2 * S.ncard := by
  obtain ⟨T, hST, hT, hdeg, hsg', hcount⟩ := restore_exists hG hD hfull hS hsg
  exact ⟨T, hST, chordFamily_of_subset hG hH hS hT, hdeg, hsg', hcount⟩

end

end Restore

end Chazelle.Core
