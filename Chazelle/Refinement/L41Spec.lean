module

public import Chazelle.Refinement.L41Main
public import Chazelle.Core.Lemma41Of

/-!
# Refinement of Lemma 4.1, part 9: the contract of `Lemma41Spec`, and locality of the table

* `tableDec_local`: the decoded grade table is stable under memory changes above the bound of
  the up-phase data (`gradeCtx O`);
* `l41_meetsH_spec`: for a merge program meeting `MergeMeets` with the shooter and cutter costs
  of `ShootCutSpec` (`scF κ`, `scG κ`, `cutGran`), the template `l41S hook` meets the contract of
  `Lemma41Spec` with the cost `(lvK (κM 4) κ + 400) (lemma41Nat λ + 1)` and the log property
  `L41Good` (as in `L41.lemma41_of`).
-/

namespace Chazelle.Refinement

open Machine Machine.Stmt Programs Chazelle Chazelle.Core Chazelle.Core.L41 Chazelle.Merge

@[expose] public section

set_option maxHeartbeats 16000000 in
/-- **The decoded table is local**: it only reads memory below the bound of the up-phase data. -/
theorem tableDec_local {O : OracleIface} {P : Polygon} {m m' : ℕ → ℕ} {h A : ℕ}
    {T : ℕ → ℕ → Set (Set Point)} (hX : (gradeCtx O).holds P m h A)
    (he : ∀ a, a < A → m' a = m a) (hT : TableDec P m h T) : TableDec P m' h T := by
  have hR : Robust A m (fun m' => GradeRaw O P m' h A) := hX
  have hG := hR.holds
  have h0 : h < A := le_lt hR (x := h) (v := topGrade P.n + 1) fun m' _ hm' => hm'.1
  intro g i hg hi
  rw [he h h0] at hg
  have hΛ : 0 < m h := by omega
  have h2 : h + 2 < A := bound3_lt hR (p := h + 2) (u := 0) (w := 3 * 0) fun m' he' hm' => by
    obtain ⟨-, -, -, -, hwf, -⟩ := hm'.2.2.2 0 0 (by rw [he' h h0]; exact hΛ)
      (by unfold gradeCount; omega)
    have := hwf.1; omega
  have hgi : ∀ m'' : ℕ → ℕ, (∀ a, a < A → m'' a = m a) → g < m'' h := fun m'' he' => by
    rw [he' h h0]; exact hg
  have hTg : m (h + 2) + g < A := bound2_lt hR (p := m (h + 2) + g) (u := 3 * i)
    fun m'' he' hm' => by
      obtain ⟨-, -, -, -, hwf, -⟩ := hm'.2.2.2 g i (hgi m'' he') hi
      have := hwf.1; rw [he' _ h2] at this; omega
  have hO : m (m (h + 2) + g) + 3 * i + 2 < A := ptr_lt hR (y := 2) (v := gradeGran g)
    fun m'' he' hm' => by
      obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, e3⟩ := hm'.2.2.2 g i (hgi m'' he') hi
      rw [he' _ h2, he' _ hTg] at e3; exact e3
  obtain ⟨-, -, N, -, -, -, -, -, -, -, hN, -⟩ := hG.2.2.2 g i hg hi
  have hD := hT g i hg hi
  rw [he _ h2, he _ hTg, he _ (by omega)]
  exact NodeD.agree hN hD he

set_option maxHeartbeats 16000000 in
/-- **Lemma 4.1 for the template, with the cost of `Lemma41Spec`.** -/
theorem l41_meetsH_spec {O : OracleIface} {sM : Stmt} {κM : ℕ → ℕ} {κ : ℕ}
    (hMM : MergeMeets sM κM (scF κ) (scG κ) cutGran (gradeCtx O) OkModel)
    {Step : Polygon → Alg.MergeEv → Prop}
    (hStep : ∀ P W c₀ c₁ k₀ ev, MergePre (gradeCtx O) OkModel P W c₀ → Exec P W sM c₀ c₁ k₀ →
      ObsIO P (c₀, c₁) ev → Step P ev) :
    MeetsH (callsOf sM) (l41S hook) l41Bands (L41Pre O) L41Post
      (fun _ c => (lvK (κM 4) κ + 400) * (lemma41Nat (rd c bL41 3) + 1)) (L41Good Step) := by
  refine l41_meetsH hMM (scF_mono κ) (scG_mono κ) cutGran_mono hStep ?_
  rintro P W c ⟨-, -, -, -, h7, -, hL1, hL2⟩
  have e : l41Big κM (scF κ) (scG κ) cutGran (rd c bL41 3) (rd c bL41 1) (rd c bL41 2) =
      l41Big (fun _ => κM 4) (scF κ) (scG κ) cutGran (rd c bL41 3) (rd c bL41 1)
        (rd c bL41 2) := rfl
  rw [e]
  exact l41Big_le (κM 4) κ h7 hL1 hL2

end

end Chazelle.Refinement
