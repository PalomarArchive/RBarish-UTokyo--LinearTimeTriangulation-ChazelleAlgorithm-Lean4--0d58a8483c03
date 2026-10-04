module

public import Chazelle.Refinement.UpGrade

/-!
# Refinement of the up phase, part 7: all grades

`gradesL_log`: under the hypotheses of `Up.gradesL_exec`, every observed run of the grade loop
processes grades `0 … p` as the model does: the log decodes into the merges of all chains, grade
by grade, and the final grade record holds the model's table (`Alg.UpStep` for every chain).
-/

namespace Chazelle.Refinement

open Machine Machine.Stmt Programs Chazelle Chazelle.Core Chazelle.Core.L41 Chazelle.Core.Up

@[expose] public section

theorem gradesL_fill {sB sG sP : Stmt} (hsB : NoHook sB) (hsG : NoHook sG) (hsP : NoHook sP)
    (sLt sM : Stmt) :
    (gradesL sB sLt sG sP).fill sM = gradesL sB (sLt.fill sM) sG sP := by
  simp only [gradesL, fill_whileLtN, gradeB_fill hsB hsG hsP]

section proofs

variable {O : OracleIface} {P : Polygon} {W : ℕ}

set_option maxHeartbeats 64000000 in
/-- **All grades, observed.** -/
theorem gradesL_log {Step : Polygon → Alg.MergeEv → Prop}
    {sB sLt sG sM : Stmt} (hsB : NoHook sB) (hsG : NoHook sG) (hsP : NoHook O.prep)
    {κB κL : ℕ} {κG : ℕ → ℕ}
    (hB : BruteM sB κB) (hL : L41M O (sLt.fill sM) κL) (hGr : GranM sG κG)
    (hLlog : L41LogH O Step sLt sM κL)
    (hV : O.Valid) (hG : GoodEnv P)
    (hWh : hostWords P.n ≤ W) (hn : 2 ≤ P.n) {c : Config} (hw : WordsBounded W c)
    {h hp R S D : ℕ} (hI : GradeInv O P c 0 h hp R S D)
    (hW : c.nreg ALLOC + upT κB κL κG O.κ P.n ≤ W)
    {c' : Config} {k : ℕ} {L : List Call}
    (e : ExecH P W (Exec P W sM) (gradesL sB sLt sG O.prep) c c' k L) :
    ∃ (T : ℕ → ℕ → Set (Set Point)) (E : ℕ → ℕ → List Alg.MergeEv),
      (∀ g i, g ≤ topGrade P.n → i < gradeCount P.n g →
        Alg.UpStep (Step P) (Qof P) T g i (E g i)) ∧
      LogDec P (L.map Call.io) (upMergesUpTo P.n (topGrade P.n + 1) E) ∧
      Robust (c'.nreg ALLOC) c'.nmem (fun m => TableDec P m (c'.nreg 170005) T) := by
  set p := topGrade P.n with hp_def
  set F := gT κB κL κG O.κ P.n with hF
  obtain ⟨A0, hA0⟩ : ∃ A0, c.nreg ALLOC = A0 := ⟨_, rfl⟩
  rw [hA0] at hW
  have hWn : P.n + 3 ≤ W := by unfold hostWords at hWh; omega
  let I : Config → List (Config × Config) → Prop := fun c' l => ∃ g h' R' T E, g ≤ p + 1 ∧
    WordsBounded W c' ∧
    GradeInv O P c' g h' hp R' S D ∧ A0 ≤ c'.nreg ALLOC ∧
    c'.nreg ALLOC ≤ A0 + ∑ j ∈ Finset.range g, F j ∧
    (∀ g' i, g' < g → i < gradeCount P.n g' → Alg.UpStep (Step P) (Qof P) T g' i (E g' i)) ∧
    LogDec P l (upMergesUpTo P.n g E) ∧
    Robust (c'.nreg ALLOC) c'.nmem (fun m => TableDec P m (c'.nreg 170005) T)
  have hI0 : I c [] := by
    refine ⟨0, h, R, fun _ _ => ∅, fun _ _ => [], by omega, hw, hI, by omega, by simp [hA0],
      fun g' i hg' _ => absurd hg' (Nat.not_lt_zero _), List.Forall₂.nil, ?_⟩
    rw [hI.1.r05]
    intro m hm g' i hg' _
    have hM := hI.2.2.2.2.2.2.2.2.2.2
    obtain ⟨hT0, hmh0, -⟩ := hM.holds
    obtain ⟨-, -, -, -, -, ⟨hh4, -, -⟩, -⟩ := hT0
    rw [hm h (by omega), hmh0] at hg'
    exact absurd hg' (Nat.not_lt_zero _)
  have hsplit : ∀ g, g < p + 1 → ∑ j ∈ Finset.Ico g (p + 1), F j =
      F g + ∑ j ∈ Finset.Ico (g + 1) (p + 1), F j := fun g hg =>
    Finset.sum_eq_sum_Ico_succ_bot hg F
  have htot : ∀ g, g ≤ p + 1 → ∑ j ∈ Finset.range g, F j + ∑ j ∈ Finset.Ico g (p + 1), F j =
      upT κB κL κG O.κ P.n := fun g hg => by
    unfold upT; rw [← hp_def, ← hF, Finset.range_eq_Ico, Finset.sum_Ico_consecutive _ (by omega) hg,
      Finset.range_eq_Ico]
  have hstep : ∀ c₀ l c₁ k₁ L₁, I c₀ l → c₀.nreg 170007 < c₀.nreg 170006 →
      ExecH P W (Exec P W sM) (gradeB sB sLt sG O.prep) c₀ c₁ k₁ L₁ →
      I c₁ (l ++ L₁.map Call.io) := by
    rintro c2 l c3 k3 L3 ⟨g, h2, R2, T, E, hgp, hw2, hI2, a1, a2, hS, hlg, hTD⟩ htest e3
    rw [hI2.1.r07, hI2.2.2.2.2.1] at htest
    have hg : g ≤ p := by omega
    have hsum := htot g (by omega)
    have hs := hsplit g htest
    have hFg : F g = gradeC κB κL κG O.κ P.n g + stepB κB κL κG O.κ g + 10 := rfl
    have e3' : Exec P W (gradeB sB (sLt.fill sM) sG O.prep) c2 c3 k3 := by
      rw [← gradeB_fill hsB hsG hsP]; exact e3.erase
    obtain ⟨c3', k3', h3, R3, e3'', hk3, hw3, b1, b2, hI3, -⟩ :=
      gradeB_exec (O := O) hB hL hGr hV hG hWh hn hw2 hI2 hg (by omega)
        (by have := gradeGran_succ_le hn hg; unfold hostWords at hWh; omega)
    obtain ⟨rfl, rfl⟩ := e3'.det e3''
    rw [hI2.1.r05] at hTD
    obtain ⟨Tg, Eg, hsteps, hlogg, hTD3⟩ :=
      gradeB_log hsB hsG hsP hB hL hGr hLlog hV hG hWh hn hw2 hI2 hg (by omega)
        (by have := gradeGran_succ_le hn hg; unfold hostWords at hWh; omega) hTD e3
    refine ⟨g + 1, h3, R3, fun g' i => if g' = g then Tg i else T g' i,
      fun g' => if g' = g then Eg else E g', by omega, hw3, hI3, by omega, ?_, ?_, ?_, hTD3⟩
    · rw [Finset.sum_range_succ]; omega
    · intro g' i hg' hi
      have hcongr : ∀ g'' i', g'' < g' → (fun g' i => if g' = g then Tg i else T g' i) g'' i' =
          T g'' i' := fun g'' i' h'' => by simp [show g'' ≠ g by omega]
      rw [upStep_iff]
      rcases Nat.lt_or_ge g' g with h1 | h1
      · simp only [show g' ≠ g by omega, ite_false]
        exact (upStep_iff.mp (hS g' i h1 hi)).congr hcongr
      · have hgg : g' = g := by omega
        subst hgg
        simp only [ite_true]
        exact (hsteps i hi).congr hcongr
    · rw [upMergesUpTo_succ]
      exact hlg.append hlogg
  obtain ⟨⟨g, h', R', T, E, hgp, hw', hI', -, -, hS, hlg, hTD⟩, htest⟩ :=
    ExecH.whileLtN_log (P := P) (W := W) (R := Exec P W sM) (a := 170007) (b := 170006)
      (body := gradeB sB sLt sG O.prep) I hstep k e hI0
  have hgp' : g = p + 1 := by rw [hI'.1.r07, hI'.2.2.2.2.1] at htest; omega
  subst hgp'
  exact ⟨T, E, fun g i hg hi => hS g i (by omega) hi, by simpa using hlg, hTD⟩

end proofs

end

end Chazelle.Refinement
