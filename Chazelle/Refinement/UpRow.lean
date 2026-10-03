module

public import Chazelle.Refinement.UpChain

/-!
# Refinement of the up phase, part 5: the row of a grade

`rowS_log`: under the hypotheses of `Up.rowS_exec`, after every run of `rowS` the row of grade
`g` at `R'` holds the submaps of the cells (`CellsD`): the normal form of entry `i` decodes to
`Tg i` (robustly below the end of the row).
-/

namespace Chazelle.Refinement

open Machine Machine.Stmt Programs Chazelle Chazelle.Core Chazelle.Core.L41 Chazelle.Core.Up

@[expose] public section

/-- **The submaps of a row** at `R'` (`cnt` entries of three words, the normal form second). -/
def RowD (P : Polygon) (g : ℕ) (Tg : ℕ → Set (Set Point)) (m : ℕ → ℕ) (R' cnt : ℕ) : Prop :=
  ∀ i, i < cnt → NodeD P m (m (R' + 3 * i + 1)) (gradeStart g i) (gradeLen P.n g i) (Tg i)

theorem noHook_rowBody : NoHook rowBody := NoHook.of_hookFreeB (by decide)
theorem noHook_rowS : NoHook rowS := NoHook.of_hookFreeB (by decide)

section proofs

variable {O : OracleIface} {P : Polygon} {W : ℕ}

set_option maxHeartbeats 32000000 in
/-- **The row holds the submaps of the cells.** -/
theorem rowS_log {c : Config} (hw : WordsBounded W c) {hp g x cnt R' : ℕ}
    (hA : c.nreg ALLOC = R') (h08 : c.nreg 170008 = cnt) (h18 : c.nreg 170018 = x)
    (h20 : c.nreg 170020 = 1) (h21 : c.nreg 170021 = 2) (h22 : c.nreg 170022 = 3)
    (h29 : c.nreg 170029 = 0)
    (hC : Robust R' c.nmem fun m => Cells O P m R' hp g x cnt)
    (hW : R' + 3 * cnt + 3 ≤ W)
    {Tg : ℕ → Set (Set Point)} (hCD : Robust R' c.nmem fun m => CellsD P g Tg m x cnt)
    {c' : Config} {k : ℕ} (e : Exec P W rowS c c' k) :
    Robust (R' + 3 * cnt) c'.nmem fun m => RowD P g Tg m R' cnt := by
  have hAl : ALLOC = 9999 := rfl
  have eH := ExecH.ofExec_noHook (R := fun _ _ _ => False) noHook_rowS e
  unfold rowS at eH
  obtain ⟨c1, k1, k2, L1, L2, x1, x2, -, -⟩ := eH.seqInv
  obtain ⟨e1, -⟩ := ExecH.closedExec (NoHook.of_hookFreeB (by decide)) x1
  obtain ⟨c1', k1', e1', hk1, hw1, i40, i41, i42, i44, fr1, hm1, hrr1, hrm1, ho1⟩ : ∃ c1 k1,
      Exec P W (block [.copyN 170044 9999, .copyN 170040 170008, .copyN 170042 170018,
        .addN 170045 170008 170008, .addN 170045 170045 170008, .addN 170041 170044 170045])
        c c1 k1 ∧ k1 = 6 ∧ WordsBounded W c1 ∧ c1.nreg 170040 = cnt ∧
      c1.nreg 170041 = R' + 3 * cnt ∧ c1.nreg 170042 = x ∧ c1.nreg 170044 = R' ∧
      (∀ r, ¬ RowRG r → c1.nreg r = c.nreg r) ∧ c1.nmem = c.nmem ∧ c1.rreg = c.rreg ∧
      c1.rmem = c.rmem ∧ c1.output = c.output := by
    rw [hAl] at hA
    exec_block
    all_goals try (config_simp; (try simp only [hA, h08]); omega)
    refine ⟨rfl, ‹_›, by config_simp; exact h08, by config_simp; simp only [hA, h08]; omega,
      by config_simp; exact h18, by config_simp; exact hA, fun r hr => ?_, rfl, rfl, rfl, rfl⟩
    unfold RowRG at hr
    simp only [Config.nreg_mk]
    repeat (rw [Machine.upd_other _ _ _ (by omega)])
  obtain ⟨rfl, -⟩ := e1.det e1'
  have g1 : ∀ r, ¬ RowRG r → c1.nreg r = c.nreg r := fr1
  have c1A : c1.nreg ALLOC = R' := by rw [g1 _ (by unfold RowRG; rw [hAl]; omega)]; exact hA
  have c20 : ∀ c' : Config, (∀ r, ¬ RowRG r → r ≠ ALLOC → c'.nreg r = c1.nreg r) →
      c'.nreg 170020 = 1 ∧ c'.nreg 170021 = 2 ∧ c'.nreg 170022 = 3 ∧ c'.nreg 170029 = 0 :=
    fun c' h => by
      refine ⟨?_, ?_, ?_, ?_⟩ <;>
        rw [h _ (by unfold RowRG; omega) (by rw [hAl]; omega), g1 _ (by unfold RowRG; omega)] <;>
        assumption
  let I : Config → List (Config × Config) → Prop := fun c' _ => ∃ j, j ≤ cnt ∧
    WordsBounded W c' ∧
    c'.nreg 170040 = j ∧ c'.nreg 170041 = R' + 3 * j ∧ c'.nreg ALLOC = R' + 3 * (cnt - j) ∧
    (Robust R' c.nmem fun m => Cells O P m R' hp g (c'.nreg 170042) j ∧
      CellsD P g Tg m (c'.nreg 170042) j) ∧
    (∀ i, j ≤ i → i < cnt → Robust R' c.nmem fun m =>
      NodeD P m (c'.nmem (R' + 3 * i + 1)) (gradeStart g i) (gradeLen P.n g i) (Tg i)) ∧
    (∀ a, (a < R' + 3 * j ∨ R' + 3 * cnt ≤ a) → c'.nmem a = c.nmem a) ∧
    (∀ r, ¬ RowRG r → r ≠ ALLOC → c'.nreg r = c1.nreg r)
  have hI1 : I c1 ([] : List (Config × Config)) := ⟨cnt, le_rfl, hw1, i40, i41, by rw [c1A]; simp,
    by rw [i42]; exact fun m hm => ⟨hC m hm, hCD m hm⟩, fun i h1 h2 => absurd h2 (by omega),
    fun a _ => by rw [hm1], fun _ _ _ => rfl⟩
  have hstep : ∀ c₀ l c₂ k₀ L₀, I c₀ l → c₀.nreg 170029 < c₀.nreg 170040 →
      ExecH P W (fun _ _ _ => False) rowBody c₀ c₂ k₀ L₀ → I c₂ (l ++ L₀.map Call.io) := by
    rintro c2 l c3 k3 L3 ⟨j, hj, hw2, j40, j41, jA, hCj, hE, hmem, fr⟩ htest e3
    obtain ⟨e3', -⟩ := ExecH.closedExec noHook_rowBody e3
    obtain ⟨k20, k21, k22, k29⟩ := c20 c2 fr
    rw [k29, j40] at htest
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    have hx4 : c2.nreg 170042 + 4 ≤ R' := (hCj.holds).1.1
    obtain ⟨c3', k3', e3'', hk3, hw3, l40, l41, l42, lA, w0, w1, w2, mw, fr3, hrr3, hrm3, ho3⟩ :=
      rowBody_exec (P := P) hw2 j40 j41 rfl rfl k20 k21 k22 (by omega) (by omega)
        (by omega) (by rw [jA]; omega) (by omega)
    obtain ⟨rfl, -⟩ := e3'.det e3''
    have e3e : R' + 3 * (j' + 1) - 3 = R' + 3 * j' := by omega
    rw [e3e] at l41 w0 w1 w2 mw
    have r1 : c2.nmem (c2.nreg 170042 + 1) = c.nmem (c2.nreg 170042 + 1) :=
      hmem _ (Or.inl (by omega))
    have r3 : c2.nmem (c2.nreg 170042 + 3) = c.nmem (c2.nreg 170042 + 3) :=
      hmem _ (Or.inl (by omega))
    refine ⟨j', by omega, hw3, l40, l41, by rw [lA, jA]; omega, ?_, ?_,
      fun a ha => by rw [mw a (by omega), hmem a (by omega)],
      fun r h1 h2 => by
        rw [fr3 r (fun h => h1 (by unfold RowBRG at h; unfold RowRG; omega)) h2, fr r h1 h2]⟩
    · rw [l42, r3]
      intro m hm
      obtain ⟨h1, h2⟩ := hCj m hm
      have a1 := h1.2.2
      have a2 := h2.2
      rw [hm (c2.nreg 170042 + 3) (by omega)] at a1 a2
      exact ⟨a1, a2⟩
    · intro i h1 h2
      rcases Nat.lt_or_ge i (j' + 1) with h3 | h3
      · have hi : i = j' := by omega
        subst hi
        rw [w1, r1]
        intro m hm
        have := (hCj m hm).2.1
        rwa [hm (c2.nreg 170042 + 1) (by omega)] at this
      · have := hE i h3 h2
        rw [mw (R' + 3 * i + 1) (Or.inr (by omega))]
        exact this
  obtain ⟨⟨j, hj, hw', j40, j41, jA, hCj, hE, hmem, fr⟩, htest⟩ :=
    ExecH.whileLtN_log (P := P) (W := W) (R := fun _ _ _ => False) (a := 170029) (b := 170040)
      (body := rowBody) I hstep k2 x2 (l := []) hI1
  have hj0 : j = 0 := by
    obtain ⟨-, -, -, k29⟩ := c20 c' fr
    rw [k29, j40] at htest; omega
  subst hj0
  intro m hm i hi
  have hD := hE i (by omega) hi
  have hmc : ∀ a, a < R' → m a = c.nmem a := fun a ha =>
    (hm a (by omega)).trans (hmem a (Or.inl (by omega)))
  rw [hm (R' + 3 * i + 1) (by omega)]
  exact hD m hmc

end proofs

end

end Chazelle.Refinement
