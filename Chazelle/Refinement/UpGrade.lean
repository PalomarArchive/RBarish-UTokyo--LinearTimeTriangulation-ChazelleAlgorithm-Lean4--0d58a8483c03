module

public import Chazelle.Refinement.UpRow

/-!
# Refinement of the up phase, part 6: one grade

`gradeB_log`: under the hypotheses of `Up.gradeB_exec`, every observed run of one grade `g`
processes its chains as the model does (`ChainStep` for each chain, merges in chain order), and
the new grade record (handle in `170005`) holds the table extended by the submaps of grade `g`.
-/

namespace Chazelle.Refinement

open Machine Machine.Stmt Programs Chazelle Chazelle.Core Chazelle.Core.L41 Chazelle.Core.Up

@[expose] public section

theorem noHook_recA : NoHook recA := NoHook.of_hookFreeB (by decide)
theorem noHook_copyL : NoHook copyL := NoHook.of_hookFreeB (by decide)
theorem noHook_recB : NoHook Up.recB := NoHook.of_hookFreeB (by decide)
theorem noHook_gamS : NoHook gamS := NoHook.of_hookFreeB (by decide)

theorem gradeB_fill {sB sG sP : Stmt} (hsB : NoHook sB) (hsG : NoHook sG) (hsP : NoHook sP)
    (sLt sM : Stmt) :
    (gradeB sB sLt sG sP).fill sM = gradeB sB (sLt.fill sM) sG sP := by
  simp only [gradeB, fill_seq, chainsL_fill hsB hsG hsP, noHook_rowS.fill_eq,
    noHook_recA.fill_eq, noHook_copyL.fill_eq, noHook_recB.fill_eq, noHook_gamS.fill_eq]

section proofs

/-- The new grade record holds the old table and the new row. -/
theorem tab_next {P : Polygon} {m : ℕ → ℕ} {h h' g A1 : ℕ} {T : ℕ → ℕ → Set (Set Point)}
    {Tg : ℕ → Set (Set Point)}
    (e0 : m h' = g + 1) (e2 : m (h' + 2) = h' + 4)
    (et : ∀ j, j < g → m (h' + 4 + j) = m (m (h + 2) + j)) (eg : m (h' + 4 + g) = A1)
    (hmh : m h = g) (hT : TableDec P m h T) (hR : RowD P g Tg m A1 (gradeCount P.n g)) :
    TableDec P m h' (fun g' i => if g' = g then Tg i else T g' i) := by
  intro g' i hg' hi
  rw [e0] at hg'
  rw [e2]
  rcases Nat.lt_or_ge g' g with h1 | h1
  · rw [et g' h1]
    simp only [show g' ≠ g by omega, ite_false]
    exact hT g' i (by rw [hmh]; exact h1) hi
  · have hgg : g' = g := by omega
    subst hgg
    simp only [ite_true]
    rw [eg]
    exact hR i hi


variable {O : OracleIface} {P : Polygon} {W : ℕ}

set_option maxHeartbeats 64000000 in
/-- **One grade, observed.** -/
theorem gradeB_log {Step : Polygon → Alg.MergeEv → Prop}
    {sB sLt sG sM : Stmt} (hsB : NoHook sB) (hsG : NoHook sG) (hsP : NoHook O.prep)
    {κB κL : ℕ} {κG : ℕ → ℕ}
    (hB : BruteM sB κB) (hL : L41M O (sLt.fill sM) κL) (hGr : GranM sG κG)
    (hLlog : L41LogH O Step sLt sM κL)
    (hV : O.Valid) (hG : GoodEnv P)
    (hWh : hostWords P.n ≤ W) (hn : 2 ≤ P.n) {c : Config} (hw : WordsBounded W c)
    {g h hp R S D : ℕ} (hI : GradeInv O P c g h hp R S D) (hg : g ≤ topGrade P.n)
    (hW : c.nreg ALLOC + gradeC κB κL κG O.κ P.n g + stepB κB κL κG O.κ g + 8 ≤ W)
    (hWγ : gradeGran (g + 1) + g + 3 ≤ W)
    {T : ℕ → ℕ → Set (Set Point)} (hTD : Robust (c.nreg ALLOC) c.nmem fun m => TableDec P m h T)
    {c' : Config} {k : ℕ} {L : List Call}
    (e : ExecH P W (Exec P W sM) (gradeB sB sLt sG O.prep) c c' k L) :
    ∃ (Tg : ℕ → Set (Set Point)) (Eg : ℕ → List Alg.MergeEv),
      (∀ i, i < gradeCount P.n g → ChainStep (Step P) (Qof P) T g i (Eg i) (Tg i)) ∧
      LogDec P (L.map Call.io) ((List.range (gradeCount P.n g)).flatMap Eg) ∧
      Robust (c'.nreg ALLOC) c'.nmem
        (fun m => TableDec P m (c'.nreg 170005) (fun g' i => if g' = g then Tg i else T g' i)) := by
  have hAl : ALLOC = 9999 := rfl
  have hWn : P.n + 3 ≤ W := by unfold hostWords at hWh; omega
  have hW128 : 128 * P.n + 8 ≤ W := by unfold hostWords at hWh; omega
  obtain ⟨hu, i00, i02, i03, i06, i09, i15, i16, i35, i36, hM⟩ := hI
  obtain ⟨A, hA⟩ : ∃ A, c.nreg ALLOC = A := ⟨_, rfl⟩
  rw [hA] at hM hW hTD
  obtain ⟨hT0, hmh0, hR0, hS0, hD0⟩ := hM.holds
  obtain ⟨-, hSet, hHalf, -, -, ⟨hh4, hSA, hDA⟩, hTA, -, -⟩ := hT0
  rw [hS0] at hSet hSA
  rw [hD0] at hHalf hDA
  rw [hmh0] at hTA
  have h2g := two_pow_le_of_le_top hn hg
  set cnt := gradeCount P.n g with hcnt
  set K := stepB κB κL κG O.κ g with hK
  have hcntn : cnt ≤ P.n := by
    rw [hcnt]; unfold gradeCount; have := Nat.div_le_self (P.n - 2) (2 ^ g); omega
  unfold gradeC at hW
  rw [← hcnt, ← hK] at hW
  clear_value K
  -- invert the template
  unfold gradeB at e
  obtain ⟨c1, k1, kr1, L1, Lr1, x1, y1, -, hL1⟩ := e.seqInv
  obtain ⟨c2, k2, kr2, L2, Lr2, x2, y2, -, hL2⟩ := y1.seqInv
  obtain ⟨c3, k3, kr3, L3, Lr3, x3, y3, -, hL3⟩ := y2.seqInv
  obtain ⟨c4, k4, kr4, L4, Lr4, x4, y4, -, hL4⟩ := y3.seqInv
  obtain ⟨c5, k5, k6, L5, L6, x5, x6, -, hL5⟩ := y4.seqInv
  obtain ⟨e2, rfl⟩ := ExecH.closedExec noHook_rowS x2
  obtain ⟨e3, rfl⟩ := ExecH.closedExec noHook_recA x3
  obtain ⟨e4, rfl⟩ := ExecH.closedExec noHook_copyL x4
  obtain ⟨e5, rfl⟩ := ExecH.closedExec noHook_recB x5
  obtain ⟨e6, rfl⟩ := ExecH.closedExec noHook_gamS x6
  have hLog : L.map Call.io = L1.map Call.io := by subst hL1 hL2 hL3 hL4 hL5; simp
  rw [hLog]
  -- the chains
  have hMc : Robust A c.nmem fun m => ChainMem O P m h hp g R (c.nreg 170018) 0 A :=
    robust_of hM le_rfl fun m h' => ⟨h'.1, h'.2.1, h'.2.2.1, trivial⟩
  have hb1 : A + (cnt + 1) * (K + 8) ≤ W := by
    have e : (cnt + 1) * (K + 8) = cnt * (K + 8) + (K + 8) := by ring
    have := Nat.mul_le_mul_left cnt (show K + 8 ≤ K + 19 by omega)
    omega
  have e1' : Exec P W (chainsL sB (sLt.fill sM) sG O.prep) c c1 k1 := by
    rw [← chainsL_fill hsB hsG hsP]; exact x1.erase
  obtain ⟨c1', k1', e1'', hk1, hw1, a11, a12, hu1, hM1, m1, r1, o1, f1, ff1⟩ :=
    chainsL_exec (O := O) hB hL hGr hV hG hWh hn hw hu hA i15 i16 rfl i35 i36 h2g hMc
      (by rw [← hK]; exact hb1)
  obtain ⟨rfl, rfl⟩ := e1'.det e1''
  obtain ⟨Tg, Eg, hsteps, hlog, hTD1, hCD1⟩ :=
    chainsL_log hsB hsG hsP hB hL hGr hLlog hV hG hWh hn hw hu hA i15 i16 rfl i35 i36 h2g hMc
      (by rw [← hK]; exact hb1) hTD x1
  have u1 : ∀ r, URegR r → c1.nreg r = c.nreg r := fun r hr =>
    f1 r hr.kept (by unfold URegR at hr; omega) (by unfold URegR at hr; omega)
      (by unfold URegR at hr; omega) (by unfold URegR at hr; omega)
      (by unfold URegR at hr; omega) (by unfold URegR at hr; omega)
  obtain ⟨A1, hA1⟩ : ∃ A1, c1.nreg ALLOC = A1 := ⟨_, rfl⟩
  rw [hA1] at a11 a12 hM1 hTD1 hCD1
  have hk1' : k1 ≤ cnt * (K + 2) + 2 := by rw [hK]; exact hk1
  have hKc := Nat.mul_le_mul_left cnt (show K + 2 ≤ K + 19 by omega)
  have hc19 : cnt * (K + 19) = cnt * (K + 2) + 17 * cnt := by ring
  -- the row
  obtain ⟨c2', k2', e2', hk2, hw2, A2e, a22, j44, hE2, m2, fr2, hrr2, hrm2, ho2⟩ :=
    rowS_exec (O := O) (P := P) (hp := hp) (g := g) hw1 hA1 hu1.r08 rfl hu1.r20 hu1.r21 hu1.r22
      hu1.r29 (robust_of hM1 le_rfl fun m h' => h'.2.2.2) (by omega)
  obtain ⟨rfl, -⟩ := e2.det e2'
  have hRow := rowS_log (O := O) (P := P) (hp := hp) (g := g) hw1 hA1 hu1.r08 rfl hu1.r20
    hu1.r21 hu1.r22 hu1.r29 (robust_of hM1 le_rfl fun m h' => h'.2.2.2) (by omega) hCD1 e2
  have u2 : ∀ r, URegR r → c2.nreg r = c1.nreg r := fun r hr =>
    fr2 r (by unfold URegR at hr; unfold RowRG; omega) (by unfold URegR at hr; rw [hAl]; omega)
  have hmc2 : ∀ a, a < A → c2.nmem a = c.nmem a := fun a ha => by
    rw [m2 a (Or.inl (by omega)), m1 a ha]
  have U2 : ∀ r, URegR r → c2.nreg r = c.nreg r := fun r hr => (u2 r hr).trans (u1 r hr)
  -- the header
  obtain ⟨c3', k3', e3', hk3, hw3, A3e, j51, j52, j56, j57, j50, w0, w1, w2, w3, m3, fr3, hrr3,
      hrm3, ho3⟩ :=
    recA_exec (P := P) (h := h) (g := g) hw2 A2e ((U2 170005 (by unfold URegR; omega)).trans hu.r05)
      ((U2 170007 (by unfold URegR; omega)).trans hu.r07)
      ((U2 170020 (by unfold URegR; omega)).trans hu.r20)
      ((U2 170021 (by unfold URegR; omega)).trans hu.r21)
      ((U2 170022 (by unfold URegR; omega)).trans hu.r22)
      ((U2 170025 (by unfold URegR; omega)).trans hu.r25)
      (by omega) (by omega) (by omega)
  obtain ⟨rfl, -⟩ := e3.det e3'
  have u3 : ∀ r, URegR r → c3.nreg r = c2.nreg r := fun r hr =>
    fr3 r (by unfold URegR at hr; unfold RecRG; omega) (by unfold URegR at hr; rw [hAl]; omega)
  -- the old rows
  have hT : c2.nmem (h + 2) + g ≤ A := by rw [hmc2 _ (by omega)]; omega
  obtain ⟨c4', k4', e4', hk4, hw4, A4e, a42, hcp, m4, fr4, hrr4, hrm4, ho4⟩ :=
    copyL_exec (P := P) hw3 j50
      (((u3 170007 (by unfold URegR; omega)).trans (U2 170007 (by unfold URegR; omega))).trans hu.r07)
      j57 j56 A3e
      (((u3 170020 (by unfold URegR; omega)).trans (U2 170020 (by unfold URegR; omega))).trans hu.r20)
      (by omega) (by omega) (by omega) (by omega)
  obtain ⟨rfl, -⟩ := e4.det e4'
  have u4 : ∀ r, URegR r → c4.nreg r = c.nreg r := fun r hr => by
    rw [fr4 r (by unfold URegR at hr; unfold CopyRG; omega) (by unfold URegR at hr; rw [hAl]; omega),
      u3 r hr, u2 r hr, u1 r hr]
  have hmc4 : ∀ a, a < A → c4.nmem a = c.nmem a := fun a ha => by
    rw [m4 a (Or.inl (by omega)), m3 a (Or.inl (by omega)), hmc2 a ha]
  -- the new row, the registers of the next grade
  set Q := (P.n - 2) / 2 ^ g with hQ
  clear_value Q
  have hQn : Q ≤ P.n := by rw [hQ]; have := Nat.div_le_self (P.n - 2) (2 ^ g); omega
  have hQ2 : c4.nmem (D + Q) = Q / 2 := by rw [hmc4 _ (by omega)]; exact hHalf Q hQn
  have hj44 : c4.nreg 170044 = A1 := by
    rw [fr4 _ (by unfold CopyRG; omega) (by rw [hAl]; omega),
      fr3 _ (by unfold RecRG; omega) (by rw [hAl]; omega)]; exact j44
  obtain ⟨c5', k5', e5', hk5, hw5, w5, A5e, j05, j12, j14, j19, j10, j09, j08, j07, j15, j16, j35,
      j36, m5, fr5, hrr5, hrm5, ho5⟩ :=
    recB_exec (P := P) (T' := A1 + 3 * cnt + 4) (g := g) (R' := A1) (h' := A1 + 3 * cnt)
      (cnt := cnt) (pg := 2 ^ g) (D := D) (Q := Q) (g1 := g + 1) hw4 A4e
      ((fr4 170056 (by unfold CopyRG; omega) (by rw [hAl]; omega)).trans j56)
      ((u4 170007 (by unfold URegR; omega)).trans hu.r07) hj44
      ((fr4 170051 (by unfold CopyRG; omega) (by rw [hAl]; omega)).trans j51)
      ((u4 170008 (by unfold URegR; omega)).trans hu.r08)
      ((u4 170010 (by unfold URegR; omega)).trans hu.r10)
      ((u4 170003 (by unfold URegR; omega)).trans i03)
      ((u4 170009 (by unfold URegR; omega)).trans i09)
      ((fr4 170052 (by unfold CopyRG; omega) (by rw [hAl]; omega)).trans j52)
      ((u4 170020 (by unfold URegR; omega)).trans hu.r20) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by rw [hQ2]; omega)
  obtain ⟨rfl, -⟩ := e5.det e5'
  have w5r : ∀ r, URegR r → ¬ RecBRG r → c5.nreg r = c.nreg r := fun r h1 h2 => by
    rw [fr5 r h2 (by unfold URegR at h1; rw [hAl]; omega), u4 r h1]
  have hSc : ∀ i, i ≤ topGrade P.n + 1 → c5.nmem (S + 2 + i) = 2 ^ i ∧
      c5.nmem (S + topGrade P.n + 4 + i) = Cost.ceilBeta i := fun i hi => by
    rw [m5 _ (by omega), m5 _ (by omega), hmc4 _ (by omega), hmc4 _ (by omega)]
    exact hSet.2.2.1 i hi
  obtain ⟨c6', k6', e6', hk6, hw6, j11, fr6, hm6, hrr6, hrm6, ho6⟩ :=
    gamS_exec (P := P) (S := S) (p := topGrade P.n) (g1 := g + 1) hw5
      ((w5r 170000 (by unfold URegR; omega) (by unfold RecBRG; omega)).trans i00)
      ((w5r 170002 (by unfold URegR; omega) (by unfold RecBRG; omega)).trans i02) j07
      ((w5r 170021 (by unfold URegR; omega) (by unfold RecBRG; omega)).trans hu.r21)
      ((w5r 170025 (by unfold URegR; omega) (by unfold RecBRG; omega)).trans hu.r25)
      (by omega) (by omega) hSc (by omega) (by omega) (by omega)
  obtain ⟨rfl, -⟩ := e6.det e6'
  have hA6 : c'.nreg ALLOC = A1 + 3 * cnt + 4 + g + 1 :=
    (fr6 ALLOC (Or.inl (by decide)) (by decide) (by decide) (by decide)).trans A5e
  have h05 : c'.nreg 170005 = A1 + 3 * cnt :=
    (fr6 170005 (Or.inr (by decide)) (by decide) (by decide) (by decide)).trans j05
  -- memory
  have mc62 : ∀ a, a < A1 + 3 * cnt → c'.nmem a = c2.nmem a := fun a ha => by
    rw [hm6, m5 a (by clear * - ha; omega), m4 a (Or.inl (by clear * - ha; omega)),
      m3 a (Or.inl ha)]
  have mc61 : ∀ a, a < A1 → c'.nmem a = c1.nmem a := fun a ha => by
    rw [mc62 a (by clear * - ha; omega), m2 a (Or.inl ha)]
  have mc63 : ∀ a, a < A1 + 3 * cnt + 4 → c'.nmem a = c3.nmem a := fun a ha => by
    rw [hm6, m5 a (by omega), m4 a (Or.inl ha)]
  refine ⟨Tg, Eg, hsteps, hlog, ?_⟩
  rw [hA6, h05]
  intro m hm
  have hm1 : ∀ a, a < A1 → m a = c1.nmem a := fun a ha =>
    (hm a (by clear * - ha; omega)).trans (mc61 a ha)
  have hmc : ∀ a, a < A → m a = c.nmem a := fun a ha =>
    (hm1 a (by clear * - ha a11; omega)).trans (m1 a ha)
  have e0 : m (A1 + 3 * cnt) = g + 1 :=
    (hm _ (by clear * -; omega)).trans ((mc63 _ (by clear * -; omega)).trans w0)
  have e2 : m (A1 + 3 * cnt + 2) = A1 + 3 * cnt + 4 :=
    (hm _ (by clear * -; omega)).trans ((mc63 _ (by clear * -; omega)).trans w2)
  have hh2 : h + 2 < A := by clear * - hh4; omega
  have hTc : c2.nmem (h + 2) = c.nmem (h + 2) := hmc2 _ hh2
  have hTA' : c.nmem (h + 2) + g ≤ A := hTA
  have et : ∀ j, j < g → m (A1 + 3 * cnt + 4 + j) = m (m (h + 2) + j) := fun j hj => by
    rw [hmc (h + 2) hh2, hmc (c.nmem (h + 2) + j) (by clear * - hj hTA'; omega),
      hm (A1 + 3 * cnt + 4 + j) (by clear * - hj; omega), hm6,
      m5 _ (by clear * - hj; omega), hcp j hj,
      m3 _ (Or.inl (by rw [hTc]; clear * - hj hTA' a11; omega)), hTc,
      hmc2 _ (by clear * - hj hTA'; omega)]
  have eg : m (A1 + 3 * cnt + 4 + g) = A1 :=
    (hm _ (by clear * -; omega)).trans (by rw [hm6]; exact w5)
  have hmh : m h = g := by rw [hmc h (by clear * - hh4; omega)]; exact hmh0
  exact tab_next e0 e2 et eg hmh (hTD1 m hm1)
    (hRow m (fun a ha => (hm a (by clear * - ha; omega)).trans (mc62 a ha)))

end proofs

end

end Chazelle.Refinement
