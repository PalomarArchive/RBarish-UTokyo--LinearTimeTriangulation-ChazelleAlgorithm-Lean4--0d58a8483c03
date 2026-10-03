module

public import Chazelle.Refinement.UpGrades

/-!
# Refinement of the up phase, part 8: the up phase observed

* `UpPreR`, `UpPostR`: the pre- and postcondition of `UpPhaseSpec`;
* `upS_prefix`: the runs and the facts after the prologue of `upS`, as in `Up.upPhase_of`;
* `upS_meets`: `upS sB sL sG O.prep` meets `UpPhaseSpec`'s contract for given packages (the body
  of `Up.upPhase_of`, with the packages as parameters);
* `UpGoodR`, `up_log`: every observed run of the template `upS sB sLt sG O.prep` logs the merges
  of a run of `Alg.UpRun` on `Qof P`, the final grade record (`coreReg 1`) holds its table, and
  the normal form in `coreReg 2` decodes to the submap of the top chain;
* `up_meetsH`: the template meets `UpPhaseSpec`'s contract with the log property `UpGoodR`.
-/

namespace Chazelle.Refinement

open Machine Machine.Stmt Programs Chazelle Chazelle.Core Chazelle.Core.L41 Chazelle.Core.Up

@[expose] public section

/-- The precondition of `UpPhaseSpec`. -/
def UpPreR : Polygon → ℕ → Config → Prop := fun P W c =>
  GoodEnv P ∧ P.n + 3 ≤ W ∧ Robust (c.nreg ALLOC) c.nmem
    fun m => SetupAt m (c.nreg (coreReg 0)) P.n (c.nreg ALLOC)

/-- The postcondition of `UpPhaseSpec X`. -/
def UpPostR (X : MemCtx) : Polygon → Config → Config → Prop := fun P c c' =>
  KeepsCore {0} c c' ∧
    X.holds P c'.nmem (c'.nreg (coreReg 1)) (c'.nreg ALLOC) ∧
    P.n - 1 ≤ X.cap P c'.nmem (c'.nreg (coreReg 1)) ∧
    ∃ C N, TopChain P C ∧ Robust (c'.nreg ALLOC) c'.nmem (fun m => NFAt m (c'.nreg (coreReg 2)) N) ∧
      IsCanonicalNF (chainModel C) (Qof P) N (topGran P.n) 4

/-- **The log property of the up phase**: the calls decode into the merges of a run of
`Alg.UpRun` on `Qof P`; the grade record in `coreReg 1` holds its table, and the normal form in
`coreReg 2` decodes to the submap of the top chain. -/
def UpGoodR (Step : Polygon → Alg.MergeEv → Prop) :
    Polygon → ℕ → Config → Config → List Call → Prop := fun P _ _ c' L =>
  ∃ T evs, Alg.UpRun (Step P) (Qof P) T evs ∧ LogDec P (L.map Call.io) evs ∧
    TableDec P c'.nmem (c'.nreg (coreReg 1)) T ∧
    NodeD P c'.nmem (c'.nreg (coreReg 2)) 0 (P.n - 1) (T (topGrade P.n) 0)

theorem noHook_initA : NoHook initA := NoHook.of_hookFreeB (by decide)
theorem noHook_halfS : NoHook halfS := NoHook.of_hookFreeB (by decide)
theorem noHook_initH : NoHook initH := NoHook.of_hookFreeB (by decide)
theorem noHook_initR : NoHook initR := NoHook.of_hookFreeB (by decide)
theorem noHook_outS : NoHook outS := NoHook.of_hookFreeB (by decide)

theorem upS_fill' {sB sG sP : Stmt} (hsB : NoHook sB) (hsG : NoHook sG) (hsP : NoHook sP)
    (sLt sM : Stmt) :
    (upS sB sLt sG sP).fill sM = upS sB (sLt.fill sM) sG sP := by
  simp only [upS, fill_seq, gradesL_fill hsB hsG hsP, noHook_initA.fill_eq,
    noHook_halfS.fill_eq, noHook_initH.fill_eq, noHook_initR.fill_eq, noHook_outS.fill_eq]

section proofs

variable {O : OracleIface} {P : Polygon} {W : ℕ}

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 8192 in
/-- **The prologue of the up phase**: the grade invariant at grade `0`. -/
theorem upS_prefix (hG : GoodEnv P) (hWn3 : P.n + 3 ≤ W) {c : Config} (hw : WordsBounded W c)
    (hSet : Robust (c.nreg ALLOC) c.nmem
      fun m => SetupAt m (c.nreg (coreReg 0)) P.n (c.nreg ALLOC))
    {K U : ℕ} (hbud : c.nreg ALLOC + (K + 300) * (P.n + 1) ≤ W) (hup : U ≤ K * P.n)
    : ∃ c1 c2 c3 c4 k1 k2 k3 k4 A2, Exec P W initA c c1 k1 ∧ Exec P W halfS c1 c2 k2 ∧
      Exec P W initH c2 c3 k3 ∧ Exec P W initR c3 c4 k4 ∧
      GradeInv O P c4 0 (A2 + 7) A2 0 (c.nreg (coreReg 0)) (c.nreg ALLOC) ∧
      WordsBounded W c4 ∧ k1 + (k2 + (k3 + k4)) ≤ 9 * P.n + 76 ∧
      c.nreg ALLOC ≤ c4.nreg ALLOC ∧ c4.nreg ALLOC ≤ c.nreg ALLOC + (k1 + (k2 + (k3 + k4))) ∧
      c4.nreg ALLOC + U ≤ W ∧ c4.nreg ALLOC + U + 2 + 3 + 9 * P.n + 76 ≤
        c.nreg ALLOC + (K + 300) * (P.n + 1) ∧
      (∀ a, a < c.nreg ALLOC → c4.nmem a = c.nmem a) ∧
      c4.rreg = c.rreg ∧ c4.rmem = c.rmem ∧ c4.output = c.output ∧
      (∀ r, (r < 10000 ∨ 250000 ≤ r ∨ r = 230000) → r ≠ ALLOC → c4.nreg r = c.nreg r) ∧
      HostAt c4.nmem A2 (Host.whole P.n) := by
  have hAl : ALLOC = 9999 := rfl
  have hn3 : 3 ≤ P.n := hG.1.1
  have hn : 2 ≤ P.n := by omega
  obtain ⟨A0, hA0⟩ : ∃ A0, c.nreg ALLOC = A0 := ⟨_, rfl⟩
  obtain ⟨S, hS0⟩ : ∃ S, c.nreg (coreReg 0) = S := ⟨_, rfl⟩
  rw [hA0, hS0] at hSet
  rw [hA0] at hbud ⊢
  rw [hS0]
  have hKn : (K + 300) * (P.n + 1) = K * P.n + K + 300 * P.n + 300 := by ring
  have hbud' : A0 + (K * P.n + K + 300 * P.n + 300) ≤ W := by
    rw [hKn] at hbud; exact hbud
  obtain ⟨sS0, sS1, sST, sSA⟩ := hSet.holds
  have h230 : c.nreg 230000 = S := hS0
  -- initA
  obtain ⟨c1, k1, e1, hk1, hw1, i20, i21, i22, i23, i25, i26, i29, i37, i00, i01, i02, i06, i28,
      fr1, hm1, hrr1, hrm1, ho1⟩ :=
    initA_exec (P := P) hw h230 sS1 (by omega) (by omega) (by omega) (by omega)
  have hA1 : c1.nreg ALLOC = A0 := by
    rw [fr1 _ (by rw [hAl]; unfold bandOf bUp; omega)]; exact hA0
  -- halfS
  obtain ⟨c2, k2, e2, hk2, hw2, j03, a21, a22, a23, hHalf, hm2, fr2, hrr2, hrm2, ho2⟩ :=
    halfS_exec (P := P) hw1 hA1 i01 i20 i21 (by omega)
  obtain ⟨A2, hA2⟩ : ∃ A2, c2.nreg ALLOC = A2 := ⟨_, rfl⟩
  rw [hA2] at a21 a22 a23
  -- initH
  obtain ⟨c3, k3, e3, hk3, hw3, A3e, j04, hH3, hm3, fr3, hrr3, hrm3, ho3⟩ :=
    initH_exec (P := P) hw2 hA2 (by omega) (by omega) (by omega) (by omega)
  have u3 : ∀ r, 170000 ≤ r → r < 170080 → ¬ HalfRG r → r ≠ 170004 →
      c3.nreg r = c1.nreg r := fun r a b h1 h2 => by
    rw [fr3 r (by unfold bandOf bL41; omega) h2 (by rw [hAl]; omega),
      fr2 r h1 (by rw [hAl]; omega)]
  -- initR
  obtain ⟨c4, k4, e4, hk4, hw4, r05, A4e, w0, w1, w2, w3, r07, r08, r09, r10, r11, r12, r14, r19,
      r15, r16, r35, r36, mw4, fr4, hrr4, hrm4, ho4⟩ :=
    initR_exec (P := P) (S := S) (D := A0) (n1 := P.n - 1) hw3 A3e
      (by rw [u3 _ (by omega) (by omega) (by unfold HalfRG; omega) (by omega)]; exact i00)
      (by rw [fr3 _ (by unfold bandOf bL41; omega) (by omega) (by rw [hAl]; omega)]; exact j03)
      (by rw [u3 _ (by omega) (by omega) (by unfold HalfRG; omega) (by omega)]; exact i28)
      (by rw [u3 _ (by omega) (by omega) (by unfold HalfRG; omega) (by omega)]; exact i20)
      (by rw [u3 _ (by omega) (by omega) (by unfold HalfRG; omega) (by omega)]; exact i21)
      (by rw [u3 _ (by omega) (by omega) (by unfold HalfRG; omega) (by omega)]; exact i22)
      (by rw [u3 _ (by omega) (by omega) (by unfold HalfRG; omega) (by omega)]; exact i25)
      (by rw [u3 _ (by omega) (by omega) (by unfold HalfRG; omega) (by omega)]; exact i29)
      (by omega) (by omega)
  have u4 : ∀ r, 170000 ≤ r → r < 170080 → ¬ HalfRG r → r ≠ 170004 → ¬ InitRRG r →
      c4.nreg r = c1.nreg r := fun r a b h1 h2 h3 => by
    rw [fr4 r h3 (by rw [hAl]; omega), u3 r a b h1 h2]
  have U : ∀ r, 170000 ≤ r → r < 170080 → ¬ HalfRG r → r ≠ 170004 → ¬ InitRRG r →
      ∀ v, c1.nreg r = v → c4.nreg r = v := fun r a b h1 h2 h3 v hv => (u4 r a b h1 h2 h3).trans hv
  have hI4 : GradeInv O P c4 0 (A2 + 7) A2 0 S A0 := by
    refine ⟨⟨U _ (by omega) (by omega) (by unfold HalfRG; omega) (by omega)
        (by unfold InitRRG; omega) _ i01,
      by rw [fr4 _ (by unfold InitRRG; omega) (by rw [hAl]; omega)]; exact j04, r05, r07,
      by rw [r08]; unfold gradeCount; simp; omega, by rw [r10, pow_zero],
      by rw [r11, gradeGran_zero], by rw [r12]; unfold gradeCount; simp; omega, r14,
      by rw [r19]; simp,
      U _ (by omega) (by omega) (by unfold HalfRG; omega) (by omega) (by unfold InitRRG; omega) _ i20,
      U _ (by omega) (by omega) (by unfold HalfRG; omega) (by omega) (by unfold InitRRG; omega) _ i21,
      U _ (by omega) (by omega) (by unfold HalfRG; omega) (by omega) (by unfold InitRRG; omega) _ i22,
      U _ (by omega) (by omega) (by unfold HalfRG; omega) (by omega) (by unfold InitRRG; omega) _ i23,
      U _ (by omega) (by omega) (by unfold HalfRG; omega) (by omega) (by unfold InitRRG; omega) _ i25,
      U _ (by omega) (by omega) (by unfold HalfRG; omega) (by omega) (by unfold InitRRG; omega) _ i26,
      U _ (by omega) (by omega) (by unfold HalfRG; omega) (by omega) (by unfold InitRRG; omega) _ i28,
      U _ (by omega) (by omega) (by unfold HalfRG; omega) (by omega) (by unfold InitRRG; omega) _ i29,
      U _ (by omega) (by omega) (by unfold HalfRG; omega) (by omega) (by unfold InitRRG; omega) _ i37⟩,
      U _ (by omega) (by omega) (by unfold HalfRG; omega) (by omega) (by unfold InitRRG; omega) _ i00,
      U _ (by omega) (by omega) (by unfold HalfRG; omega) (by omega) (by unfold InitRRG; omega) _ i02,
      by rw [fr4 _ (by unfold InitRRG; omega) (by rw [hAl]; omega),
        fr3 _ (by unfold bandOf bL41; omega) (by omega) (by rw [hAl]; omega)]; exact j03,
      U _ (by omega) (by omega) (by unfold HalfRG; omega) (by omega) (by unfold InitRRG; omega) _ i06,
      by rw [r09]; simp; omega, r15, r16, r35, r36, ?_⟩
    rw [A4e]
    intro m hm
    have m4 : ∀ a, a < A2 + 7 → m a = c3.nmem a := fun a ha =>
      (hm a (by omega)).trans (mw4 a (Or.inl ha))
    have m3 : ∀ a, a < A2 → m a = c2.nmem a := fun a ha =>
      (m4 a (by omega)).trans (hm3 a (Or.inl ha))
    have m0 : ∀ a, a < A0 → m a = c.nmem a := fun a ha => by
      rw [m3 a (by omega), hm2 a ha, hm1]
    have e0 : m (A2 + 7) = 0 := (hm _ (by omega)).trans w0
    have e1 : m (A2 + 7 + 1) = S := (hm _ (by omega)).trans w1
    have e2 : m (A2 + 7 + 2) = A2 + 7 + 4 := (hm _ (by omega)).trans w2
    have e3 : m (A2 + 7 + 3) = A0 := (hm _ (by omega)).trans w3
    obtain ⟨t0, t1, t2, t3⟩ := hSet m (fun a ha => m0 a ha)
    refine ⟨⟨by rw [e0]; omega, by rw [e1]; exact ⟨t0, t1, t2, le_refl _⟩,
      fun x hx => by rw [e3, m3 _ (by omega)]; exact hHalf x hx,
      L41.hostAt_agree hH3 rfl (by omega) m4, by omega,
      ⟨by omega, by rw [e1]; omega, by rw [e3]; omega⟩, by rw [e2, e0]; try omega,
      fun g hg => by rw [e0] at hg; exact absurd hg (Nat.not_lt_zero g),
      fun g i hg _ => by rw [e0] at hg; exact absurd hg (Nat.not_lt_zero g)⟩,
      e0, fun h => by omega, e1, e3⟩
  refine ⟨c1, c2, c3, c4, k1, k2, k3, k4, A2, e1, e2, e3, e4, hI4, hw4, by omega, by omega, by omega, by omega, by omega,
    fun a ha => by rw [mw4 a (Or.inl (by omega)), hm3 a (Or.inl (by omega)), hm2 a ha, hm1],
    by rw [hrr4, hrr3, hrr2, hrr1], by rw [hrm4, hrm3, hrm2, hrm1], by rw [ho4, ho3, ho2, ho1],
    fun r hr h2 => ?_, L41.hostAt_agree hH3 rfl (by omega) fun a ha => mw4 a (Or.inl ha)⟩
  rw [fr4 r (by unfold InitRRG; omega) h2, fr3 r (by unfold bandOf bL41; omega) (by omega) h2,
    fr2 r (by unfold HalfRG; omega) h2, fr1 r (by unfold bandOf bUp; omega)]

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 8192 in
/-- **The up phase meets its contract** for given packages (the body of `Up.upPhase_of`). -/
theorem upS_meets (hV : O.Valid) {sB sL sG : Stmt} {κB κL : ℕ} {κG : ℕ → ℕ}
    (hB : BruteM sB κB) (hL : L41M O sL κL) (hGr : GranM sG κG) {K : ℕ}
    (hK : ∀ n, 2 ≤ n → upT κB κL κG O.κ n ≤ K * n) :
    Meets (upS sB sL sG O.prep) phaseBands UpPreR (UpPostR (gradeCtx O))
      (fun P _ => (K + 300) * (P.n + 1)) := by
  intro P W c hw ⟨hG, hWn3, hSet⟩ hbud
  have hAl : ALLOC = 9999 := rfl
  have hn3 : 3 ≤ P.n := hG.1.1
  have hn : 2 ≤ P.n := by omega
  have hWh : hostWords P.n ≤ W := by
    unfold hostWords; have : (K + 300) * (P.n + 1) = K * P.n + K + 300 * P.n + 300 := by ring
    have := hbud; simp only at this; omega
  obtain ⟨c1, c2, c3, c4, k1, k2, k3, k4, A2, e1, e2, e3, e4, hI4, hw4, hk4, a41, a42, hWU, hcost,
      m4, rr4, rm4, o4, fr4, -⟩ :=
    upS_prefix (O := O) hG hWn3 hw hSet (K := K) (U := upT κB κL κG O.κ P.n) hbud (hK P.n hn)
  obtain ⟨c5, k5, h', R', e5, hk5, hw5, a51, a52, hI5, m5, rm5, o5, f5, ff5⟩ :=
    gradesL_exec (O := O) hB hL hGr hV hG hWh hn hw4 hI4 hWU
  obtain ⟨hu5, x00, x02, x03, x06, x09, x15, x16, x35, x36, hM5⟩ := hI5
  obtain ⟨hT5, hmh5, hR5, -, -⟩ := hM5.holds
  have hR5' := hR5 (by omega)
  rw [show topGrade P.n + 1 - 1 = topGrade P.n by omega] at hR5'
  have hc1 : 0 < gradeCount P.n (topGrade P.n) := by rw [gradeCount_top hn]; omega
  have hrow := hT5.2.2.2.2.2.2.2.1 (topGrade P.n) (by omega)
  rw [hR5'] at hrow
  obtain ⟨c6, k6, e6, hk6, hw6, o1, o2, fr6, hm6, hrr6, hrm6, ho6⟩ :=
    outS_exec (P := P) hw5 hu5.r05 hu5.r14 hu5.r20 (by omega)
  have hA6 : c6.nreg ALLOC = c5.nreg ALLOC := fr6 _ (by rw [hAl]; omega) (by rw [hAl]; omega)
    (by rw [hAl]; omega)
  have hout : ∀ r, bandOf r ∉ phaseBands → r ≠ ALLOC → c6.nreg r = c.nreg r := by
    intro r h1 h2
    have hb : OutB (bandOf r) := by
      unfold phaseBands at h1; simp only [Finset.mem_Icc, not_and_or, not_le] at h1
      unfold OutB; omega
    have hr : r < 10000 ∨ 250000 ≤ r := by unfold OutB bandOf at hb; omega
    rw [fr6 r (by omega) (by omega) (by omega), f5 r (Or.inl ⟨Or.inl hb, h2⟩),
      fr4 r (by omega) h2]
  have hkeep : c6.nreg (coreReg 0) = c.nreg (coreReg 0) := by
    show c6.nreg 230000 = c.nreg 230000
    rw [fr6 _ (by omega) (by omega) (by omega),
      f5 _ (Or.inl ⟨Or.inr rfl, by rw [hAl]; omega⟩), fr4 _ (by omega) (by rw [hAl]; omega)]
  have mem5 : ∀ a, a < c.nreg ALLOC → c5.nmem a = c.nmem a := fun a ha => by
    rw [m5 a (by omega), m4 a ha]
  refine ⟨c6, k1 + (k2 + (k3 + (k4 + (k5 + k6)))),
    .seq e1 (.seq e2 (.seq e3 (.seq e4 (.seq e5 e6)))), ?_, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · show _ ≤ (K + 300) * (P.n + 1)
    have := hK P.n hn
    have hKn : (K + 300) * (P.n + 1) = K * P.n + K + 300 * P.n + 300 := by ring
    omega
  · intro i hi
    simp only [Finset.mem_singleton] at hi
    subst hi
    exact hkeep
  · show (gradeCtx O).holds P c6.nmem (c6.nreg 230001) (c6.nreg ALLOC)
    rw [hm6, o1, hA6]
    exact holds_of_upTab hn (robust_of hM5 le_rfl fun m h => h.1)
  · show P.n - 1 ≤ 2 ^ (c6.nmem (c6.nreg 230001) - 1)
    rw [hm6, o1, hmh5, show topGrade P.n + 1 - 1 = topGrade P.n by omega]
    exact Nat.le_pow_clog (by norm_num) _
  · obtain ⟨hN, -⟩ := hT5.2.2.2.2.2.2.2.2 (topGrade P.n) 0 (by omega) hc1
    simp only [rowE, hR5', Nat.mul_zero, Nat.add_zero] at hN
    let C0 := gChain P (topGrade P.n) 0 hn hc1
    obtain ⟨-, -, -, -, -, -, N, hNW, hc⟩ := hN C0 rfl rfl rfl
    refine ⟨C0, N, ⟨rfl, by show gradeStart (topGrade P.n) 0 = 0; unfold gradeStart; simp,
      by show gradeLen P.n (topGrade P.n) 0 + 1 = P.n; rw [gradeLen_top hn]; omega⟩, ?_, hc⟩
    show Robust (c6.nreg ALLOC) c6.nmem fun m => NFAt m (c6.nreg 230002) N
    rw [hm6, o2, hA6]; exact hNW
  · refine ⟨hout, fun r h1 => ?_, fun a ha => by rw [hm6, mem5 a ha],
      fun a ha => ?_, by rw [ho6, o5, o4], by omega, by omega⟩
    · have hb : OutB (bandOf r) := by
        unfold phaseBands at h1; simp only [Finset.mem_Icc, not_and_or, not_le] at h1
        unfold OutB; omega
      rw [hrr6, ff5 r hb, rr4]
    · rw [hrm6, rm5 a (by omega), rm4]

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 8192 in
/-- **The up phase, observed.** -/
theorem up_log {Step : Polygon → Alg.MergeEv → Prop}
    {sB sLt sG sM : Stmt} (hsB : NoHook sB) (hsG : NoHook sG) (hsP : NoHook O.prep)
    {κB κL : ℕ} {κG : ℕ → ℕ}
    (hB : BruteM sB κB) (hL : L41M O (sLt.fill sM) κL) (hGr : GranM sG κG)
    (hLlog : L41LogH O Step sLt sM κL) (hV : O.Valid) {K : ℕ}
    (hK : ∀ n, 2 ≤ n → upT κB κL κG O.κ n ≤ K * n)
    {c c' : Config} {k : ℕ} {L : List Call} (hw : WordsBounded W c) (hpre : UpPreR P W c)
    (hbud : c.nreg ALLOC + (K + 300) * (P.n + 1) ≤ W)
    (e : ExecH P W (Exec P W sM) (upS sB sLt sG O.prep) c c' k L) :
    UpGoodR Step P W c c' L := by
  obtain ⟨hG, hWn3, hSet⟩ := hpre
  have hAl : ALLOC = 9999 := rfl
  have hQn : (Qof P).n = P.n := shear_n _ _
  have hn3 : 3 ≤ P.n := hG.1.1
  have hn : 2 ≤ P.n := by omega
  have hWh : hostWords P.n ≤ W := by
    unfold hostWords; have : (K + 300) * (P.n + 1) = K * P.n + K + 300 * P.n + 300 := by ring
    omega
  -- invert the template
  unfold upS at e
  obtain ⟨c1, k1, kr1, L1, Lr1, x1, y1, -, hL1⟩ := e.seqInv
  obtain ⟨c2, k2, kr2, L2, Lr2, x2, y2, -, hL2⟩ := y1.seqInv
  obtain ⟨c3, k3, kr3, L3, Lr3, x3, y3, -, hL3⟩ := y2.seqInv
  obtain ⟨c4, k4, kr4, L4, Lr4, x4, y4, -, hL4⟩ := y3.seqInv
  obtain ⟨c5, k5, k6, L5, L6, x5, x6, -, hL5⟩ := y4.seqInv
  obtain ⟨e1, rfl⟩ := ExecH.closedExec noHook_initA x1
  obtain ⟨e2, rfl⟩ := ExecH.closedExec noHook_halfS x2
  obtain ⟨e3, rfl⟩ := ExecH.closedExec noHook_initH x3
  obtain ⟨e4, rfl⟩ := ExecH.closedExec noHook_initR x4
  obtain ⟨e6, rfl⟩ := ExecH.closedExec noHook_outS x6
  have hLog : L.map Call.io = L5.map Call.io := by subst hL1 hL2 hL3 hL4 hL5; simp
  -- the prologue
  obtain ⟨c1', c2', c3', c4', k1', k2', k3', k4', A2, e1', e2', e3', e4', hI4, hw4, -, -, -, hWU,
      -, -, -, -, -, -, -⟩ :=
    upS_prefix (O := O) hG hWn3 hw hSet (K := K) (U := upT κB κL κG O.κ P.n) hbud (hK P.n hn)
  obtain ⟨rfl, -⟩ := e1.det e1'
  obtain ⟨rfl, -⟩ := e2.det e2'
  obtain ⟨rfl, -⟩ := e3.det e3'
  obtain ⟨rfl, -⟩ := e4.det e4'
  -- all grades
  have e5' : Exec P W (gradesL sB (sLt.fill sM) sG O.prep) c4 c5 k5 := by
    rw [← gradesL_fill hsB hsG hsP]; exact x5.erase
  obtain ⟨c5', k5', h', R', e5'', -, hw5, -, -, hI5, -⟩ :=
    gradesL_exec (O := O) hB hL hGr hV hG hWh hn hw4 hI4 hWU
  obtain ⟨rfl, -⟩ := e5'.det e5''
  obtain ⟨T, E, hsteps, hlog, hTD⟩ :=
    gradesL_log hsB hsG hsP hB hL hGr hLlog hV hG hWh hn hw4 hI4 hWU x5
  obtain ⟨hu5, -, -, -, -, -, -, -, -, -, hM5⟩ := hI5
  obtain ⟨hT5, hmh5, hR5, -, -⟩ := hM5.holds
  have hR5' := hR5 (by omega)
  rw [show topGrade P.n + 1 - 1 = topGrade P.n by omega] at hR5'
  have hc1 : 0 < gradeCount P.n (topGrade P.n) := by rw [gradeCount_top hn]; omega
  -- the outputs
  have hrow := hT5.2.2.2.2.2.2.2.1 (topGrade P.n) (by omega)
  rw [hR5'] at hrow
  obtain ⟨c6', k6', e6', -, -, o1, o2, -, hm6, -⟩ :=
    outS_exec (P := P) hw5 hu5.r05 hu5.r14 hu5.r20 (by have := hw5.1 ALLOC; omega)
  obtain ⟨rfl, -⟩ := e6.det e6'
  have hTDc := hTD.holds
  rw [hu5.r05] at hTDc
  refine ⟨T, upMergesUpTo P.n (topGrade P.n + 1) E, ⟨E, fun g i hg hi => ?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [hQn] at hg hi; exact hsteps g i hg hi
  · rw [upMerges_eq, hQn]
  · rw [hLog]; exact hlog
  · show TableDec P c'.nmem (c'.nreg 230001) T
    rw [hm6, o1]; exact hTDc
  · show NodeD P c'.nmem (c'.nreg 230002) 0 (P.n - 1) (T (topGrade P.n) 0)
    have hD := hTDc (topGrade P.n) 0 (by rw [hmh5]; omega) hc1
    rw [hR5'] at hD
    simp only [Nat.mul_zero, Nat.add_zero] at hD
    rw [show gradeStart (topGrade P.n) 0 = 0 by unfold gradeStart; simp, gradeLen_top hn] at hD
    rw [hm6, o2]; exact hD

/-- **The up phase for the template**: `UpPhaseSpec`'s contract with the log property
`UpGoodR`. -/
theorem up_meetsH {Step : Polygon → Alg.MergeEv → Prop}
    {sB sLt sG sM : Stmt} (hsB : NoHook sB) (hsG : NoHook sG) (hsP : NoHook O.prep)
    {κB κL : ℕ} {κG : ℕ → ℕ}
    (hB : BruteM sB κB) (hL : L41M O (sLt.fill sM) κL) (hGr : GranM sG κG)
    (hLlog : L41LogH O Step sLt sM κL) (hV : O.Valid) :
    ∃ K, MeetsH (callsOf sM) (upS sB sLt sG O.prep) phaseBands UpPreR (UpPostR (gradeCtx O))
      (fun P _ => K * (P.n + 1)) (UpGoodR Step) := by
  obtain ⟨K, hK⟩ := upT_le κB κL κG O.κ
  refine ⟨K + 300, MeetsH.of_log ?_ ?_⟩
  · rw [upS_fill' hsB hsG hsP]; exact upS_meets hV hB hL hGr hK
  · intro P W c c' k L hw hpre hb e
    exact up_log hsB hsG hsP hB hL hGr hLlog hV hK hw hpre hb e

/-- **A Lemma 4.1 template meeting its contract has good logs on every run** (determinism). -/
theorem logH_of_meetsH {Step : Polygon → Alg.MergeEv → Prop} {sLt sM : Stmt} {κL : ℕ}
    (h : MeetsH (callsOf sM) sLt l41Bands (L41Pre O) L41Post
      (fun _ c => κL * (lemma41Nat (rd c bL41 3) + 1)) (L41Good Step)) :
    L41LogH O Step sLt sM κL := by
  intro P W c c' k L hw hpre hb e
  obtain ⟨c'', k'', L'', e'', -, -, -, hg⟩ := h P W c hw hpre hb
  obtain ⟨rfl, rfl, rfl⟩ := ExecH.det_fill e e''
  exact hg

end proofs

end

end Chazelle.Refinement
