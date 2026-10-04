module

public import Chazelle.Refinement.UpNf

/-!
# Refinement of the up phase, part 4: the chains of a grade

* `chainS_log`: under the hypotheses of `Up.chainS_exec`, every observed run of one chain
  processes chain `(g, i)` as the model does (`ChainStep`), and its cell holds the result
  (`CellsD`);
* `chainsL_log`: the same for the loop over the chains of grade `g`: the log decodes into the
  concatenation of the chains' merges.
-/

namespace Chazelle.Refinement

open Machine Machine.Stmt Programs Chazelle Chazelle.Core Chazelle.Core.L41 Chazelle.Core.Up

@[expose] public section

theorem CellsD.congr {P : Polygon} {g : ℕ} {Tg Tg' : ℕ → Set (Set Point)} {m : ℕ → ℕ} :
    ∀ (i x : ℕ), (∀ j, j < i → Tg' j = Tg j) → CellsD P g Tg m x i → CellsD P g Tg' m x i
  | 0, _, _, _ => trivial
  | i + 1, x, h, ⟨h1, h2⟩ =>
    ⟨by rw [h i (by omega)]; exact h1, CellsD.congr i _ (fun j hj => h j (by omega)) h2⟩

theorem noHook_lenS : NoHook lenS := NoHook.of_hookFreeB (by decide)
theorem noHook_descU : NoHook descU := NoHook.of_hookFreeB (by decide)
theorem noHook_cellB : NoHook cellB := NoHook.of_hookFreeB (by decide)
theorem noHook_prepCall {sP : Stmt} (hsP : NoHook sP) : NoHook (prepCall sP) :=
  .seq (NoHook.of_hookFreeB (by decide)) (.seq hsP (NoHook.of_hookFreeB (by decide)))

theorem chainS_fill {sB sG sP : Stmt} (hsB : NoHook sB) (hsG : NoHook sG) (hsP : NoHook sP)
    (sLt sM : Stmt) :
    (chainS sB sLt sG sP).fill sM = chainS sB (sLt.fill sM) sG sP := by
  simp only [chainS, fill_seq, noHook_lenS.fill_eq, noHook_descU.fill_eq, nfU_fill hsB hsG,
    (noHook_prepCall hsP).fill_eq, noHook_cellB.fill_eq]

theorem chainsL_fill {sB sG sP : Stmt} (hsB : NoHook sB) (hsG : NoHook sG) (hsP : NoHook sP)
    (sLt sM : Stmt) :
    (chainsL sB sLt sG sP).fill sM = chainsL sB (sLt.fill sM) sG sP := by
  simp only [chainsL, fill_whileLtN, chainS_fill hsB hsG hsP]

section proofs

variable {O : OracleIface} {P : Polygon} {W : ℕ}

set_option maxHeartbeats 64000000 in
/-- **One chain, observed.** -/
theorem chainS_log {Step : Polygon → Alg.MergeEv → Prop}
    {sB sLt sG sM : Stmt} (hsB : NoHook sB) (hsG : NoHook sG) (hsP : NoHook O.prep)
    {κB κL : ℕ} {κG : ℕ → ℕ}
    (hB : BruteM sB κB) (hL : L41M O (sLt.fill sM) κL) (hGr : GranM sG κG)
    (hLlog : L41LogH O Step sLt sM κL)
    (hV : O.Valid) (hG : GoodEnv P) (hWh : hostWords P.n ≤ W) (hn : 2 ≤ P.n) {c : Config}
    (hw : WordsBounded W c) {hp h g i R x A : ℕ}
    (hu : URegs c P.n hp h g (gradeCount P.n g) (gradeGran g) (gradeCount P.n (g - 1)) R)
    (hA : c.nreg ALLOC = A) (h15 : c.nreg 170015 = i) (h16 : c.nreg 170016 = gradeStart g i)
    (h18 : c.nreg 170018 = x) (h35 : c.nreg 170035 = 6 * i) (h36 : c.nreg 170036 = 2 * i + 1)
    (hi : i < gradeCount P.n g) (h2g : 2 ^ g ≤ 2 * P.n)
    (hM : Robust A c.nmem fun m => ChainMem O P m h hp g R x i A)
    (hW : A + stepB κB κL κG O.κ g + 6 ≤ W)
    {T : ℕ → ℕ → Set (Set Point)} (hTD : Robust A c.nmem fun m => TableDec P m h T)
    {Tg : ℕ → Set (Set Point)} (hCD : Robust A c.nmem fun m => CellsD P g Tg m x i)
    {c' : Config} {k : ℕ} {L : List Call}
    (e : ExecH P W (Exec P W sM) (chainS sB sLt sG O.prep) c c' k L) :
    ∃ E S, ChainStep (Step P) (Qof P) T g i E S ∧ LogDec P (L.map Call.io) E ∧
      Robust (c'.nreg ALLOC) c'.nmem (fun m => TableDec P m h T) ∧
      Robust (c'.nreg ALLOC) c'.nmem
        (fun m => CellsD P g (fun j => if j = i then S else Tg j) m (c'.nreg 170018) (i + 1)) := by
  have hAl : ALLOC = 9999 := rfl
  have hWn : P.n + 3 ≤ W := by unfold hostWords at hWh; omega
  have hfit := gradeLen_fit hn hi
  have hl1 := gradeLen_pos hn hi
  have hl2 := gradeLen_le P.n g i
  have hcnt : gradeCount P.n g ≤ P.n := by
    unfold gradeCount; have := Nat.div_le_self (P.n - 2) (2 ^ g); omega
  unfold stepB at hW
  have hW128 : 128 * P.n + 8 ≤ W := by unfold hostWords at hWh; omega
  obtain ⟨hT0, hmh0, hR0, hC0⟩ := hM.holds
  obtain ⟨-, -, -, hH, hhp, -, -, -, -⟩ := hT0
  -- invert the template
  unfold chainS at e
  obtain ⟨c1, k1, kr1, L1, Lr1, x1, y1, -, hL1⟩ := e.seqInv
  obtain ⟨c2, k2, kr2, L2, Lr2, x2, y2, -, hL2⟩ := y1.seqInv
  obtain ⟨c3, k3, kr3, L3, Lr3, x3, y3, -, hL3⟩ := y2.seqInv
  obtain ⟨c4, k4, k5, L4, L5, x4, x5, -, hL4⟩ := y3.seqInv
  obtain ⟨e1, rfl⟩ := ExecH.closedExec noHook_lenS x1
  obtain ⟨e2, rfl⟩ := ExecH.closedExec noHook_descU x2
  obtain ⟨e4, rfl⟩ := ExecH.closedExec (noHook_prepCall hsP) x4
  obtain ⟨e5, rfl⟩ := ExecH.closedExec noHook_cellB x5
  have hLog : L.map Call.io = L3.map Call.io := by subst hL1 hL2 hL3 hL4; simp
  rw [hLog]
  -- `lenS`
  obtain ⟨c1', k1', e1', hk1, hw1, l17, fr1, hm1, hrr1, hrm1, ho1⟩ :=
    lenS_exec (P := P) hw hu.r28 h16 hu.r10
  obtain ⟨rfl, -⟩ := e1.det e1'
  have h17 : c1.nreg 170017 = gradeLen P.n g i := by rw [l17]; rfl
  have hu1 := hu.of_frame fun r hr => fr1 r (by unfold URegR at hr; omega)
    (by unfold URegR at hr; omega)
  have hA1 : c1.nreg ALLOC = A := by rw [fr1 _ (by rw [hAl]; omega) (by rw [hAl]; omega)]; exact hA
  have g1 : ∀ r, r ≠ 170017 → r ≠ 170033 → c1.nreg r = c.nreg r := fr1
  -- `descU`
  have hM1 : Robust A c1.nmem fun m => ChainMem O P m h hp g R x i A := by rw [hm1]; exact hM
  obtain ⟨c2', k2', e2', hk2, hw2, a21, a22, d5, dh, hdesc, hm2, fr2, frr2, hrm2, ho2⟩ :=
    descU_exec (O := O) hG hWn hn hw1 hu1 hA1 (by rw [g1 _ (by omega) (by omega)]; exact h16)
      (by rw [g1 _ (by omega) (by omega)]; exact h35)
      (by rw [g1 _ (by omega) (by omega)]; exact h36) hi hM1.holds.1 hM1.holds.2.1
      hM1.holds.2.2.1 (by omega) (by omega)
  obtain ⟨rfl, -⟩ := e2.det e2'
  obtain ⟨d, hd⟩ : ∃ d, c2.nreg 170030 = d := ⟨_, rfl⟩
  rw [hd] at d5 dh hdesc
  have hu2 := hu1.of_kept fr2
  have kk2 : ∀ r, r = 170015 ∨ r = 170016 ∨ r = 170017 ∨ r = 170018 ∨ r = 170035 ∨
      r = 170036 → c2.nreg r = c1.nreg r := fun r hr => fr2 r (kept_of
        (by unfold bandOf bUp; omega) (by omega))
  have mc2 : ∀ a, a < A → c2.nmem a = c.nmem a := fun a ha => by rw [hm2 a ha, hm1]
  have hM2 : Robust (c2.nreg ALLOC) c2.nmem fun m => UpTab O P m h hp (c2.nreg ALLOC) ∧
      m h = g ∧ (1 ≤ g → m (m (h + 2) + (g - 1)) = R) :=
    robust_of (hM.transport mc2) a21 fun m' h' => ⟨h'.1.mono a21, h'.2.1, h'.2.2.1⟩
  -- `nfU`
  have hWnf : c2.nreg ALLOC + nfB κB κL κG g + 6 ≤ W := by omega
  have e3' : Exec P W (nfU sB (sLt.fill sM) sG) c2 c3 k3 := by
    rw [← nfU_fill hsB hsG]; exact x3.erase
  obtain ⟨c3', k3', e3'', hk3, hw3, a31, a32, hnf, m31, m32, o3, fr3, frr3⟩ :=
    nfU_exec (O := O) (sB := sB) (sL := sLt.fill sM) (sG := sG) hB hL hGr hG hWh hn hw2 hu2 rfl
      (by rw [kk2 _ (by omega), g1 _ (by omega) (by omega)]; exact h16)
      (by rw [kk2 _ (by omega)]; exact h17)
      (by rw [kk2 _ (by omega), g1 _ (by omega) (by omega)]; exact h35) hi hM2 hd d5 dh hdesc
      hWnf
  obtain ⟨rfl, -⟩ := e3'.det e3''
  obtain ⟨E, S, hstep, hlog, hDS⟩ :=
    nfU_log hsB hsG hB hL hGr hLlog hG hWh hn hw2 hu2 rfl
      (by rw [kk2 _ (by omega), g1 _ (by omega) (by omega)]; exact h16)
      (by rw [kk2 _ (by omega)]; exact h17)
      (by rw [kk2 _ (by omega), g1 _ (by omega) (by omega)]; exact h35) hi hM2 hd d5 dh hdesc
      hWnf (T := T) ((hTD.transport mc2).mono (by omega)).holds x3
  obtain ⟨f, hf⟩ : ∃ f, c3.nreg 170031 = f := ⟨_, rfl⟩
  rw [hf] at hnf hDS
  have hu3 := hu2.of_kept fun r hr => fr3 r (Or.inl hr)
  let C0 := gChain P g i hn hi
  obtain ⟨N, hNW, hc⟩ := hnf C0 rfl rfl rfl
  have h30' : c3.nreg 170030 = d := (fr3 _ (Or.inr rfl)).trans hd
  have mc3 : ∀ a, a < c2.nreg ALLOC → c3.nmem a = c2.nmem a := m31
  have hd3 : ChainDescAt c3.nmem d (Qof P) (Host.whole P.n) C0 :=
    chainDescAt_agree (hdesc C0 rfl rfl rfl) d5 dh (by omega) mc3
  have dh3 : c3.nmem d = hp := by rw [mc3 _ (by omega)]; exact dh
  have hH3 : HostAt c3.nmem hp (Host.whole P.n) :=
    L41.hostAt_agree (A := A) hH rfl (by omega) fun a ha => by
      rw [mc3 a (by omega), mc2 a (by omega)]
  have hNo : NodeOK P c3.nmem (c3.nreg ALLOC) hp d f C0 (gradeGran g) :=
    ⟨hd3, rfl, dh3, by omega, by omega, hfit, N, hNW, hc⟩
  have hwf := chainWF_of_node (by omega) hNo hH3
  have hP : C0.P.Simple := (shearInvariance (epsOf P) P).1 hG.1
  have hcnt3 := nChords_mul_le hP hc
  have hNB : c3.nmem f ≤ NB g := by
    rw [hNW.holds.1]
    unfold NB
    rw [Nat.le_div_iff_mul_le (by omega)]
    refine le_trans hcnt3 (Nat.mul_le_mul_left _ ?_)
    show 2 * gradeLen P.n g i + 8 ≤ 2 ^ (g + 1) + 8
    rw [pow_succ]; omega
  have hlg : Nat.clog 2 (c3.nmem (d + 2)) ≤ g := by
    rw [hd3.2.2.2.1]; exact Nat.clog_le_of_le_pow hl2
  have hpc : O.κ * (c3.nmem f * (Nat.clog 2 (c3.nmem (d + 2)) + 1) + 1) ≤
      O.κ * (NB g * (g + 1) + 1) :=
    Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul hNB (by omega)) 1)
  -- `prepCall`
  obtain ⟨c4', k4', e4', hk4, hw4, a41, a42, o1, o2, t0, t1, t2, hAt, m41, m42, o4, fr4, frr4⟩ :=
    prepCall_exec (P := P) (N := N) hV hG hWh hw3 h30' hf hu3.r11 hwf hd3 rfl hNW hc
      (by omega)
  obtain ⟨rfl, -⟩ := e4.det e4'
  obtain ⟨o, hoo⟩ : ∃ o, c4.nreg 170032 = o := ⟨_, rfl⟩
  have kk4 : ∀ r, Kept r → c4.nreg r = c3.nreg r := fun r hr =>
    fr4 r (hr.not_mem (by decide) (by decide) (by decide)) (by have := hr.range; omega)
      hr.ne_alloc
  have hu4 := hu3.of_kept kk4
  have k4' : ∀ r, r = 170015 ∨ r = 170016 ∨ r = 170018 ∨ r = 170035 ∨ r = 170036 →
      c4.nreg r = c.nreg r := fun r hr => by
    have kr : Kept r := kept_of (by unfold bandOf bUp; omega) (by omega)
    rw [kk4 r kr, fr3 r (Or.inl kr), fr2 r kr, g1 r (by omega) (by omega)]
  -- `cellB`
  have hsb : gradeStart g i + 2 ^ g ≤ 3 * P.n := by unfold gradeStart at hfit ⊢; omega
  obtain ⟨c5', k5', e5', hk5, hw5, A5e, x5, i5, s5, q5, t5, w0, w1, w2, w3, mw, fr5, hrr5, hrm5,
      ho5⟩ :=
    cellB_exec (P := P) (d := d) (f := f) (o := o) (x := x) (i := i) (s := gradeStart g i)
      (q := 6 * i) (t := 2 * i + 1) hw4 rfl
      (by rw [fr4 170030 (by decide) (by decide) (by decide)]; exact h30')
      (by rw [fr4 170031 (by decide) (by decide) (by decide)]; exact hf) hoo
      (by rw [k4' _ (by omega)]; exact h18) (by rw [k4' _ (by omega)]; exact h15)
      (by rw [k4' _ (by omega)]; exact h16) hu4.r10 (by rw [k4' _ (by omega)]; exact h35)
      (by rw [k4' _ (by omega)]; exact h36) hu4.r20 hu4.r21 hu4.r25 hu4.r26
      (by omega) (by omega) (by omega) (by omega) (by omega)
  obtain ⟨rfl, -⟩ := e5.det e5'
  have mc5 : ∀ a, a < A → c'.nmem a = c.nmem a := fun a ha => by
    rw [mw a (Or.inl (by omega)), m41 a (by omega), mc3 a (by omega), mc2 a ha]
  have mc53 : ∀ a, a < c3.nreg ALLOC → c'.nmem a = c3.nmem a := fun a ha => by
    rw [mw a (Or.inl (by omega)), m41 a ha]
  refine ⟨E, S, hstep, hlog, ((hTD.transport mc5).mono (by omega)), ?_⟩
  rw [x5, A5e]
  intro m hm
  have hmc : ∀ a, a < A → m a = c.nmem a := fun a ha => (hm a (by omega)).trans (mc5 a ha)
  have hm3 : ∀ a, a < c3.nreg ALLOC → m a = c3.nmem a := fun a ha =>
    (hm a (by omega)).trans (mc53 a ha)
  have e1 : m (c4.nreg ALLOC + 1) = f := (hm _ (by omega)).trans w1
  have e3 : m (c4.nreg ALLOC + 3) = x := (hm _ (by omega)).trans w3
  show NodeD P m (m (c4.nreg ALLOC + 1)) _ _ _ ∧ CellsD P g _ m (m (c4.nreg ALLOC + 3)) i
  rw [e1, e3]
  refine ⟨?_, CellsD.congr i x (fun j hj => by simp [show j ≠ i by omega]) (hCD m hmc)⟩
  simp only [ite_true]
  exact NodeD.agree hNW hDS hm3

set_option maxHeartbeats 64000000 in
/-- **All chains of grade `g`, observed.** -/
theorem chainsL_log {Step : Polygon → Alg.MergeEv → Prop}
    {sB sLt sG sM : Stmt} (hsB : NoHook sB) (hsG : NoHook sG) (hsP : NoHook O.prep)
    {κB κL : ℕ} {κG : ℕ → ℕ}
    (hB : BruteM sB κB) (hL : L41M O (sLt.fill sM) κL) (hGr : GranM sG κG)
    (hLlog : L41LogH O Step sLt sM κL)
    (hV : O.Valid) (hG : GoodEnv P) (hWh : hostWords P.n ≤ W) (hn : 2 ≤ P.n) {c : Config}
    (hw : WordsBounded W c) {hp h g R x A : ℕ}
    (hu : URegs c P.n hp h g (gradeCount P.n g) (gradeGran g) (gradeCount P.n (g - 1)) R)
    (hA : c.nreg ALLOC = A) (h15 : c.nreg 170015 = 0) (h16 : c.nreg 170016 = 0)
    (h18 : c.nreg 170018 = x) (h35 : c.nreg 170035 = 0) (h36 : c.nreg 170036 = 1)
    (h2g : 2 ^ g ≤ 2 * P.n)
    (hM : Robust A c.nmem fun m => ChainMem O P m h hp g R x 0 A)
    (hW : A + (gradeCount P.n g + 1) * (stepB κB κL κG O.κ g + 8) ≤ W)
    {T : ℕ → ℕ → Set (Set Point)} (hTD : Robust A c.nmem fun m => TableDec P m h T)
    {c' : Config} {k : ℕ} {L : List Call}
    (e : ExecH P W (Exec P W sM) (chainsL sB sLt sG O.prep) c c' k L) :
    ∃ (Tg : ℕ → Set (Set Point)) (E : ℕ → List Alg.MergeEv),
      (∀ i, i < gradeCount P.n g → ChainStep (Step P) (Qof P) T g i (E i) (Tg i)) ∧
      LogDec P (L.map Call.io) ((List.range (gradeCount P.n g)).flatMap E) ∧
      Robust (c'.nreg ALLOC) c'.nmem (fun m => TableDec P m h T) ∧
      Robust (c'.nreg ALLOC) c'.nmem
        (fun m => CellsD P g Tg m (c'.nreg 170018) (gradeCount P.n g)) := by
  set cnt := gradeCount P.n g with hcnt
  set K := stepB κB κL κG O.κ g with hK
  let I : Config → List (Config × Config) → Prop := fun c' l => ∃ i Tg E, i ≤ cnt ∧
    WordsBounded W c' ∧
    URegs c' P.n hp h g cnt (gradeGran g) (gradeCount P.n (g - 1)) R ∧
    c'.nreg 170015 = i ∧ c'.nreg 170016 = gradeStart g i ∧ c'.nreg 170035 = 6 * i ∧
    c'.nreg 170036 = 2 * i + 1 ∧ A ≤ c'.nreg ALLOC ∧ c'.nreg ALLOC ≤ A + i * (K + 2) ∧
    Robust (c'.nreg ALLOC) c'.nmem
      (fun m => ChainMem O P m h hp g R (c'.nreg 170018) i (c'.nreg ALLOC)) ∧
    (∀ i', i' < i → ChainStep (Step P) (Qof P) T g i' (E i') (Tg i')) ∧
    LogDec P l ((List.range i).flatMap E) ∧
    Robust (c'.nreg ALLOC) c'.nmem (fun m => TableDec P m h T) ∧
    Robust (c'.nreg ALLOC) c'.nmem (fun m => CellsD P g Tg m (c'.nreg 170018) i)
  have hI0 : I c [] := ⟨0, fun _ => ∅, fun _ => [], by omega, hw, hu, h15,
    by rw [h16]; unfold gradeStart; ring, by rw [h35], by rw [h36], by omega, by omega,
    by rw [h18, hA]; exact hM, fun _ h => by omega, List.Forall₂.nil, by rw [hA]; exact hTD,
    fun _ _ => trivial⟩
  have hstep : ∀ c₀ l c₁ k₁ L₁, I c₀ l → c₀.nreg 170015 < c₀.nreg 170008 →
      ExecH P W (Exec P W sM) (chainS sB sLt sG O.prep) c₀ c₁ k₁ L₁ →
      I c₁ (l ++ L₁.map Call.io) := by
    rintro c2 l c3 k3 L3 ⟨i, Tg, E, hic, hw2, hu2, i15, i16, i35, i36, a1, a2, hM2, hS, hlg,
      hTD2, hCD2⟩ htest e3
    rw [i15, hu2.r08] at htest
    have hKm : i * (K + 2) + (K + 2) ≤ cnt * (K + 2) := by
      rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ htest
    have hW2 : c2.nreg ALLOC + K + 6 ≤ W := by
      have : (cnt + 1) * (K + 8) = cnt * (K + 2) + 6 * cnt + K + 8 := by ring
      omega
    have e3' : Exec P W (chainS sB (sLt.fill sM) sG O.prep) c2 c3 k3 := by
      rw [← chainS_fill hsB hsG hsP]; exact e3.erase
    obtain ⟨c3', k3', e3'', hk3, hw3, b1, b2, hu3, j15, j16, j35, j36, hM3, -⟩ :=
      chainS_exec (O := O) (sB := sB) (sL := sLt.fill sM) (sG := sG) hB hL hGr hV hG hWh hn hw2
        hu2 rfl i15 i16 rfl i35 i36 htest h2g hM2 hW2
    obtain ⟨rfl, rfl⟩ := e3'.det e3''
    obtain ⟨Ei, S, hst, hlogi, hTD3, hCD3⟩ :=
      chainS_log hsB hsG hsP hB hL hGr hLlog hV hG hWh hn hw2 hu2 rfl i15 i16 rfl i35 i36 htest
        h2g hM2 hW2 hTD2 hCD2 e3
    refine ⟨i + 1, fun j => if j = i then S else Tg j, fun j => if j = i then Ei else E j,
      by omega, hw3, hu3, j15, j16, j35, j36, by omega, by rw [Nat.succ_mul]; omega, hM3,
      fun i' hi' => ?_, ?_, hTD3, hCD3⟩
    · rcases Nat.lt_or_ge i' i with h1 | h1
      · simp only [show i' ≠ i by omega, ite_false]; exact hS i' h1
      · simp only [show i' = i by omega, ite_true]; exact hst
    · rw [flatMap_range_succ]
      have : (List.range i).flatMap (fun j => if j = i then Ei else E j) =
          (List.range i).flatMap E := by
        apply List.flatMap_congr
        intro j hj; rw [List.mem_range] at hj; simp [show j ≠ i by omega]
      rw [this]; simp only [ite_true]
      exact hlg.append hlogi
  obtain ⟨⟨i, Tg, E, hic, hw', hu', i15, -, -, -, -, -, -, hS, hlg, hTD', hCD'⟩, htest⟩ :=
    ExecH.whileLtN_log (P := P) (W := W) (R := Exec P W sM) (a := 170015) (b := 170008)
      (body := chainS sB sLt sG O.prep) I hstep k e hI0
  have hic' : i = cnt := by rw [i15, hu'.r08] at htest; omega
  subst hic'
  exact ⟨Tg, E, hS, by simpa using hlg, hTD', hCD'⟩

end proofs

end

end Chazelle.Refinement
