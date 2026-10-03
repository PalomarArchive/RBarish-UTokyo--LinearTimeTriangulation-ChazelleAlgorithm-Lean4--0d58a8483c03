module

public import Chazelle.Refinement.UpGran

/-!
# Refinement of the up phase, part 3: the normal form of a chain

`nfU_log`: under the hypotheses of `Up.nfU_exec`, for a Lemma 4.1 template `sLt` whose observed
runs satisfy `L41Good` (`L41LogH`), every observed run of `nfU sB sLt sG` processes chain
`(g, i)` as the model does (`ChainStep`: brute force, Lemma 4.1 from the table `T` of the lower
grades, or coarsening of the child), and the normal form in `170031` decodes to the result.
-/

namespace Chazelle.Refinement

open Machine Machine.Stmt Programs Chazelle Chazelle.Core Chazelle.Core.L41 Chazelle.Core.Up

@[expose] public section

/-- **The log lemma of a Lemma 4.1 template** `sLt` with calls of `hM` (for `L41Pre`, the cost
of `Lemma41Spec`, and the log property `L41Good`). -/
def L41LogH (O : OracleIface) (Step : Polygon → Alg.MergeEv → Prop) (sLt hM : Stmt)
    (κL : ℕ) : Prop :=
  ∀ P W c c' k L, WordsBounded W c → L41Pre O P W c →
    c.nreg ALLOC + κL * (lemma41Nat (rd c bL41 3) + 1) ≤ W →
    ExecH P W (Exec P W hM) sLt c c' k L → L41Good Step P W c c' L

theorem noHook_upBruteCall {sB : Stmt} (hsB : NoHook sB) : NoHook (bruteCall sB) :=
  .seq (NoHook.of_hookFreeB (by decide)) (.seq hsB (NoHook.of_hookFreeB (by decide)))

theorem noHook_granU {sG : Stmt} (hsG : NoHook sG) : NoHook (granU sG) :=
  .seq (NoHook.of_hookFreeB (by decide)) (.seq noHook_mdB (.seq (NoHook.of_hookFreeB (by decide))
    (.seq hsG (NoHook.of_hookFreeB (by decide)))))

theorem l41Call_fill (sLt hM : Stmt) : (l41Call sLt).fill hM = l41Call (sLt.fill hM) := by
  simp only [l41Call, fill_seq, (NoHook.of_hookFreeB (s := block [.copyN 160000 170005,
    .copyN 160001 170016, .copyN 160002 170017, .copyN 160003 170007]) (by decide)).fill_eq,
    (NoHook.of_hookFreeB (s := block [.copyN 170031 160004]) (by decide)).fill_eq]

theorem nfU_fill {sB sG : Stmt} (hsB : NoHook sB) (hsG : NoHook sG) (sLt hM : Stmt) :
    (nfU sB sLt sG).fill hM = nfU sB (sLt.fill hM) sG := by
  simp only [nfU, fill_ifLtN, (noHook_upBruteCall hsB).fill_eq, (noHook_granU hsG).fill_eq,
    l41Call_fill]

section proofs

variable {P : Polygon} {W : ℕ}

set_option maxHeartbeats 32000000 in
/-- **Lemma 4.1, called from the up phase, observed.** -/
theorem l41Call_log {O : OracleIface} {Step : Polygon → Alg.MergeEv → Prop} {sLt hM : Stmt}
    {κL : ℕ} (hLlog : L41LogH O Step sLt hM κL)
    (hG : GoodEnv P) (hWh : hostWords P.n ≤ W) {c : Config} (hw : WordsBounded W c)
    {h s len g : ℕ} (h05 : c.nreg 170005 = h) (h16 : c.nreg 170016 = s)
    (h17 : c.nreg 170017 = len) (h07 : c.nreg 170007 = g)
    (hX : (gradeCtx O).holds P c.nmem h (c.nreg ALLOC)) (hgΛ : g ≤ c.nmem h) (h7 : 7 ≤ g)
    (hsl : s + len + 1 ≤ P.n) (hl1 : 2 ^ (g - 1) < len) (hl2 : len ≤ 2 ^ g)
    (hbud : c.nreg ALLOC + κL * (lemma41Nat g + 1) ≤ W)
    {T : ℕ → ℕ → Set (Set Point)} (hTD : TableDec P c.nmem h T)
    {c' : Config} {k : ℕ} {L : List Call}
    (e : ExecH P W (Exec P W hM) (l41Call sLt) c c' k L) :
    ∃ evs S, Alg.L41Run (Step P) (Qof P) T g s len evs S ∧ LogDec P (L.map Call.io) evs ∧
      NodeD P c'.nmem (c'.nreg 170031) s len S := by
  have hAl : ALLOC = 9999 := rfl
  unfold l41Call at e
  obtain ⟨c1, k1, kr1, L1, Lr1, x1, y1, -, hL1⟩ := e.seqInv
  obtain ⟨c2, k2, k3, L2, L3, x2, x3, -, hL2⟩ := y1.seqInv
  obtain ⟨e1, rfl⟩ := ExecH.closedExec (NoHook.of_hookFreeB (by decide)) x1
  obtain ⟨e3, rfl⟩ := ExecH.closedExec (NoHook.of_hookFreeB (by decide)) x3
  have hLog : L.map Call.io = L2.map Call.io := by subst hL1 hL2; simp
  rw [hLog]
  obtain ⟨c1', k1', e1', hk1, hw1, i0, i1, i2, i3, fr1, hm1, hrr1, hrm1, ho1⟩ : ∃ c1 k1, Exec P W
      (block [.copyN 160000 170005, .copyN 160001 170016, .copyN 160002 170017,
        .copyN 160003 170007]) c c1 k1 ∧
      k1 = 4 ∧ WordsBounded W c1 ∧ c1.nreg 160000 = h ∧ c1.nreg 160001 = s ∧
      c1.nreg 160002 = len ∧ c1.nreg 160003 = g ∧
      (∀ r, r ≠ 160000 → r ≠ 160001 → r ≠ 160002 → r ≠ 160003 → c1.nreg r = c.nreg r) ∧
      c1.nmem = c.nmem ∧ c1.rreg = c.rreg ∧ c1.rmem = c.rmem ∧ c1.output = c.output := by
    exec_block
    all_goals try (config_simp; omega)
    refine ⟨rfl, ‹_›, by config_simp; exact h05, by config_simp; exact h16,
      by config_simp; exact h17, by config_simp; exact h07, fun r a1 a2 a3 a4 => ?_, rfl, rfl,
      rfl, rfl⟩
    simp only [Config.nreg_mk]
    repeat (rw [Machine.upd_other _ _ _ (by omega)])
  obtain ⟨rfl, -⟩ := e1.det e1'
  have hA1 : c1.nreg ALLOC = c.nreg ALLOC := fr1 _ (by rw [hAl]; decide) (by rw [hAl]; decide)
    (by rw [hAl]; decide) (by rw [hAl]; decide)
  have hX1 : (gradeCtx O).holds P c1.nmem (rd c1 bL41 0) (c1.nreg ALLOC) := by
    show (gradeCtx O).holds P c1.nmem (c1.nreg 160000) _
    rw [i0, hm1, hA1]; exact hX
  have hgood := hLlog P W c1 c2 k2 L2 hw1 ⟨hG, hWh, hX1,
      by show c1.nreg 160003 ≤ c1.nmem (c1.nreg 160000); rw [i3, i0, hm1]; exact hgΛ,
      by show lemma41Start ≤ c1.nreg 160003; rw [i3]; exact h7,
      by show c1.nreg 160001 + c1.nreg 160002 + 1 ≤ P.n; omega,
      by show 2 ^ (c1.nreg 160003 - 1) < c1.nreg 160002; rw [i3, i2]; exact hl1,
      by show c1.nreg 160002 ≤ 2 ^ c1.nreg 160003; rw [i3, i2]; exact hl2⟩
      (by show c1.nreg ALLOC + κL * (lemma41Nat (c1.nreg 160003) + 1) ≤ W
          rw [hA1, i3]; exact hbud) x2
  obtain ⟨evs, S, hrun, hlog, hD⟩ := hgood T (by
    show TableDec P c1.nmem (c1.nreg 160000) T; rw [i0, hm1]; exact hTD)
  have hw2 := x2.wb_right
  obtain ⟨c3', k3', e3', -, -, o31, -, hm3, -, -, -⟩ : ∃ c3 k3, Exec P W
      (block [.copyN 170031 160004]) c2 c3 k3 ∧ k3 = 1 ∧ WordsBounded W c3 ∧
      c3.nreg 170031 = c2.nreg 160004 ∧ (∀ r, r ≠ 170031 → c3.nreg r = c2.nreg r) ∧
      c3.nmem = c2.nmem ∧ c3.rreg = c2.rreg ∧ c3.rmem = c2.rmem ∧ c3.output = c2.output := by
    exec_block
    all_goals try (config_simp; omega)
    refine ⟨rfl, ‹_›, by config_simp, fun r a1 => ?_, rfl, rfl, rfl, rfl⟩
    simp only [Config.nreg_mk]
    repeat (rw [Machine.upd_other _ _ _ (by omega)])
  obtain ⟨rfl, -⟩ := e3.det e3'
  have r1 : rd c1 bL41 1 = s := i1
  have r2 : rd c1 bL41 2 = len := i2
  have r3 : rd c1 bL41 3 = g := i3
  rw [r1, r2, r3] at hrun
  rw [r1, r2] at hD
  refine ⟨evs, S, hrun, hlog, ?_⟩
  rw [o31, hm3]; exact hD

set_option maxHeartbeats 64000000 in
/-- **The normal form of chain `(g, i)`, observed.** -/
theorem nfU_log {O : OracleIface} {Step : Polygon → Alg.MergeEv → Prop}
    {sB sLt sG hM : Stmt} (hsB : NoHook sB) (hsG : NoHook sG) {κB κL : ℕ} {κG : ℕ → ℕ}
    (hB : BruteM sB κB) (hL : L41M O (sLt.fill hM) κL) (hGr : GranM sG κG)
    (hLlog : L41LogH O Step sLt hM κL)
    (hG : GoodEnv P) (hWh : hostWords P.n ≤ W) (hn : 2 ≤ P.n) {c : Config}
    (hw : WordsBounded W c) {hp h g i R A d : ℕ}
    (hu : URegs c P.n hp h g (gradeCount P.n g) (gradeGran g) (gradeCount P.n (g - 1)) R)
    (hA : c.nreg ALLOC = A) (h16 : c.nreg 170016 = gradeStart g i)
    (h17 : c.nreg 170017 = gradeLen P.n g i) (h35 : c.nreg 170035 = 6 * i)
    (hi : i < gradeCount P.n g)
    (hT : Robust A c.nmem fun m => UpTab O P m h hp A ∧ m h = g ∧
      (1 ≤ g → m (m (h + 2) + (g - 1)) = R))
    (h30 : c.nreg 170030 = d) (hd5 : d + 5 ≤ A) (hdh : c.nmem d = hp)
    (hdesc : ∀ C : Chain, C.P = Qof P → C.s = gradeStart g i → C.m = gradeLen P.n g i →
      ChainDescAt c.nmem d (Qof P) (Host.whole P.n) C)
    (hW : A + nfB κB κL κG g + 6 ≤ W)
    {T : ℕ → ℕ → Set (Set Point)} (hTD : TableDec P c.nmem h T)
    {c' : Config} {k : ℕ} {L : List Call}
    (e : ExecH P W (Exec P W hM) (nfU sB sLt sG) c c' k L) :
    ∃ E S, ChainStep (Step P) (Qof P) T g i E S ∧ LogDec P (L.map Call.io) E ∧
      NodeD P c'.nmem (c'.nreg 170031) (gradeStart g i) (gradeLen P.n g i) S := by
  have hAl : ALLOC = 9999 := rfl
  have hQn : (Qof P).n = P.n := shear_n _ _
  have hfit := gradeLen_fit hn hi
  have hl1 := gradeLen_pos hn hi
  have hl2 := gradeLen_le P.n g i
  -- the run is the run of `nfU_exec`
  have e' : Exec P W (nfU sB (sLt.fill hM) sG) c c' k := by
    rw [← nfU_fill hsB hsG]; exact e.erase
  obtain ⟨c'', k'', e'', -, -, -, -, hnf, -⟩ :=
    nfU_exec (O := O) (sB := sB) (sL := sLt.fill hM) (sG := sG) hB hL hGr hG hWh hn hw hu hA
      h16 h17 h35 hi hT h30 hd5 hdh hdesc hW
  obtain ⟨rfl, -⟩ := e'.det e''
  let C0 := gChain P g i hn hi
  obtain ⟨N0, hN0, hc0⟩ := hnf C0 rfl rfl rfl
  have hD0 : NodeD P c'.nmem (c'.nreg 170031) (gradeStart g i) (gradeLen P.n g i)
      (N0.F (chainModel C0) (Qof P)) := NodeD.of_nfAt (C := C0) hN0.holds rfl
  have hcan : Alg.ChainCanonical (Qof P) (gradeStart g i) (gradeLen (Qof P).n g i)
      (N0.F (chainModel C0) (Qof P)) (gradeGran g) 4 :=
    ⟨C0, rfl, rfl, by rw [hQn]; rfl, hc0.1.1, hc0.2.1, hc0.2.2.1⟩
  have h7d : lemma41Start = 7 := rfl
  unfold nfU at e
  rcases e.ifLtNInv with ⟨ht, k1, L1, e1, -, rfl⟩ | ⟨ht, k1, L1, e1, -, rfl⟩
  · -- brute force
    rw [hu.r07, hu.r37] at ht
    obtain ⟨-, rfl⟩ := ExecH.closedExec (noHook_upBruteCall hsB) e1
    refine ⟨[], _, ?_, List.Forall₂.nil, hD0⟩
    unfold ChainStep; rw [if_pos (by omega)]; exact ⟨rfl, hcan⟩
  · rw [hu.r07, hu.r37] at ht
    rcases e1.ifLtNInv with ⟨ht2, k2, L2, e2, -, rfl⟩ | ⟨ht2, k2, L2, e2, -, rfl⟩
    · -- Lemma 4.1
      rw [hu.r19, h17] at ht2
      have hTh := hT.holds
      have hX : (gradeCtx O).holds P c.nmem h A :=
        holds_of_upTab hn (robust_of hT le_rfl fun m' h' => h'.1)
      have hb : nfB κB κL κG g = κL * (lemma41Nat g + 1) + 8 +
          (κG 4 * (FB g * (Nat.clog 2 (FB g) + 1) + 1) + 37) := by
        unfold nfB; rw [if_neg (by omega)]
      obtain ⟨evs, S, hrun, hlog, hD⟩ :=
        l41Call_log hLlog hG hWh hw hu.r05 h16 h17 hu.r07 (by rw [hA]; exact hX)
          (by omega) (by omega) (by unfold gradeStart at hfit ⊢; omega) ht2 hl2
          (by rw [hA]; omega) hTD e2
      refine ⟨evs, S, ?_, by simpa [Function.comp_def] using hlog, hD⟩
      unfold ChainStep; rw [if_neg (by omega), if_pos (by rw [hQn]; exact ht2), hQn]
      exact hrun
    · -- coarsening the child
      rw [hu.r19, h17] at ht2
      obtain ⟨-, rfl⟩ := ExecH.closedExec (noHook_granU hsG) e2
      have hb : nfB κB κL κG g = κL * (lemma41Nat g + 1) + 8 +
          (κG 4 * (FB g * (Nat.clog 2 (FB g) + 1) + 1) + 37) := by
        unfold nfB; rw [if_neg (by omega)]
      rw [hb] at hW
      have hTh := hT.holds
      obtain ⟨hTab, hmh, hR⟩ := hTh
      have hg1 : 1 ≤ g := by omega
      obtain ⟨hsc, hlc⟩ := single_child hn hg1 hi (by omega)
      have h2i := two_mul_lt_gradeCount hg1 hi
      have hR' := hR hg1
      obtain ⟨-, -, -, hH, hhp, -, -, hrow, hE⟩ := hTab
      have hgm : g - 1 < c.nmem h := by omega
      have hrw := hrow (g - 1) hgm
      rw [hR'] at hrw
      obtain ⟨hNL, -⟩ := hE (g - 1) (2 * i) hgm h2i
      have e6 : ∀ x, x + 3 * (2 * i) = x + 6 * i := fun x => by ring
      simp only [rowE, hR', e6] at hNL
      have hsc' : gradeStart (g - 1) (2 * i) = gradeStart g i := by
        rw [← gradeStart_succ, show g - 1 + 1 = g by omega]
      obtain ⟨-, -, -, -, -, -, N, hNW, hc⟩ := hNL C0 rfl hsc'.symm hlc.symm
      have hP : C0.P.Simple := (shearInvariance (epsOf P) P).1 hG.1
      have hcnt := nChords_mul_le hP hc
      have hFB : c.nmem (c.nmem (R + 6 * i + 1)) ≤ FB g := by
        have hNA := hNW.holds
        rw [hNA.1]
        unfold FB
        rw [Nat.le_div_iff_mul_le (by omega)]
        refine le_trans hcnt (Nat.mul_le_mul_left _ ?_)
        show 2 * gradeLen P.n g i + 8 ≤ 2 ^ g + 8
        have : 2 ^ g = 2 * 2 ^ (g - 1) := by
          rw [← pow_succ', show g - 1 + 1 = g by omega]
        omega
      have hcm := clogCost_mono (κG 4) hFB
      -- the child's submap
      have hDc := hTD (g - 1) (2 * i) hgm h2i
      simp only [hR', e6, hsc', hlc] at hDc
      -- the run of `granU`: the child's normal form, then coarsening
      unfold granU at e2
      obtain ⟨c1, k3, k4, L3, L4, x3, x4, -, -⟩ := e2.seqInv
      obtain ⟨e3, -⟩ := ExecH.closedExec (NoHook.of_hookFreeB (by decide)) x3
      obtain ⟨e4, -⟩ := ExecH.closedExec (.seq noHook_mdB (.seq (NoHook.of_hookFreeB (by decide))
        (.seq hsG (NoHook.of_hookFreeB (by decide))))) x4
      obtain ⟨c1', k1', e1', -, hw1, l34, l31, fr1, hm1, -, -, -⟩ : ∃ c1 k1, Exec P W
          (block [.addN 170034 170014 170035, .addN 170034 170034 170020, .loadN 170031 170034])
          c c1 k1 ∧ k1 = 3 ∧ WordsBounded W c1 ∧ c1.nreg 170034 = R + 6 * i + 1 ∧
          c1.nreg 170031 = c.nmem (R + 6 * i + 1) ∧
          (∀ r, r ≠ 170034 → r ≠ 170031 → c1.nreg r = c.nreg r) ∧
          c1.nmem = c.nmem ∧ c1.rreg = c.rreg ∧ c1.rmem = c.rmem ∧ c1.output = c.output := by
        have h14 := hu.r14
        have h20 := hu.r20
        exec_block
        all_goals try (config_simp; (try simp only [h14, h35, h20]); omega)
        refine ⟨rfl, ‹_›, by config_simp; simp only [h14, h35, h20],
          by config_simp; simp only [h14, h35, h20], fun r a1 a2 => ?_, rfl, rfl, rfl, rfl⟩
        simp only [Config.nreg_mk]
        repeat (rw [Machine.upd_other _ _ _ (by omega)])
      obtain ⟨rfl, -⟩ := e3.det e1'
      have g1 : ∀ r, r ≠ 170034 → r ≠ 170031 → c1.nreg r = c.nreg r := fr1
      obtain ⟨N', hN', hsub⟩ :=
        granCall_sub (P := P) (C := C0) (N := N) (γ0 := gradeGran (g - 1)) (hp := hp) hsG hGr
          hG hWh hw1 (by rw [g1 _ (by rw [hAl]; decide) (by rw [hAl]; decide)]; exact hA)
          (by rw [g1 _ (by decide) (by decide)]; exact h30) l31
          (by rw [g1 _ (by decide) (by decide)]; exact hu.r11)
          (by rw [g1 _ (by decide) (by decide)]; exact hu.r20)
          (by rw [g1 _ (by decide) (by decide)]; exact hu.r25)
          (by rw [g1 _ (by decide) (by decide)]; exact hu.r26)
          (by rw [g1 _ (by decide) (by decide)]; exact hu.r29)
          (by rw [hm1]; exact hdesc C0 rfl rfl rfl) (by rw [hm1]; exact hdh) hd5 (by omega) rfl
          (by show gradeStart g i + gradeLen P.n g i + 1 ≤ P.n; exact hfit)
          (by rw [hm1]; exact hNW) hc (gradeGran_mono (by omega))
          (by rw [hm1]; omega) e4
      refine ⟨[], _, ?_, List.Forall₂.nil, hD0⟩
      unfold ChainStep
      rw [if_neg (by omega), if_neg (by rw [hQn]; exact ht2)]
      refine ⟨rfl, ?_, hcan⟩
      have e0 : N0.F (chainModel C0) (Qof P) = N'.F (chainModel C0) (Qof P) :=
        hN0.holds.F_eq hN' _ _
      have e1 : N.F (chainModel C0) (Qof P) = T (g - 1) (2 * i) :=
        hDc.F_eq (C := C0) hNW.holds rfl
      rw [e0, ← e1]; exact hsub

end proofs

end

end Chazelle.Refinement
