module

public import Chazelle.Refinement.UpBase

/-!
# Refinement of the up phase, part 2: coarsening and the call of Lemma 4.1

* `granCall_sub`: under the hypotheses of `Up.granCall_exec`, after every run of `granCall sG`
  the normal form in `170031` decodes to a subfamily of the input normal form (granularity
  enforcement only removes chords, `GranularizeSpec`);
* `l41Call_log`: under the hypotheses of `Up.l41Call_exec`, with a Lemma 4.1 template whose
  observed runs satisfy `L41Good`, every observed run of `l41Call` logs a run of `Alg.L41Run`
  for the chain `(s, len)` at grade `g`, whose result is the normal form in `170031`.
-/

namespace Chazelle.Refinement

open Machine Machine.Stmt Programs Chazelle Chazelle.Core Chazelle.Core.L41 Chazelle.Core.Up

@[expose] public section

section proofs

variable {P : Polygon} {W : ℕ}

theorem noHook_mdB : NoHook mdB := NoHook.of_hookFreeB (by decide)

set_option maxHeartbeats 32000000 in
/-- **Coarsening removes chords.** -/
theorem granCall_sub {sG : Stmt} (hsG : NoHook sG) {κG : ℕ → ℕ} (hGr : GranM sG κG)
    (hG : GoodEnv P) (hWh : hostWords P.n ≤ W) {c : Config} (hw : WordsBounded W c)
    {MD B F γ γ0 hp : ℕ} {C : Chain} {N : NF}
    (hA : c.nreg ALLOC = MD) (h30 : c.nreg 170030 = B) (h31 : c.nreg 170031 = F)
    (h11 : c.nreg 170011 = γ) (h20 : c.nreg 170020 = 1) (h25 : c.nreg 170025 = 4)
    (h26 : c.nreg 170026 = 6) (h29 : c.nreg 170029 = 0)
    (hd : ChainDescAt c.nmem B (Qof P) (Host.whole P.n) C) (hBh : c.nmem B = hp)
    (hB5 : B + 5 ≤ MD) (hhp : hp + 7 ≤ MD) (hCP : C.P = Qof P) (hCn : C.s + C.m + 1 ≤ P.n)
    (hNW : NFWithin c.nmem F MD N) (hc : IsCanonicalNF (chainModel C) (Qof P) N γ0 4)
    (hγ : γ0 ≤ γ)
    (hbud : MD + 6 + κG 4 * (c.nmem F * (Nat.clog 2 (c.nmem F) + 1) + 1) ≤ W)
    {c' : Config} {k : ℕ} (e : Exec P W (granCall sG) c c' k) :
    ∃ N', NFAt c'.nmem (c'.nreg 170031) N' ∧
      N'.F (chainModel C) (Qof P) ⊆ N.F (chainModel C) (Qof P) := by
  have hAl : ALLOC = 9999 := rfl
  have hQn : (Qof P).n = P.n := shear_n _ _
  have hn1 : 1 ≤ P.n := by have := C.one_le; omega
  have eH := ExecH.ofExec_noHook (R := fun _ _ _ => False)
    (.seq noHook_mdB (.seq (NoHook.of_hookFreeB (by decide)) (.seq hsG
      (NoHook.of_hookFreeB (by decide))))) e
  unfold granCall at eH
  obtain ⟨c1, k1, kr1, L1, Lr1, x1, y1, -, -⟩ := eH.seqInv
  obtain ⟨c2, k2, kr2, L2, Lr2, x2, y2, -, -⟩ := y1.seqInv
  obtain ⟨c3, k3, k4, L3, L4, x3, x4, -, -⟩ := y2.seqInv
  obtain ⟨e1, -⟩ := ExecH.closedExec noHook_mdB x1
  obtain ⟨e2, -⟩ := ExecH.closedExec (NoHook.of_hookFreeB (by decide)) x2
  obtain ⟨e3, -⟩ := ExecH.closedExec hsG x3
  obtain ⟨e4, -⟩ := ExecH.closedExec (NoHook.of_hookFreeB (by decide)) x4
  obtain ⟨c1', k1', e1', hk1, hw1, m1A, m170, m1z, m1w, m1out, fr1, hrr1, hrm1, ho1⟩ :=
    mdB_exec (P := P) hw hA h30 h20 h26 h29 hB5 (by omega)
  obtain ⟨rfl, -⟩ := e1.det e1'
  have g1 : ∀ r, 170000 ≤ r → r < 170070 → c1.nreg r = c.nreg r := fun r a b =>
    fr1 r (by unfold MdRG; omega) (by rw [hAl]; omega)
  obtain ⟨c2', k2', e2', hk2, hw2, i0, i1, i2, i3, fr2, hm2, hrr2, hrm2, ho2⟩ : ∃ c2 k2, Exec P W
      (block [.copyN 90000 170070, .copyN 90001 170031, .copyN 90002 170025,
        .copyN 90003 170011]) c1 c2 k2 ∧ k2 = 4 ∧ WordsBounded W c2 ∧
      c2.nreg 90000 = MD ∧ c2.nreg 90001 = F ∧ c2.nreg 90002 = 4 ∧ c2.nreg 90003 = γ ∧
      (∀ r, r ≠ 90000 → r ≠ 90001 → r ≠ 90002 → r ≠ 90003 → c2.nreg r = c1.nreg r) ∧
      c2.nmem = c1.nmem ∧ c2.rreg = c1.rreg ∧ c2.rmem = c1.rmem ∧ c2.output = c1.output := by
    exec_block
    all_goals try (config_simp; omega)
    refine ⟨rfl, ‹_›, by config_simp; exact m170,
      by config_simp; rw [g1 _ (by decide) (by decide)]; exact h31,
      by config_simp; rw [g1 _ (by decide) (by decide)]; exact h25,
      by config_simp; rw [g1 _ (by decide) (by decide)]; exact h11,
      fun r a1 a2 a3 a4 => ?_, rfl, rfl, rfl, rfl⟩
    simp only [Config.nreg_mk]
    repeat (rw [Machine.upd_other _ _ _ (by omega)])
  obtain ⟨rfl, -⟩ := e2.det e2'
  have hA2 : c2.nreg ALLOC = MD + 6 := by
    rw [fr2 _ (by rw [hAl]; decide) (by rw [hAl]; decide) (by rw [hAl]; decide)
      (by rw [hAl]; decide)]; exact m1A
  have mem2 : ∀ a, a < MD → c2.nmem a = c.nmem a := fun a ha => by
    rw [hm2]; exact m1out a (Or.inl ha)
  have hHA : HostAt c.nmem hp (Host.whole P.n) := by have := hd.1; rwa [hBh] at this
  have hHA2 : HostAt c2.nmem hp (Host.whole P.n) :=
    hostAt_agree hHA rfl (by omega) mem2
  obtain ⟨-, d1, d2, d3, d4, d5⟩ := hd
  have w : ∀ j, j < 5 → c2.nmem (MD + 1 + j) = c.nmem (B + j) := fun j hj => by
    rw [hm2]; exact m1w j hj
  have hdesc : ChainDescAt c2.nmem (MD + 1) (Qof P) (Host.whole P.n) C := by
    refine ⟨?_, d1, ?_, ?_, ?_, ?_⟩
    · have := w 0 (by norm_num); simp only [Nat.add_zero] at this
      rw [this, hBh]; exact hHA2
    · have := w 1 (by norm_num); rw [this]; exact d2
    · have := w 2 (by norm_num); rw [this]; exact d3
    · have := w 3 (by norm_num); rw [this]; exact d4
    · have := w 4 (by norm_num); rw [this]; exact d5
  have hz : c2.nmem MD = 0 := by rw [hm2]; exact m1z
  have hwf : ModelDescWF P (c2.nreg ALLOC) c2.nmem MD := by
    rw [hA2]
    refine ⟨le_rfl, fun _ => ⟨by omega, fun H C' hC' => ?_⟩⟩
    have e0 : c2.nmem (MD + 1) = hp := by
      have := w 0 (by norm_num); simp only [Nat.add_zero] at this; rw [this, hBh]
    have hH : H = Host.whole P.n := hostAt_unique hC'.1 (by rw [e0]; exact hHA2)
    subst hH
    refine ⟨by simp [Host.whole], hostWF_whole hn1, by rw [e0]; simp [Host.whole]; omega, ?_⟩
    have hs' : C'.s = C.s := by rw [← hC'.2.2.1, ← hdesc.2.2.1]
    have hP' : C'.P = Qof P := by
      rw [hC'.2.1]; have := L41.poly_whole (Qof P) (by omega); rw [hQn] at this; exact this
    rw [hs', hP', hQn]; omega
  have hQ : (Qof P).Simple := (shearInvariance (epsOf P) P).1 hG.1
  have hNW2 : NFWithin c2.nmem F (c2.nreg ALLOC) N := by
    rw [hA2]; exact (hNW.transport mem2).mono (by omega)
  have hFlt : F < MD := nfWithin_lt hNW
  have q1 : 1 ≤ rd c2 bGran 2 := by show 1 ≤ c2.nreg 90002; omega
  have q2 : ModelDescWF P (c2.nreg ALLOC) c2.nmem (rd c2 bGran 0) := by
    show ModelDescWF P _ c2.nmem (c2.nreg 90000); rw [i0]; exact hwf
  have q3 : ModelDescAt c2.nmem (rd c2 bGran 0) (Qof P) (chainModel C) := by
    show ModelDescAt c2.nmem (c2.nreg 90000) (Qof P) (chainModel C)
    rw [i0]; exact Or.inl ⟨hz, _, C, hdesc, rfl⟩
  have q4 : NFWithin c2.nmem (rd c2 bGran 1) (c2.nreg ALLOC) N := by
    show NFWithin c2.nmem (c2.nreg 90001) (c2.nreg ALLOC) N; rw [i1]; exact hNW2
  have q5 : (chainModel C).DegLe (N.F (chainModel C) (Qof P)) (rd c2 bGran 2) := by
    show (chainModel C).DegLe _ (c2.nreg 90002); rw [i2]; exact hc.2.1
  have q6 : (chainModel C).Semigranular (N.F (chainModel C) (Qof P)) (rd c2 bGran 3) := by
    show (chainModel C).Semigranular _ (c2.nreg 90003)
    rw [i3]; exact Model.Granular.semigranular_of_le _ hc.2.2.1 hγ
  have q7 : c2.nreg ALLOC + κG (rd c2 bGran 2) * (c2.nmem (rd c2 bGran 1) *
      (Nat.clog 2 (c2.nmem (rd c2 bGran 1)) + 1) + 1) ≤ W := by
    show c2.nreg ALLOC + κG (c2.nreg 90002) * (c2.nmem (c2.nreg 90001) *
      (Nat.clog 2 (c2.nmem (c2.nreg 90001)) + 1) + 1) ≤ W
    rw [hA2, i1, i2, hm2, m1out _ (Or.inl hFlt)]; omega
  obtain ⟨c3', k3', e3', -, hpost, -⟩ := hGr P W c2 hw2
    ⟨hG, hWh, q1, q2, chainModel C, N, q3, Or.inl ⟨C, by rw [hCP]; exact hQ, rfl⟩, q4, hc.1, q5,
      q6⟩ q7
  obtain ⟨rfl, -⟩ := e3.det e3'
  obtain ⟨N', -, hNW', hsub, -⟩ := hpost _ N q3 q4.holds
  obtain ⟨c4', k4', e4', -, -, o31, -, hm4, -, -, -⟩ : ∃ c4 k4, Exec P W
      (block [.copyN 170031 90004]) c3 c4 k4 ∧ k4 = 1 ∧ WordsBounded W c4 ∧
      c4.nreg 170031 = c3.nreg 90004 ∧ (∀ r, r ≠ 170031 → c4.nreg r = c3.nreg r) ∧
      c4.nmem = c3.nmem ∧ c4.rreg = c3.rreg ∧ c4.rmem = c3.rmem ∧ c4.output = c3.output := by
    have hw3 := e3.wb_right
    exec_block
    all_goals try (config_simp; omega)
    refine ⟨rfl, ‹_›, by config_simp, fun r a1 => ?_, rfl, rfl, rfl, rfl⟩
    simp only [Config.nreg_mk]
    repeat (rw [Machine.upd_other _ _ _ (by omega)])
  obtain ⟨rfl, -⟩ := e4.det e4'
  refine ⟨N', ?_, hsub⟩
  rw [o31, hm4]; exact hNW'.holds

end proofs

end

end Chazelle.Refinement
