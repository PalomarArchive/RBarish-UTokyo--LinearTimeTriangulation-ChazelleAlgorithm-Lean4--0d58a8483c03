module

public import Chazelle.Refinement.L41Leaves

/-!
# Refinement of Lemma 4.1, part 8: Lemma 4.1 observed

* `l41_log`: under the hypotheses of `L41.l41_exec`, for every grade table `T` held by the
  up-phase data (`TableDec`), every observed run of the template `l41S hook` logs exactly the
  merge sequence of a run of the model `Alg.L41Run` for the portion `v_a … v_{a+L}` at grade `λ`,
  and the output normal form (register `160004`) decodes to its result;
* `MeetsH.of_log`: a filled template meeting a specification, and a log lemma, give `MeetsH`;
* `l41_meetsH`: the contract of `Lemma41Spec` (with the explicit cost bound `l41Big`, or any
  larger one) for the template, with the log property `L41Good`.
-/

namespace Chazelle.Refinement

open Machine Machine.Stmt Programs Chazelle Chazelle.Core Chazelle.Core.L41 Chazelle.Merge

@[expose] public section

theorem l41S_hook_fill (sM : Stmt) : (l41S hook).fill sM = l41S sM := by
  simp only [l41S, fill_seq, treeS_hook_fill, noHook_l41A.fill_eq, noHook_l41B.fill_eq,
    noHook_epiB.fill_eq]

/-- The precondition of `Lemma41Spec O`. -/
def L41Pre (O : OracleIface) : Polygon → ℕ → Config → Prop := fun P W c =>
  GoodEnv P ∧ hostWords P.n ≤ W ∧
    (gradeCtx O).holds P c.nmem (rd c bL41 0) (c.nreg ALLOC) ∧
    rd c bL41 3 ≤ c.nmem (rd c bL41 0) ∧ lemma41Start ≤ rd c bL41 3 ∧
    rd c bL41 1 + rd c bL41 2 + 1 ≤ P.n ∧
    2 ^ (rd c bL41 3 - 1) < rd c bL41 2 ∧ rd c bL41 2 ≤ 2 ^ rd c bL41 3

/-- The postcondition of `Lemma41Spec O`. -/
def L41Post : Polygon → Config → Config → Prop := fun P c c' =>
  ∃ C N, C.P = Qof P ∧ C.s = rd c bL41 1 ∧ C.m = rd c bL41 2 ∧
    Robust (c'.nreg ALLOC) c'.nmem (fun m => NFAt m (rd c' bL41 4) N) ∧
    IsCanonicalNF (chainModel C) (Qof P) N (gradeGran (rd c bL41 3)) 4

/-- **The log property of Lemma 4.1**: for every grade table `T` held at the handle of the
up-phase data, the calls decode into the merge sequence of a run of `Alg.L41Run` (grade
`rd 3`, start `rd 1`, length `rd 2`), whose result is the output normal form (`rd 4`). -/
def L41Good (Step : Polygon → Alg.MergeEv → Prop) :
    Polygon → ℕ → Config → Config → List Call → Prop := fun P _ c c' L =>
  ∀ T, TableDec P c.nmem (rd c bL41 0) T →
    ∃ evs S, Alg.L41Run (Step P) (Qof P) T (rd c bL41 3) (rd c bL41 1) (rd c bL41 2) evs S ∧
      LogDec P (L.map Call.io) evs ∧ NodeD P c'.nmem (rd c' bL41 4) (rd c bL41 1) (rd c bL41 2) S

/-- **From a specification and a log lemma**: if the filled template meets a specification and
every observed run from a configuration satisfying the precondition has a good log, the template
meets the specification with that log property. -/
theorem MeetsH.of_log {h s : Stmt} {bands : Finset ℕ} {Pre : Polygon → ℕ → Config → Prop}
    {Post : Polygon → Config → Config → Prop} {cost : Polygon → Config → ℕ}
    {Good : Polygon → ℕ → Config → Config → List Call → Prop}
    (hM : Meets (s.fill h) bands Pre Post cost)
    (hlog : ∀ P W c c' k L, WordsBounded W c → Pre P W c → c.nreg ALLOC + cost P c ≤ W →
      ExecH P W (Exec P W h) s c c' k L → Good P W c c' L) :
    MeetsH (callsOf h) s bands Pre Post cost Good := by
  intro P W c hw hpre hb
  obtain ⟨c', k, ex, hk, hpost, hf⟩ := hM P W c hw hpre hb
  obtain ⟨L, eH⟩ := exec_fill_iff.mp ex
  exact ⟨c', k, L, eH, hk, hpost, hf, hlog P W c c' k L hw hpre hb eH⟩

section proofs

variable {P : Polygon} {W : ℕ}

set_option maxHeartbeats 64000000 in
/-- **Lemma 4.1, observed.** -/
theorem l41_log {O : OracleIface} (hG : GoodEnv P) (hWh : hostWords P.n ≤ W)
    {sM : Stmt} {κ F G H : ℕ → ℕ} (hMM : MergeMeets sM κ F G H (gradeCtx O) OkModel)
    (hF : Monotone F) (hGm : Monotone G) (hH : Monotone H)
    {Step : Polygon → Alg.MergeEv → Prop}
    (hStep : ∀ c₀ c₁ k₀ ev, MergePre (gradeCtx O) OkModel P W c₀ → Exec P W sM c₀ c₁ k₀ →
      ObsIO P (c₀, c₁) ev → Step P ev)
    {c : Config} (hw : WordsBounded W c) {A h a L lam : ℕ}
    (hA : c.nreg ALLOC = A) (r0 : c.nreg 160000 = h) (r1 : c.nreg 160001 = a)
    (r2 : c.nreg 160002 = L) (r3 : c.nreg 160003 = lam)
    (hX : (gradeCtx O).holds P c.nmem h A) (hlΛ : lam ≤ c.nmem h) (h7 : 7 ≤ lam)
    (han : a + L + 1 ≤ P.n) (hL1 : 2 ^ (lam - 1) < L) (hL2 : L ≤ 2 ^ lam)
    (hbud : A + l41Big κ F G H lam a L ≤ W)
    {T : ℕ → ℕ → Set (Set Point)} (hT : TableDec P c.nmem h T)
    {c' : Config} {k : ℕ} {Lg : List Call}
    (e : ExecH P W (Exec P W sM) (l41S hook) c c' k Lg) :
    ∃ evs S, Alg.L41Run (Step P) (Qof P) T lam a L evs S ∧ LogDec P (Lg.map Call.io) evs ∧
      NodeD P c'.nmem (c'.nreg 160004) a L S := by
  have hAl : ALLOC = 9999 := rfl
  have hWn : P.n + 3 ≤ W := by unfold hostWords at hWh; omega
  have hR : Robust A c.nmem (fun m' => GradeRaw O P m' h A) := hX
  have hBig0 : 40 * lam ^ 2 + 169 * lam + 84 + 11 * (cover lam (a + L) a).length ≤
      l41Big κ F G H lam a L := by unfold l41Big; omega
  have hsqpos : lam ≤ lam ^ 2 := by nlinarith
  -- invert the template
  unfold l41S at e
  obtain ⟨c5, k5, kr5, L5, Lr5, x5, y5, -, hL5⟩ := e.seqInv
  obtain ⟨c8, k8, kr8, L8, Lr8, x8, y8, -, hL8⟩ := y5.seqInv
  obtain ⟨c9, k9, k10, L9, L10, x9, x10, -, hL9⟩ := y8.seqInv
  obtain ⟨e5, rfl⟩ := ExecH.closedExec noHook_l41A x5
  obtain ⟨e8, rfl⟩ := (ExecH.closedExec noHook_l41B x8)
  obtain ⟨e10, rfl⟩ := ExecH.closedExec noHook_epiB x10
  have hLog : Lg.map Call.io = L9.map Call.io := by
    subst hL5 hL8 hL9; simp
  rw [hLog]
  -- the prologue
  obtain ⟨c5', k5', e5', hk5, hk5', hw5, h5A, hhost, m5c, rr5, rm5, o5, fr5, s00, s10, s11, s14,
      s15, s20, s21, s22, s24, s26, s27, s32, s33, s80, s81, s82, s83, s84, s87⟩ :=
    l41A_exec hG hWh hw hA r0 r1 r2 r3 hR hlΛ h7 han hL1 hL2 (by omega)
  obtain ⟨rfl, -⟩ := e5.det e5'
  -- the leaves
  obtain ⟨c8', k8', e8', hk8, hw8, h8A, h8Ak, hLev, m8c, s8_14, s8_66, fr8, rr8, rm8, o8⟩ :=
    l41B_exec hG hWh hw5 hR hlΛ h7 han hL1 hL2 m5c hhost h5A s10 s11 s14 s15 s20 s21 s22 s24
      s26 s27 s81 s82 s87 (by omega)
  obtain ⟨rfl, -⟩ := e8.det e8'
  have hLD0 := leaves_log hG hWh hw5 hR hlΛ h7 han hL1 hL2 m5c h5A s10 s11 s14 s15 s20 s21 s22
    s24 s26 s27 s81 s82 s87 (by omega) hT x8
  have hj2l : (cover lam (a + L) a).length ≤ 2 * lam := cover_length_le (by omega) (by omega)
  have hj2 : 2 ≤ (cover lam (a + L) a).length := two_le_cover (by omega) (by omega)
  obtain ⟨j, hj⟩ : ∃ j, (cover lam (a + L) a).length = j := ⟨_, rfl⟩
  rw [hj] at hk8 h8A hLev s8_14 s8_66 hj2l hj2 hBig0 hLD0
  have c85 : ∀ r, 160000 ≤ r → r < 160090 → ¬ CovRG r → ¬ L0RG r → r ≠ 160066 →
      c8.nreg r = c5.nreg r := fun r a1 a2 a3 a4 a5 => fr8 r a3 a4 a5 (by rw [hAl]; omega)
  have s8 : ∀ r, (r = 160000 ∨ r = 160024 ∨ r = 160032 ∨ r = 160033 ∨ r = 160080 ∨
      r = 160081 ∨ r = 160083 ∨ r = 160084) → c8.nreg r = c5.nreg r := fun r hr =>
    c85 r (by omega) (by omega) (by unfold CovRG AscRG; omega) (by unfold L0RG; omega) (by omega)
  -- the merge tree
  have hlen0 : (leafShp lam (a + L) a).length = j := by rw [leafShp_length, hj]
  have hgran0 := leafShp_gran (lam := lam) (b := a + L) (a := a)
  have hstep := gradeGran_step (lam - 1)
  rw [show lam - 1 + 1 = lam by omega] at hstep
  have hcj : Nat.clog 2 j ≤ Nat.clog 2 lam + 1 := clog_le_of_le_two_mul hj2l
  have hfl : fuseLoss = 1 := rfl
  have hGcap := gradeGran_cap (g := lam) h7
  have hG0cl : gradeGran (lam - 1) + Nat.clog 2 j ≤ gradeGran lam := by
    rw [hfl] at hstep; omega
  have hXs : (gradeCtx O).holds P c8.nmem h (c8.nreg ALLOC) := by
    rw [h8A]
    exact (gradeCtx O).mono _ _ _ _ _ (by omega)
      ((gradeCtx O).local_ _ _ _ _ _ (fun x hx => (m8c x hx).symm) hX)
  have hst0 : TreeSt P W (gradeCtx O) c8 (c8.nreg ALLOC) A h (gradeGran lam) a L
      (leafShp lam (a + L) a) (gradeGran (lam - 1)) c8 := by
    refine ⟨hw8, by rw [s8_14, hlen0], by rw [s8 _ (by decide)]; exact s33,
      ⟨A + 7 + 6 * j, s8_66, by rw [h8A, hlen0]; omega, by rw [h8A]; exact hLev⟩,
      leafShp_consec _ _ _, by omega, leafShp_first (lam := lam) (b := a + L) (a := a) (by omega),
      by rw [leafShp_sum]; omega, fun k hk => (hgran0 k hk).1,
      fun k hk => (hgran0 k hk).2, fun h1 => by omega, by rw [hlen0]; exact hG0cl, le_rfl,
      fun _ _ => rfl, fun _ _ => rfl, rfl, fun _ _ _ _ => rfl, fun _ _ _ => rfl, hXs, rfl⟩
  have hPI : PInv (gradeGran (lam - 1)) (gradeGran lam) j L (leafKb lam a L)
      (leafShp lam (a + L) a) (gradeGran (lam - 1)) := by
    refine ⟨by omega, by omega, by rw [leafShp_sum]; omega, by rw [hlen0]; exact hG0cl,
      le_rfl, le_rfl, fun x hx hxl => ?_⟩
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
    have := (hgran0 k hk).1
    unfold nd at this
    rw [List.getD_eq_getElem _ _ hk] at this
    unfold leafP at hxl
    simp only [decide_eq_false_iff_not] at hxl
    omega
  have hTC := totCost_le κ F G H hF hGm hH (Gl := gradeGran lam) (G0 := gradeGran (lam - 1))
    (J := j) (L := L)
    (LS0 := leafKb lam a L) j (leafShp lam (a + L) a) (gradeGran (lam - 1)) (by omega) hPI
  rw [hlen0] at hTC
  have hBig2 : 40 * lam ^ 2 + 169 * lam + 84 + 11 * j +
      Nat.clog 2 j * (lvBound κ F G H (gradeGran lam) (gradeGran (lam - 1)) j L
        (leafKb lam a L) + 2) = l41Big κ F G H lam a L := by unfold l41Big; rw [hj]
  have hGcapX : gradeGran lam ≤ (gradeCtx O).cap P c8.nmem h := by
    show gradeGran lam ≤ 2 ^ (c8.nmem h - 1)
    have hh : h < A := le_lt hR (x := h) (v := topGrade P.n + 1) fun m' _ hm' => hm'.1
    rw [m8c h hh]
    have : 2 ^ (lam - 1) ≤ 2 ^ (c.nmem h - 1) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hcorr0 : Corr (Alg.leaves T lam a L) (leafShp lam (a + L) a) := corr_leaves T lam a L
  obtain ⟨evs, r, htree, hlog, ns', γ', hst9, hlen', hcorr9, hroot⟩ :=
    tree_log hG hWh hWn hMM (gradeCtx_capLocal O) (fun C hC => okModel_chain hG C hC) hStep
      (by rw [s8 _ (by decide)]; exact s32) (by rw [s8 _ (by decide)]; exact s00)
      (by rw [s8 _ (by decide)]; exact s24) (by rw [s8 _ (by decide)]; exact s80)
      (by rw [s8 _ (by decide)]; exact s81) (by rw [s8 _ (by decide)]; exact s83)
      (by rw [s8 _ (by decide)]; exact s84) hGcapX (by omega) j (leafShp lam (a + L) a)
      (gradeGran (lam - 1)) c8 (by omega) hst0 (by rw [h8A]; omega) (Alg.leaves T lam a L)
      hcorr0 (by rw [s8_66]; exact hLD0) x9
  obtain ⟨hw9, -, -, ⟨B9, h9_66, hB9, -⟩, -, -, hfirst, hsum, -, -, -, -, -, -, -, -, fr98, -, -, -⟩ := hst9
  -- the root
  have hroot_s : (nd ns' 0).1 = a := hfirst
  have hroot_m : (nd ns' 0).2.1 = L := by
    obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp hlen'
    subst hx
    simpa [nd] using hsum
  have s9_24 : c9.nreg 160024 = 1 := by
    rw [fr98 _ (bandOK_l41 (by decide) (by decide)) (by unfold LvRG PairRG DescRG RbRG; decide)
      (by rw [hAl]; decide), s8 _ (by decide)]; exact s24
  have hB9W : c9.nreg 160066 + 1 ≤ W := by rw [h9_66]; have := hw9.1 ALLOC; omega
  obtain ⟨c10', k10', e10', -, -, t04, -, hm10, -, -, -⟩ :=
    epiB_exec (P := P) hw9 rfl s9_24 hB9W
  obtain ⟨rfl, -⟩ := e10.det e10'
  refine ⟨evs, r.S, ⟨r, htree, rfl⟩, hlog, ?_⟩
  rw [t04, hm10]
  rw [hroot_s, hroot_m] at hroot
  exact hroot

/-- **Lemma 4.1 for the template** (`Lemma41Spec`'s contract with any cost bound above
`l41Big`): every run logs the merges of `Alg.L41Run` for the chain and the grade in the
registers (`L41Good`). -/
theorem l41_meetsH {O : OracleIface} {sM : Stmt} {κ F G H : ℕ → ℕ}
    (hMM : MergeMeets sM κ F G H (gradeCtx O) OkModel)
    (hF : Monotone F) (hGm : Monotone G) (hH : Monotone H)
    {Step : Polygon → Alg.MergeEv → Prop}
    (hStep : ∀ P W c₀ c₁ k₀ ev, MergePre (gradeCtx O) OkModel P W c₀ → Exec P W sM c₀ c₁ k₀ →
      ObsIO P (c₀, c₁) ev → Step P ev)
    {cost : Polygon → Config → ℕ}
    (hcost : ∀ P W c, L41Pre O P W c →
      l41Big κ F G H (rd c bL41 3) (rd c bL41 1) (rd c bL41 2) ≤ cost P c) :
    MeetsH (callsOf sM) (l41S hook) l41Bands (L41Pre O) L41Post cost (L41Good Step) := by
  refine MeetsH.of_log ?_ ?_
  · rw [l41S_hook_fill]
    intro P W c hw hpre hb
    obtain ⟨hG, hWh, hX, hΛ, h7, han, hL1, hL2⟩ := hpre
    have hB := hcost P W c ⟨hG, hWh, hX, hΛ, h7, han, hL1, hL2⟩
    obtain ⟨c', k, ex, hk, hpost, hfr⟩ :=
      l41_exec hG hWh hMM hF hGm hH hw rfl rfl rfl rfl rfl hX hΛ h7 han hL1 hL2
        (le_trans (Nat.add_le_add_left hB _) hb)
    exact ⟨c', k, ex, le_trans hk hB, hpost, hfr⟩
  · intro P W c c' k L hw hpre hb e T hT
    obtain ⟨hG, hWh, hX, hΛ, h7, han, hL1, hL2⟩ := hpre
    have hB := hcost P W c ⟨hG, hWh, hX, hΛ, h7, han, hL1, hL2⟩
    exact l41_log hG hWh hMM hF hGm hH (hStep P W) hw rfl rfl rfl rfl rfl hX hΛ h7 han hL1 hL2
      (le_trans (Nat.add_le_add_left hB _) hb) hT e

end proofs

end

end Chazelle.Refinement
