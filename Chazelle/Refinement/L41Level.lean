module

public import Chazelle.Refinement.L41PairL

/-!
# Refinement of Lemma 4.1, part 5: one level of the merge tree

`level_log`: under the hypotheses of `L41.level_exec`, every observed run of `levelS hook`
logs the merges of one level of the model (`Alg.PairLevel` with the target `lvTgt`), and the
new level array holds the nodes of the model's next level (`LevelD`).
-/

namespace Chazelle.Refinement

open Machine Machine.Stmt Programs Chazelle Chazelle.Core Chazelle.Core.L41 Chazelle.Merge
  Finset

@[expose] public section

theorem noHook_lvInit : NoHook lvInit := NoHook.of_hookFreeB (by decide)
theorem noHook_tgtS : NoHook tgtS := NoHook.of_hookFreeB (by decide)
theorem noHook_carryS : NoHook carryS := NoHook.of_hookFreeB (by decide)
theorem noHook_rbS : NoHook rbS := NoHook.of_hookFreeB (by decide)
theorem noHook_lvFin : NoHook lvFin := NoHook.of_hookFreeB (by decide)

theorem pairL_hook_fill (sM : Stmt) : (pairL hook).fill sM = pairL sM := by
  simp only [pairL, fill_whileLtN, pairS_hook_fill]

theorem levelS_hook_fill (sM : Stmt) : (levelS hook).fill sM = levelS sM := by
  simp only [levelS, fill_seq, pairL_hook_fill, noHook_lvInit.fill_eq, noHook_tgtS.fill_eq,
    noHook_carryS.fill_eq, noHook_rbS.fill_eq, noHook_lvFin.fill_eq]

theorem take_last_eq {α : Type*} (l : List α) (d : α) (h : 0 < l.length) :
    l.take (l.length - 1) ++ [l.getD (l.length - 1) d] = l := by
  conv_rhs => rw [← List.take_length (l := l)]
  rw [show l.length = l.length - 1 + 1 by omega, List.take_add_one,
    List.getElem?_eq_getElem (by omega), List.getD_eq_getElem _ _ (by omega)]
  simp

section proofs

variable {P : Polygon} {W : ℕ}

set_option maxHeartbeats 64000000 in
/-- **One level of the merge tree, observed.** -/
theorem level_log (hG : GoodEnv P) (hWh : hostWords P.n ≤ W) (hWn : P.n + 3 ≤ W)
    {sM : Stmt} {κ F G H : ℕ → ℕ} {X : MemCtx} {Ok : Polygon → Model → Prop}
    (hMM : MergeMeets sM κ F G H X Ok) (hXc : X.CapLocal)
    (hOk : ∀ C : Chain, C.P = Qof P → Ok P (chainModel C))
    {Step : Polygon → Alg.MergeEv → Prop}
    (hStep : ∀ c₀ c₁ k₀ ev, MergePre X Ok P W c₀ → Exec P W sM c₀ c₁ k₀ →
      ObsIO P (c₀, c₁) ev → Step P ev)
    {c : Config} (hw : WordsBounded W c) {A0 B hp hX γ₀ Gl : ℕ} {ns : List Shp}
    {nodes : List Alg.Node}
    (hj : 2 ≤ ns.length)
    (hA : c.nreg ALLOC = A0) (h66 : c.nreg 160066 = B) (h14 : c.nreg 160014 = ns.length)
    (h33 : c.nreg 160033 = γ₀) (h32 : c.nreg 160032 = Gl) (h00 : c.nreg 160000 = hX)
    (h24 : c.nreg 160024 = 1) (h80 : c.nreg 160080 = 2) (h81 : c.nreg 160081 = 5)
    (h83 : c.nreg 160083 = 3) (h84 : c.nreg 160084 = 4)
    (hL : LevelAt P c.nmem A0 B hp ns) (hc : Consec ns) (hB : B + 2 * ns.length ≤ A0)
    (hγ : ∀ k, k < ns.length → (nd ns k).2.2 ≤ γ₀)
    (hγ1 : ∀ k, k < ns.length → 1 ≤ (nd ns k).2.2)
    (hXh : X.holds P c.nmem hX A0) (hcap : γ₀ + fuseLoss ≤ X.cap P c.nmem hX)
    (htg : γ₀ + fuseLoss ≤ lvTgt Gl ns.length γ₀) (hγW : γ₀ + 1 ≤ W)
    (hbud : A0 + lvCost κ F G H ns γ₀ ≤ W)
    (hcorr : Corr nodes ns) (hLD : LevelD P c.nmem B ns nodes)
    {c' : Config} {k : ℕ} {L : List Call}
    (e : ExecH P W (Exec P W sM) (levelS hook) c c' k L) :
    ∃ evs outs, Alg.PairLevel (Step P) (Qof P) γ₀ (lvTgt Gl ns.length γ₀) nodes evs outs ∧
      LogDec P (L.map Call.io) evs ∧ Corr outs (pairUp ns (lvTgt Gl ns.length γ₀)) ∧
      LevelD P c'.nmem (c'.nreg 160066) (pairUp ns (lvTgt Gl ns.length γ₀)) outs := by
  have hAl : ALLOC = 9999 := rfl
  simp only [lvCost] at hbud
  set t := lvTgt Gl ns.length γ₀ with htdef
  set j := ns.length with hjdef
  have hlen' : (pairUp ns t).length = (j + 1) / 2 := pairUp_length ns t
  -- invert the template
  unfold levelS at e
  obtain ⟨c1, k1, kr1, L1, Lr1, x1, y1, -, hL1⟩ := e.seqInv
  obtain ⟨c2, k2, kr2, L2, Lr2, x2, y2, -, hL2⟩ := y1.seqInv
  obtain ⟨c3, k3, kr3, L3, Lr3, x3, y3, -, hL3⟩ := y2.seqInv
  obtain ⟨c4, k4, kr4, L4, Lr4, x4, y4, -, hL4⟩ := y3.seqInv
  obtain ⟨c5, k5, k6, L5, L6, x5, x6, -, hL5⟩ := y4.seqInv
  obtain ⟨e1, rfl⟩ := ExecH.closedExec noHook_lvInit x1
  obtain ⟨e2, rfl⟩ := ExecH.closedExec noHook_tgtS x2
  obtain ⟨e4, rfl⟩ := ExecH.closedExec noHook_carryS x4
  obtain ⟨e5, rfl⟩ := ExecH.closedExec noHook_rbS x5
  obtain ⟨e6, rfl⟩ := ExecH.closedExec noHook_lvFin x6
  have hLog : L.map Call.io = L3.map Call.io := by
    subst hL1 hL2 hL3 hL4 hL5; simp
  rw [hLog]
  -- 1. init
  obtain ⟨c1', k1', e1', hk1, hw1, i62, i64, i65, i67, i34, fr1, hm1, hrr1, hrm1, ho1⟩ :=
    lvInit_exec (P := P) hw h66 h14 h33 h24 hγW
  obtain ⟨rfl, -⟩ := e1.det e1'
  have r1 : ∀ r, 160000 ≤ r → r < 160034 → c1.nreg r = c.nreg r := fun r a b =>
    fr1 r (by omega) (by omega) (by omega) (by omega) (by omega)
  have r1' : ∀ r, 160067 < r → c1.nreg r = c.nreg r := fun r a =>
    fr1 r (by omega) (by omega) (by omega) (by omega) (by omega)
  -- 2. the target
  obtain ⟨c2', k2', e2', hk2, hw2, t34, fr2, hm2, hrr2, hrm2, ho2⟩ := tgtS_exec (P := P) hw1
  obtain ⟨rfl, -⟩ := e2.det e2'
  have t34' : c2.nreg 160034 = t := by
    rw [t34, r1 _ (by omega) (by omega), r1' _ (by omega), r1 _ (by omega) (by omega), i34, h14,
      h83, h32, htdef]
    unfold lvTgt; rfl
  have r2 : ∀ r, r ≠ 160034 → r ≠ 160062 → r ≠ 160064 → r ≠ 160065 → r ≠ 160067 →
      c2.nreg r = c.nreg r := fun r a1 a2 a3 a4 a5 => by
    rw [fr2 r a1]; exact fr1 r a2 a3 a4 a5 a1
  have m2 : c2.nmem = c.nmem := by rw [hm2, hm1]
  have hA2 : c2.nreg ALLOC = A0 := by
    rw [r2 _ (by rw [hAl]; omega) (by rw [hAl]; omega) (by rw [hAl]; omega)
      (by rw [hAl]; omega) (by rw [hAl]; omega)]; exact hA
  -- 3. the pair loop
  have hbud' : A0 + ∑ q ∈ range (j / 2), (pairCost κ F G H ns γ₀ q + 8) ≤ W := by
    have : ∑ q ∈ range (j / 2), (pairCost κ F G H ns γ₀ q + 8) ≤
        ∑ q ∈ range (j / 2), (pairCost κ F G H ns γ₀ q + 331) :=
      Finset.sum_le_sum fun _ _ => by omega
    omega
  have c2r : ∀ r, 160000 ≤ r → r < 160034 → c2.nreg r = c.nreg r := fun r a b =>
    r2 r (by omega) (by omega) (by omega) (by omega) (by omega)
  have c2r' : ∀ r, 160067 < r → c2.nreg r = c.nreg r := fun r a =>
    r2 r (by omega) (by omega) (by omega) (by omega) (by omega)
  obtain ⟨hst, evs, outs, hPL, hlog, hlo, hCD⟩ :=
    pairL_log hG hWh hWn hMM hXc hOk hStep (c0 := c2) (A0 := A0) (B := B)
      (hp := hp) (hX := hX) (γ₀ := γ₀) (tgt := t) (ns := ns) (nodes := nodes) (by omega) hA2
      ((fr2 _ (by omega)).trans i62) ((fr2 _ (by omega)).trans i65)
      ((fr2 _ (by omega)).trans i64) ((fr2 _ (by omega)).trans i67)
      (by rw [c2r _ (by omega) (by omega)]; exact h33) t34'
      (by rw [c2r _ (by omega) (by omega)]; exact h00)
      (by rw [c2r _ (by omega) (by omega)]; exact h24)
      (by rw [c2r' _ (by omega)]; exact h80)
      (by rw [c2r' _ (by omega)]; exact h81)
      (by rw [c2r' _ (by omega)]; exact h83)
      (by rw [c2r' _ (by omega)]; exact h84)
      (by rw [m2]; exact hL) hc hB hγ hγ1 (by rw [m2]; exact hXh) (by rw [m2]; exact hcap) htg
      hbud' hcorr (by rw [m2]; exact hLD) x3
  obtain ⟨hw3, c62, c65, c64, cA0, cA1, cm, crm, co, cr, crr, cX, ccap, ee, hee, hprev⟩ := hst
  have c3r : ∀ r, 160000 ≤ r → r < 160035 → r ≠ 160034 → c3.nreg r = c.nreg r := fun r a b h =>
    by rw [cr r (bandOK_l41 a (by omega)) (not_pairRG (by omega)) (by rw [hAl]; omega)]
       exact c2r r a (by omega)
  have c3r' : ∀ r, 160067 < r → r < 160090 → c3.nreg r = c.nreg r := fun r a b => by
    rw [cr r (bandOK_l41 (by omega) (by omega)) (not_pairRG (by omega)) (by rw [hAl]; omega)]
    exact c2r' r a
  have c3_24 : c3.nreg 160024 = 1 := by rw [c3r _ (by omega) (by omega) (by omega)]; exact h24
  have c3_83 : c3.nreg 160083 = 3 := by rw [c3r' _ (by omega) (by omega)]; exact h83
  have c3_80 : c3.nreg 160080 = 2 := by rw [c3r' _ (by omega) (by omega)]; exact h80
  have c3_14 : c3.nreg 160014 = j := by rw [c3r _ (by omega) (by omega) (by omega)]; exact h14
  set np := j / 2 with hnp
  have hsum8 : ∑ q ∈ range np, (pairCost κ F G H ns γ₀ q + 8) + 13 * ((j + 1) / 2) ≤
      ∑ q ∈ range np, (pairCost κ F G H ns γ₀ q + 331) + 13 * ((j + 1) / 2) := by
    have : ∑ q ∈ range np, (pairCost κ F G H ns γ₀ q + 8) ≤
        ∑ q ∈ range np, (pairCost κ F G H ns γ₀ q + 331) :=
      Finset.sum_le_sum fun _ _ => by omega
    omega
  -- the cells of the merged pairs, with their submaps at `c3`
  have hDm : ∀ q, q < np → NodeD P c3.nmem (c3.nmem (ee q + 1)) (nd ns (2 * q)).1
      ((nd ns (2 * q)).2.1 + (nd ns (2 * q + 1)).2.1) (ndA outs q).S :=
    hCD ee (fun q hq h1 => (hee q hq).2.2.1 h1) (fun h => hprev h)
  -- 4. the carry: the cells `e` of the next level, their submaps
  obtain ⟨ec, outs', hPL', c4A1, c4A2, m43, c4_64, c4_63, hcell, hlink, hDc, hNc, fr43, rr43,
      rm43, o43⟩ :
      ∃ (ec : ℕ → ℕ) (outs' : List Alg.Node),
        Alg.PairLevel (Step P) (Qof P) γ₀ t nodes evs outs' ∧
        c3.nreg ALLOC ≤ c4.nreg ALLOC ∧ c4.nreg ALLOC ≤ c3.nreg ALLOC + 3 ∧
        (∀ a, a < c3.nreg ALLOC → c4.nmem a = c3.nmem a) ∧
        c4.nreg 160064 = (pairUp ns t).length ∧
        c4.nreg 160063 = ec ((pairUp ns t).length - 1) ∧
        (∀ q, q < (pairUp ns t).length → ec q + 3 ≤ c4.nreg ALLOC) ∧
        (∀ q, q < (pairUp ns t).length → 1 ≤ q → c4.nmem (ec q + 2) = ec (q - 1)) ∧
        (∀ q, q < (pairUp ns t).length → NodeD P c4.nmem (c4.nmem (ec q + 1))
          (nd (pairUp ns t) q).1 (nd (pairUp ns t) q).2.1 (ndA outs' q).S) ∧
        (∀ q, q < (pairUp ns t).length → ∃ N₀,
          NFWithin c4.nmem (c4.nmem (ec q + 1)) (c4.nreg ALLOC) N₀) ∧
        (∀ r, ¬ PairRG r → r ≠ ALLOC → c4.nreg r = c3.nreg r) ∧ c4.rreg = c3.rreg ∧
        c4.rmem = c3.rmem ∧ c4.output = c3.output := by
    have hNm : ∀ q, q < np → ∃ N₀,
        NFWithin c3.nmem (c3.nmem (ee q + 1)) (c3.nreg ALLOC) N₀ := fun q hq => by
      obtain ⟨-, -, -, C', -, -, b3⟩ := hee q hq
      obtain ⟨-, -, -, -, -, -, N0, hN0, -⟩ := b3
      exact ⟨N0, hN0⟩
    unfold carryS at e4
    cases e4 with
    | ifLtN_true htc eb =>
      -- an odd last node is carried
      rw [c62, c3_14] at htc
      have hj1 : j - 1 = 2 * np := by omega
      obtain ⟨C, s1, m1, n1⟩ := hL (j - 1) (by omega)
      have hWc : c3.nreg ALLOC + 3 ≤ W := by
        have := cA1; omega
      obtain ⟨c4', k', eb', -, hw', w0, w1, w2, hm', hA', q63, q64, fr', hrr', hrm', ho'⟩ :=
        carryB_exec (P := P) hw3 rfl c65 rfl c64 c3_24 c3_83 hWc (by omega) (by omega)
      obtain ⟨rfl, -⟩ := eb.det eb'
      have hptr : B + 4 * np = B + 2 * (j - 1) := by omega
      have hcarry := nd_pairUp_carry ns t (by omega)
      rw [← hnp] at hcarry
      have hlp : (pairUp ns t).length = np + 1 := by rw [hlen']; omega
      have mem4 : ∀ a, a < c3.nreg ALLOC → c4.nmem a = c3.nmem a := fun a ha => hm' a (Or.inl ha)
      -- the carried node
      obtain ⟨hcs, hcm⟩ := hcorr.get (k := j - 1) (by omega)
      have hDlast : NodeD P c4.nmem (c4.nmem (c3.nreg ALLOC + 1)) (nd ns (j - 1)).1
          (nd ns (j - 1)).2.1 (ndA nodes (j - 1)).S := by
        rw [w1, hptr, cm _ (by omega), m2]
        have h0 := hLD (j - 1) (by omega)
        obtain ⟨-, -, -, -, -, -, N0, hN0, -⟩ := n1
        have hc3 : ∀ a, a < A0 → c4.nmem a = c.nmem a := fun a ha => by
          rw [mem4 a (by omega), cm a ha, m2]
        exact NodeD.agree hN0 h0 hc3
      refine ⟨fun q => if q = np then c3.nreg ALLOC else ee q,
        outs ++ [ndA nodes (j - 1)], ?_, by omega, by omega, mem4, by rw [q64, hlp],
        by rw [q63, hlp]; simp, fun q hq => ?_, fun q hq h1 => ?_, fun q hq => ?_,
        fun q hq => ?_, fun r h1 h2 => fr' r (by unfold PairRG at h1; omega)
          (by unfold PairRG at h1; omega) (by unfold PairRG at h1; omega)
          (by unfold PairRG at h1; omega) (by unfold PairRG at h1; omega)
          (by unfold PairRG at h1; omega) h2, hrr', hrm', ho'⟩
      · have h1 := take_last_eq nodes ⟨0, 0, ∅⟩ (by rw [hcorr.length]; omega)
        rw [hcorr.length, show j - 1 = 2 * np by omega] at h1
        have h2 := hPL.append (ys := [ndA nodes (2 * np)])
          (by rw [List.length_take, hcorr.length, Nat.min_eq_left (by omega)]; omega)
          (Alg.PairLevel.carry _)
        have h1' : nodes.take (2 * np) ++ [ndA nodes (2 * np)] = nodes := h1
        rw [h1', List.append_nil] at h2
        rw [show j - 1 = 2 * np by omega]; exact h2
      · rw [hlp] at hq
        rcases Nat.lt_or_ge q np with hq1 | hq1
        · simp only [show q ≠ np by omega, ite_false]; have := (hee q hq1).2.1; omega
        · simp only [show q = np by omega, ite_true]; omega
      · rw [hlp] at hq
        rcases Nat.lt_or_ge q np with hq1 | hq1
        · simp only [show q ≠ np by omega, show q - 1 ≠ np by omega, ite_false]
          have := (hee q hq1).2.1
          rw [mem4 _ (by omega)]; exact (hee q hq1).2.2.1 h1
        · have hq2 : q = np := by omega
          simp only [hq2, ite_true, show np - 1 ≠ np by omega, ite_false]
          rw [w2, hprev (by omega)]
      · rw [hlp] at hq
        rcases Nat.lt_or_ge q np with hq1 | hq1
        · simp only [show q ≠ np by omega, ite_false]
          have ha := (hee q hq1).2.1
          obtain ⟨N0, hN0⟩ := hNm q hq1
          rw [mem4 _ (by omega), nd_pairUp_merge ns t q (by omega), ndA_append_lt (by omega)]
          exact NodeD.agree hN0 (hDm q hq1) mem4
        · have hq2 : q = np := by omega
          simp only [hq2, ite_true]
          have hx : ndA (outs ++ [ndA nodes (j - 1)]) np = ndA nodes (j - 1) := by
            rw [← hlo]; exact ndA_append_len
          rw [hcarry]
          simpa only [hx] using hDlast
      · rw [hlp] at hq
        rcases Nat.lt_or_ge q np with hq1 | hq1
        · simp only [show q ≠ np by omega, ite_false]
          have ha := (hee q hq1).2.1
          obtain ⟨N0, hN0⟩ := hNm q hq1
          refine ⟨N0, ?_⟩
          rw [mem4 _ (by omega)]
          exact (hN0.transport mem4).mono (by omega)
        · have hq2 : q = np := by omega
          simp only [hq2, ite_true]
          obtain ⟨-, -, -, -, -, -, N0, hN0, -⟩ := n1
          refine ⟨N0, ?_⟩
          rw [w1, hptr, cm _ (by omega), m2]
          have hc3 : ∀ a, a < A0 → c4.nmem a = c.nmem a := fun a ha => by
            rw [mem4 a (by omega), cm a ha, m2]
          exact (hN0.transport hc3).mono (by omega)
    | ifLtN_false htc eb =>
      -- nothing to carry
      cases eb
      rw [c62, c3_14] at htc
      have heven : 2 * np = j := by omega
      have hlp : (pairUp ns t).length = np := by rw [hlen']; omega
      refine ⟨ee, outs, ?_, le_rfl, by omega, fun _ _ => rfl, by rw [c64, hlp],
        by rw [hlp, hprev (by omega)], fun q hq => ?_, fun q hq h1 => ?_, fun q hq => ?_,
        fun q hq => ?_, fun _ _ _ => rfl, rfl, rfl, rfl⟩
      · have : nodes.take (2 * np) = nodes :=
          List.take_of_length_le (by rw [hcorr.length]; omega)
        rw [this] at hPL; exact hPL
      · rw [hlp] at hq; exact (hee q hq).2.1
      · rw [hlp] at hq; exact (hee q hq).2.2.1 h1
      · rw [hlp] at hq
        rw [nd_pairUp_merge ns t q (by omega)]
        exact hDm q hq
      · rw [hlp] at hq; exact hNm q hq
  -- 5. the rebuild
  have hc4W : c4.nreg ALLOC + 2 * (pairUp ns t).length + 1 ≤ W := by
    rw [hlen']
    have : c3.nreg ALLOC ≤ A0 + ∑ q ∈ range np, (pairCost κ F G H ns γ₀ q + 8) := cA1
    omega
  have c4_24 : c4.nreg 160024 = 1 := by rw [fr43 _ (not_pairRG (by omega)) (by rw [hAl]; omega)]; exact c3_24
  have c4_80 : c4.nreg 160080 = 2 := by rw [fr43 _ (not_pairRG (by omega)) (by rw [hAl]; omega)]; exact c3_80
  obtain ⟨c5', k5', e5', -, hw5, a5, -, b94, hent, hout, fr54, -, -, -⟩ :=
    rbS_exec (P := P) e4.wb_right (J := (pairUp ns t).length) (e := ec) rfl c4_64 c4_24 c4_80
      (fun _ => c4_63) hcell hlink hc4W
  obtain ⟨rfl, -⟩ := e5.det e5'
  -- 6. the end
  obtain ⟨c6', k6', e6', -, -, f66, -, -, -, hm65, -, -, -⟩ := lvFin_exec (P := P) e5.wb_right
  obtain ⟨rfl, -⟩ := e6.det e6'
  refine ⟨evs, outs', hPL', hlog, hPL'.corr hcorr t, fun q hq => ?_⟩
  rw [f66, b94, hm65, (hent q hq).2]
  obtain ⟨N0, hN0⟩ := hNc q hq
  exact NodeD.agree hN0 (hDc q hq) fun a ha => hout a (Or.inl ha)

end proofs

end

end Chazelle.Refinement
