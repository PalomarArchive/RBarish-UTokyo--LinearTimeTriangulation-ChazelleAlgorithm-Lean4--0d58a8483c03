module

public import Chazelle.Refinement.L41Base
public import Chazelle.Refinement.HookDet

/-!
# Refinement of Lemma 4.1, part 2: one merge step

`pairS_log`: under the hypotheses of `L41.pairS_exec`, every observed run of the template
`pairS hook` (calls of a merge program `sM` meeting `MergeMeets`) logs exactly one call, which
decodes (`ObsIO`) into the merge event of the two nodes (`Alg.IsMergeOf`: their junction, their
submaps, the bound `γ₀`, the target and the cap `4`), satisfies the merge step `Step`, and whose
result is the submap of the new cell (the normal form at `mem (E + 1)`, `E = reg 160063`).

The proof inverts the template and identifies the intermediate configurations with those of the
exec lemmas of the pieces (`Exec.det`); the reasoning is that of `pairS_exec`.
-/

namespace Chazelle.Refinement

open Machine Machine.Stmt Programs Chazelle Chazelle.Core Chazelle.Core.L41 Chazelle.Merge
  SweepPrim SignK WalkKey

@[expose] public section

theorem noHook_preB : NoHook preB := NoHook.of_hookFreeB (by decide)
theorem noHook_descS : NoHook descS := NoHook.of_hookFreeB (by decide)
theorem noHook_setupB : NoHook setupB := NoHook.of_hookFreeB (by decide)
theorem noHook_postB : NoHook postB := NoHook.of_hookFreeB (by decide)

theorem pairS_hook_fill (sM : Stmt) : (pairS hook).fill sM = pairS sM := by
  simp only [pairS, fill_seq, fill_hook, noHook_preB.fill_eq, noHook_descS.fill_eq,
    noHook_setupB.fill_eq, noHook_postB.fill_eq]

section proofs

variable {P : Polygon} {W : ℕ}

set_option maxHeartbeats 16000000 in
/-- **One merge step, observed.** -/
theorem pairS_log (hG : GoodEnv P) (hWh : hostWords P.n ≤ W) (hWn : P.n + 3 ≤ W)
    {sM : Stmt} {κ F G H : ℕ → ℕ} {X : MemCtx} {Ok : Polygon → Model → Prop}
    (hMM : MergeMeets sM κ F G H X Ok) (hXc : X.CapLocal)
    (hOk : ∀ C : Chain, C.P = Qof P → Ok P (chainModel C))
    {Step : Polygon → Alg.MergeEv → Prop}
    (hStep : ∀ c₀ c₁ k₀ ev, MergePre X Ok P W c₀ → Exec P W sM c₀ c₁ k₀ →
      ObsIO P (c₀, c₁) ev → Step P ev)
    {c : Config} (hw : WordsBounded W c)
    {A ptr prev i j hX γ₀ tgt hp d1 f1 d2 f2 γ1 γ2 : ℕ} {C1 C2 : Chain}
    {x y : Alg.Node}
    (hA : c.nreg ALLOC = A) (h65 : c.nreg 160065 = ptr) (h63 : c.nreg 160063 = prev)
    (h62 : c.nreg 160062 = i) (h64 : c.nreg 160064 = j) (h33 : c.nreg 160033 = γ₀)
    (h34 : c.nreg 160034 = tgt) (h00 : c.nreg 160000 = hX)
    (h24 : c.nreg 160024 = 1) (h80 : c.nreg 160080 = 2) (h81 : c.nreg 160081 = 5)
    (h83 : c.nreg 160083 = 3) (h84 : c.nreg 160084 = 4)
    (m1 : c.nmem ptr = d1) (m2 : c.nmem (ptr + 1) = f1) (m3 : c.nmem (ptr + 2) = d2)
    (m4 : c.nmem (ptr + 3) = f2)
    (hn1 : NodeOK P c.nmem A hp d1 f1 C1 γ1) (hn2 : NodeOK P c.nmem A hp d2 f2 C2 γ2)
    (hxs : x.s = C1.s) (hxm : x.m = C1.m) (hym : y.m = C2.m)
    (hd1 : NodeD P c.nmem f1 C1.s C1.m x.S) (hd2 : NodeD P c.nmem f2 C2.s C2.m y.S)
    (hγ1 : γ1 ≤ γ₀) (hγ2 : γ2 ≤ γ₀) (hcons : C2.s = C1.s + C1.m)
    (hXh : X.holds P c.nmem hX A) (hcap : γ₀ + fuseLoss ≤ X.cap P c.nmem hX)
    (htg : γ₀ + fuseLoss ≤ tgt)
    (hptr : ptr + 4 ≤ W) (hi : i + 2 ≤ W) (hj : j + 1 ≤ W)
    (hbud : A + 5 + mergeCostV κ F G H (c.nmem f1) (c.nmem f2) γ₀ (C1.m + C2.m) + 3 ≤ W)
    {c' : Config} {k : ℕ} {L : List Call}
    (e : ExecH P W (Exec P W sM) (pairS hook) c c' k L) :
    ∃ ev, LogDec P (L.map Call.io) [ev] ∧ Step P ev ∧
      Alg.IsMergeOf (Qof P) x y γ₀ tgt ev ∧
      NodeD P c'.nmem (c'.nmem (c'.nreg 160063 + 1)) C1.s (C1.m + C2.m) ev.S' := by
  have hAl : ALLOC = 9999 := rfl
  have hQn : (Qof P).n = P.n := shear_n _ _
  have hn1c := hn1
  have hn2c := hn2
  obtain ⟨d1a, d1P, d1h, d1A, hpA, d1n, N1, hN1, hc1⟩ := hn1
  obtain ⟨d2a, d2P, d2h, d2A, -, d2n, N2, hN2, hc2⟩ := hn2
  have hlen : C1.m + C2.m + 1 ≤ C1.P.n := by rw [d1P, hQn]; omega
  have hAW : A + 5 ≤ W := by omega
  -- invert the template
  unfold pairS at e
  obtain ⟨c1, k1, kr1, L1, Lr1, x1, y1, -, hL1⟩ := e.seqInv
  obtain ⟨c2, k2, kr2, L2, Lr2, x2, y2, -, hL2⟩ := y1.seqInv
  obtain ⟨c3, k3, kr3, L3, Lr3, x3, y3, -, hL3⟩ := y2.seqInv
  obtain ⟨c4, k4, k5, L4, L5, x4, x5, -, hL4⟩ := y3.seqInv
  obtain ⟨e1, rfl⟩ := ExecH.closedExec noHook_preB x1
  obtain ⟨e2, rfl⟩ := ExecH.closedExec noHook_descS x2
  obtain ⟨e3, rfl⟩ := ExecH.closedExec noHook_setupB x3
  obtain ⟨e4, rfl⟩ := ExecH.hookCall x4
  obtain ⟨e5, rfl⟩ := ExecH.closedExec noHook_postB x5
  subst hL1 hL2 hL3 hL4
  -- 1. the loads
  obtain ⟨c1', k1', e1', hk1, hw1, l35, l90, l36, l91, l37, lA, fr1, hm1, hrr1, hrm1, ho1⟩ :=
    preB_exec (P := P) hw h65 h24 h81 hA (by omega) hAW
  obtain ⟨rfl, -⟩ := e1.det e1'
  rw [m1] at l35; rw [m2] at l90; rw [m3] at l36; rw [m4] at l91
  have c1r : ∀ r, 160000 ≤ r → r < 160035 → c1.nreg r = c.nreg r := fun r a b =>
    fr1 r (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by rw [hAl]; omega)
  -- 2. the descriptor of the union
  have hd1c : ChainDescAt c1.nmem d1 (Qof P) (Host.whole P.n) C1 := by rw [hm1]; exact d1a
  have hd2c : ChainDescAt c1.nmem d2 (Qof P) (Host.whole P.n) C2 := by rw [hm1]; exact d2a
  obtain ⟨c2', k2', e2', hk2, hw2, -, t0, t1, t2, t3, t4, hm2, fr2, frr2, hrm2, ho2⟩ :=
    descS_exec hG hWn hw1 l35 l36 l37 (by rw [c1r _ (by omega) (by omega)]; exact h24)
      hd1c hd2c d1P d2P hcons (by omega) (by omega) (by omega) hAW
  obtain ⟨rfl, -⟩ := e2.det e2'
  have c2r : ∀ r, 160000 ≤ r → r < 160035 → c2.nreg r = c.nreg r := fun r a b => by
    rw [fr2 r (by unfold DescRG; omega) (by unfold Bk; simp; omega)]; exact c1r r a b
  have c2_37 : c2.nreg 160037 = A := by
    rw [fr2 _ (by unfold DescRG; omega) (by unfold Bk; simp)]; exact l37
  have c2_35 : c2.nreg 160035 = d1 := by
    rw [fr2 _ (by unfold DescRG; omega) (by unfold Bk; simp)]; exact l35
  have c2_36 : c2.nreg 160036 = d2 := by
    rw [fr2 _ (by unfold DescRG; omega) (by unfold Bk; simp)]; exact l36
  have c2_90 : c2.nreg 160090 = f1 := by
    rw [fr2 _ (by unfold DescRG; omega) (by unfold Bk; simp)]; exact l90
  have c2_91 : c2.nreg 160091 = f2 := by
    rw [fr2 _ (by unfold DescRG; omega) (by unfold Bk; simp)]; exact l91
  have c2A : c2.nreg ALLOC = A + 5 := by
    rw [fr2 _ (by rw [hAl]; unfold DescRG; omega) (by rw [hAl]; decide)]; exact lA
  have c2_84 : c2.nreg 160084 = 4 := by
    rw [fr2 _ (by unfold DescRG; omega) (by unfold Bk; simp)]
    rw [fr1 _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by rw [hAl]; omega)]; exact h84
  have mem2 : ∀ a, a < A → c2.nmem a = c.nmem a := fun a ha => by
    rw [hm2 a (Or.inl ha), hm1]
  have hTD : ChainDescAt c2.nmem A (Qof P) (Host.whole P.n) (jOf C1 C2 hlen).whole := by
    have g1 := chainDescAt_agree d1a d1A d1h hpA mem2
    have g2 := chainDescAt_agree d2a d2A d2h hpA mem2
    refine descWhole hlen (by rw [d2P, d1P]) hcons g1 g2 ?_ t1 t2 t3 ?_
    · rw [t0, hm1, mem2 _ (by omega)]
    · rw [t4, hm1, mem2 _ (by omega), mem2 _ (by omega)]
  have hTDm : c2.nmem A = hp := by rw [t0, hm1, d1h]
  -- 3. the merge registers
  obtain ⟨c3', k3', e3', hk3, hw3, r0, r1, r2, r3, r4, r5, r6, r7, r9, fr3, hm3, hrr3, hrm3,
    ho3⟩ := setupB_exec (P := P) hw2
  obtain ⟨rfl, -⟩ := e3.det e3'
  rw [c2_35] at r0; rw [c2_36] at r1; rw [c2_37] at r2; rw [c2_90] at r3; rw [c2_91] at r4
  rw [c2r _ (by omega) (by omega), h33] at r5; rw [c2r _ (by omega) (by omega), h34] at r6
  rw [c2_84] at r7; rw [c2r _ (by omega) (by omega), h00] at r9
  have c3A : c3.nreg ALLOC = A + 5 := by rw [fr3 _ (by rw [hAl]; omega)]; exact c2A
  have mem3 : ∀ a, a < A → c3.nmem a = c.nmem a := fun a ha => by rw [hm3]; exact mem2 a ha
  have mem3' : ∀ a, a < A → c.nmem a = c3.nmem a := fun a ha => (mem3 a ha).symm
  have hX3 : X.holds P c3.nmem (rd c3 bMerge 9) (c3.nreg ALLOC) := by
    rw [r9, c3A]; exact X.mono _ _ _ _ _ (by omega) (X.local_ _ _ _ _ _ mem3' hXh)
  have hcap3 : X.cap P c3.nmem hX = X.cap P c.nmem hX := hXc _ _ _ _ _ mem3 hXh
  have hn1' : NodeOK P c3.nmem (c3.nreg ALLOC) hp d1 f1 C1 γ1 := by
    rw [c3A]; exact (hn1c.agree mem3).mono (by omega)
  have hn2' : NodeOK P c3.nmem (c3.nreg ALLOC) hp d2 f2 C2 γ2 := by
    rw [c3A]; exact (hn2c.agree mem3).mono (by omega)
  have hTD3 : ChainDescAt c3.nmem A (Qof P) (Host.whole P.n) (jOf C1 C2 hlen).whole := by
    rw [hm3]; exact hTD
  have hpre : MergePre X Ok P W c3 :=
    mergePre_of hG hWh hX3 (by rw [r9, r5, hcap3]; exact hcap) r7 (by rw [r5, r6]; exact htg)
      hn1' hn2' (by rw [r5]; exact hγ1) (by rw [r5]; exact hγ2) hcons hlen r0 r1 r2 r3 r4 hTD3
      (by rw [hm3]; exact hTDm) (by rw [c3A])
      hOk
  have hf1 : c3.nmem f1 = c.nmem f1 := by
    rw [(hN1.transport mem3).holds.1, hN1.holds.1]
  have hf2 : c3.nmem f2 = c.nmem f2 := by
    rw [(hN2.transport mem3).holds.1, hN2.holds.1]
  have hcost : mergeCost κ F G H c3 =
      mergeCostV κ F G H (c.nmem f1) (c.nmem f2) γ₀ (C1.m + C2.m) := by
    unfold mergeCost mergeCostV
    rw [r7, r3, r4, r5, r2, hf1, hf2, hm3, t2]
  -- 4. the merge
  obtain ⟨c4', k4', e4', hk4, hpost, fr4⟩ := hMM P W c3 hw3 hpre
    (by show _ + mergeCost κ F G H c3 ≤ W; rw [c3A, hcost]; omega)
  replace hk4 : k4' ≤ mergeCost κ F G H c3 := hk4
  rw [hcost] at hk4
  obtain ⟨rfl, -⟩ := e4.det e4'
  obtain ⟨fr4r, -, fr4m, -, -, fr4a, fr4b⟩ := fr4
  have hJ : JunctionAt c3.nmem (rd c3 bMerge 0) (rd c3 bMerge 1) (rd c3 bMerge 2) (Qof P)
      (Host.whole P.n) (jOf C1 C2 hlen) := by
    rw [r0, r1, r2]
    refine ⟨?_, ?_, hTD3⟩
    · rw [jOf_left]; exact hn1'.1
    · rw [jOf_right hlen (by rw [d2P, d1P]) hcons]; exact hn2'.1
  have hN1c3 : NFAt c3.nmem f1 N1 := (hN1.transport mem3).holds
  have hN2c3 : NFAt c3.nmem f2 N2 := (hN2.transport mem3).holds
  obtain ⟨N, -, hNW, hNc⟩ := hpost _ _ N1 N2 hJ (by rw [r3]; exact hN1c3)
    (by rw [r4]; exact hN2c3)
  -- the decoded inputs
  have hS1 : N1.F (chainModel C1) (Qof P) = x.S := hd1.F_eq hN1.holds d1P
  have hS2 : N2.F (chainModel C2) (Qof P) = y.S := hd2.F_eq hN2.holds d2P
  set J := jOf C1 C2 hlen with hJdef
  have hJl : J.left = C1 := jOf_left C1 C2 hlen
  have hJr : J.right = C2 := jOf_right hlen (by rw [d2P, d1P]) hcons
  set ev : Alg.MergeEv := ⟨J, x.S, y.S, γ₀, tgt, 4, N.F (chainModel J.whole) (Qof P)⟩ with hev
  have hobs : ObsIO P (c3, c4) ev := by
    refine ⟨⟨_, hJ⟩, ⟨N1, by rw [r3]; exact hN1c3, by simp only [ev]; rw [hJl, hS1]⟩,
      ⟨N2, by rw [r4]; exact hN2c3, by simp only [ev]; rw [hJr, hS2]⟩, r5, r6, r7,
      ⟨N, hNW.holds, rfl⟩⟩
  -- 5. the cell
  set E := c4.nreg ALLOC with hE
  have hE5 : A + 5 ≤ E := by rw [hE, ← c3A]; exact fr4a
  have c43 : ∀ r, bandOf r ∉ mergeBands ∪ oracleBands → r ≠ ALLOC → c4.nreg r = c3.nreg r :=
    fun r h1 h2 => fr4r r h1 h2
  have c4c : ∀ r, 160000 ≤ r → r < 160035 → c4.nreg r = c.nreg r := fun r a b => by
    rw [c43 r (by rw [bandOf_l41 a (by omega)]; exact band_l41_notin) (by rw [hAl]; omega),
      fr3 r (by omega)]; exact c2r r a b
  have c4_37 : c4.nreg 160037 = A := by
    rw [c43 _ (by rw [bandOf_l41 (by omega) (by omega)]; exact band_l41_notin)
      (by rw [hAl]; omega), fr3 _ (by omega)]; exact c2_37
  have c4_84 : c4.nreg 160084 = 4 := by
    rw [c43 _ (by rw [bandOf_l41 (by omega) (by omega)]; exact band_l41_notin)
      (by rw [hAl]; omega), fr3 _ (by omega)]; exact c2_84
  have c4k : ∀ r, 160065 ≤ r → r < 160090 → c4.nreg r = c.nreg r := fun r a b => by
    rw [c43 r (by rw [bandOf_l41 (by omega) (by omega)]; exact band_l41_notin)
      (by rw [hAl]; omega), fr3 r (by omega),
      fr2 r (by unfold DescRG; omega) (by unfold Bk; simp; omega)]
    exact fr1 r (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by rw [hAl]; omega)
  have c4k' : ∀ r, 160057 ≤ r → r < 160065 → c4.nreg r = c.nreg r := fun r a b => by
    rw [c43 r (by rw [bandOf_l41 (by omega) (by omega)]; exact band_l41_notin)
      (by rw [hAl]; omega), fr3 r (by omega),
      fr2 r (by unfold DescRG; omega) (by unfold Bk; simp; omega)]
    exact fr1 r (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by rw [hAl]; omega)
  have hE3 : E + 3 ≤ W := by have := fr4b; rw [c3A] at this; omega
  obtain ⟨c5', k5', e5', -, -, -, w1, -, hm5, -, q63, -⟩ :=
    postB_exec (P := P) e4.wb_right hE.symm c4_37 rfl (by rw [c4k' _ (by omega) (by omega), h63])
      (by rw [c4k _ (by omega) (by omega), h65]) (by rw [c4k' _ (by omega) (by omega), h62])
      (by rw [c4k' _ (by omega) (by omega), h64]) (by rw [c4c _ (by omega) (by omega), h24])
      (by rw [c4k _ (by omega) (by omega), h80]) (by rw [c4k _ (by omega) (by omega), h83])
      c4_84 hE3 hptr hi hj
  obtain ⟨rfl, -⟩ := e5.det e5'
  refine ⟨ev, ?_, hStep c3 c4 _ ev hpre e4 hobs, ⟨d1P, hxs.symm, hxm.symm, hym.symm, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩
  · simp only [List.map_nil, List.nil_append, List.map_cons, List.map_map]
    exact List.Forall₂.cons hobs List.Forall₂.nil
  · rw [q63, w1]
    have hNc5 : NFAt c'.nmem (c4.nreg 100008) N :=
      hNW c'.nmem fun a ha => hm5 a (Or.inl ha)
    exact NodeD.of_nfAt (C := J.whole) hNc5 d1P

end proofs

end

end Chazelle.Refinement
