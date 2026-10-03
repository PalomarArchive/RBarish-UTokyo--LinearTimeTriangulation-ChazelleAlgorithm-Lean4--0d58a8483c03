module

public import Chazelle.Refinement.DownLevel
public import Chazelle.Core.DownPhaseDrvLSMain

/-!
# Refinement, down phase: the level as an explicit program

The existing contracts of the tail (`DrvR.LvTailSpec`) and of a level (`DrvR.LevelSpec`) are
existential in the program.  The down phase's log lemma needs them for the explicit programs of
the template (to keep the level loop's invariant `DrvR.LoopI` from one level to the next), so
they are restated here for explicit programs, with the proofs of `DrvLT.lvTailSpec` and
`DrvLS.levelSpec_of_loop`:

* `tail_meets`: the body of `LvTailSpec` for `tailS sB sRd` and the constant `tailK κB κc κRd`;
* `level_meets`: the body of `LevelSpec (gradeCtx O) lvCnt n₀` for
  `levelT sH sR sX sB sRd` and the constant `κLv κH κR κX κc (tailK κB κc κRd)`.
-/

namespace Chazelle.Refinement

open Machine Chazelle Chazelle.Core Machine.Stmt Programs SignK BuildRam DrvLT DrvR DrvLS
open SortL (seg)

@[expose] public section

set_option maxHeartbeats 64000000 in
/-- **The tail of a level** (the body of `LvTailSpec` for the explicit program `tailS sB sRd`;
the proof of `DrvLT.lvTailSpec`). -/
theorem tail_meets {O : OracleIface} {sB sRd : Stmt} {κB κo κc : ℕ} {κRd : ℕ → ℕ}
    (hB : DrvR.SortedMeets sB κB)
    (hRd : DrvR.RoundMeets (gradeCtx O) (DrvR.shCost κo) (DrvR.cuCost κo) cutGran sRd κRd)
    (hκc : ∀ μ, 15 ≤ μ →
      DrvR.lvNch μ ≤ κc * (lemma41Nat μ + 1) ∧
      (DrvR.lvNch μ + 1) * (Nat.clog 2 (4 * DrvR.lvNch μ + 4) + 1) ≤ κc * (lemma41Nat μ + 1) ∧
      (DrvR.lvNch μ + 1) * DrvR.shCost κo (DrvR.lvGr μ) * DrvR.cuCost κo (DrvR.lvGr μ) *
          (cutGran (DrvR.lvGr μ) + Nat.clog 2 (DrvR.lvGr μ) + 1) ≤ κc * (lemma41Nat μ + 1))
    (Kb : ℕ) (P : Polygon) (W : ℕ) (c₁ c : Config) (L : List (ℕ × ℕ × ℕ)) (E : List ℕ)
    (reg : ℕ → Set Point) (lam : ℕ) (X : DrvR.LvCtx O P W c₁ L E reg lam)
    (hI3 : L.length * 2 ^ Cost.ceilBeta lam ≤
      DrvR.lvCnt lam * (2 ^ topGrade P.n + 2 ^ Cost.ceilBeta lam))
    (hInv : DrvR.LvInv O P W c₁ L E reg Kb (L.length + 1) c)
    (hroom : c.nreg ALLOC + tailK κB κc κRd * (L.length + 1) *
      (lemma41Nat (DrvR.nextLvl lam) + 1) ≤ W) :
    ∃ c' k, Exec P W (tailS sB sRd) c c' k ∧
      k ≤ tailK κB κc κRd * (L.length + 1) * (lemma41Nat (DrvR.nextLvl lam) + 1) ∧
      Frame DrvR.drvBands c c' k ∧ c'.nreg 210000 = lam ∧
      DrvR.InvAt DrvR.lvCnt P c' (DrvR.nextLvl lam) := by
  classical
  unfold tailK at hroom ⊢
  obtain ⟨hw, -, h11, hfix, hlow, -, hnreg, -, -, hA1, -, C, NR, γR, Lx, h12, hMx, hMor, hreg⟩ :=
    hInv
  -- the registers of the context
  have hfx : ∀ q, DrvR.LvFixed q → c.nreg q = c₁.nreg q := hfix
  have c00 : c.nreg 210000 = lam := by rw [hfx _ (by unfold DrvR.LvFixed; omega), X.r00]
  have c01 : c.nreg 210001 = c₁.nreg 210001 := hfx _ (by unfold DrvR.LvFixed; omega)
  have c02 : c.nreg 210002 = c₁.nreg 210002 := hfx _ (by unfold DrvR.LvFixed; omega)
  have c03 : c.nreg 210003 = L.length := by rw [hfx _ (by unfold DrvR.LvFixed; omega), X.r03]
  have c04 : c.nreg 210004 = c₁.nreg 210004 := hfx _ (by unfold DrvR.LvFixed; omega)
  have c07 : c.nreg 211007 = 2 ^ (Cost.ceilBeta (DrvR.nextLvl lam) + 12) := by
    rw [hfx _ (by unfold DrvR.LvFixed; omega), X.r07]
  have c09 : c.nreg 211009 = c₁.nreg 211009 := hfx _ (by unfold DrvR.LvFixed; omega)
  have hT : c₁.nreg 211009 + 3 * (L.length + 1) = c₁.nreg ALLOC := X.r09
  have hK : 0 < L.length := List.length_pos_iff_exists_mem.2 (List.exists_mem_of_ne_nil _ X.hL)
  have hnR : (BuildNF.buildNF (interiorModel (Qof P)) (Qof P) L E).nRegions = L.length + 1 :=
    nRegions_build _ _ _ _
  have hμ15 : 15 ≤ DrvR.nextLvl lam := by
    unfold DrvR.nextLvl; rw [Setup.ceilBeta_eq]; have := X.h16; omega
  have hp10 : 128 ≤ 2 ^ (Cost.ceilBeta (DrvR.nextLvl lam) + 10) :=
    le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) (show 7 ≤ _ by omega))
  have hγ₀ : c₁.nreg 211006 + 128 ≤ 2 ^ (Cost.ceilBeta (DrvR.nextLvl lam) + 12) := by
    rw [X.r06, pow12]; omega
  -- the math of the level
  obtain ⟨-, hlm⟩ := DrvLM.levelMathSpec P L E reg lam X.good X.hL X.ok X.perm X.sort X.deg X.wt
    X.regs
  obtain ⟨hsize, hok', hbk, hcode, hbcnt, hfam⟩ := hlm (c₁.nreg 211006) (c.nreg 211013) C NR γR
    Lx hγ₀ (fun r hr => by
      rw [hnR] at hr
      obtain ⟨⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩, -⟩ := hreg r hr
      exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, hMx r hr⟩)
  rw [hnR] at hsize hok' hbk hcode hbcnt hfam
  -- the sizes
  have hlen : ∀ r, r < L.length + 1 → (Lx r).length ≤ DrvR.lvNch (DrvR.nextLvl lam) :=
    fun r hr => by
      have := hsize r hr
      rw [X.r06] at this
      exact le_lvNch this
  have hMν : c.nreg 211013 ≤ DrvR.lvNch (DrvR.nextLvl lam) := by
    rcases hMor with h | ⟨r, hr, h⟩
    · rw [h]; exact Nat.zero_le _
    · rw [h]; exact hlen r hr
  have hK₂ : ((List.range (L.length + 1)).flatMap Lx).length ≤ (L.length + 1) * c.nreg 211013 :=
    flat_length_le Lx _ _ hMx
  obtain ⟨hc1, hc2, hc3⟩ := hκc (DrvR.nextLvl lam) hμ15
  have hc3' : (DrvR.lvNch (DrvR.nextLvl lam) + 1) *
      (DrvR.shCost κo (DrvR.lvGr (DrvR.nextLvl lam)) * DrvR.cuCost κo (DrvR.lvGr (DrvR.nextLvl lam)) *
        (cutGran (DrvR.lvGr (DrvR.nextLvl lam)) + Nat.clog 2 (DrvR.lvGr (DrvR.nextLvl lam)) + 1)) ≤
      κc * (lemma41Nat (DrvR.nextLvl lam) + 1) := by
    refine le_trans (le_of_eq ?_) hc3; ring
  have hcost := cost_le (R := L.length + 1) (K := L.length)
    (K₂ := ((List.range (L.length + 1)).flatMap Lx).length) (M := c.nreg 211013)
    (ν := DrvR.lvNch (DrvR.nextLvl lam)) (Λ := lemma41Nat (DrvR.nextLvl lam) + 1) (κc := κc)
    (κS := DrvR.κSpl κB) (κr := κRd 134) rfl hK₂ hMν (by omega) hc1 hc2 hc3'
  obtain ⟨hW134, hWK, hWM⟩ := room_small (R := L.length + 1) (K := L.length)
    (M := c.nreg 211013) (κc := κc) (κS := DrvR.κSpl κB) (κr := κRd 134) rfl hMν (by omega) hc1
  set κ := 300 + 48 * κc + 5 * DrvR.κSpl κB * κc + κRd 134 * κc with hκ
  set B := κ * (L.length + 1) * (lemma41Nat (DrvR.nextLvl lam) + 1) with hBd
  set K₂ := ((List.range (L.length + 1)).flatMap Lx).length with hK₂d
  set L₂ := (List.range (L.length + 1)).flatMap Lx with hL₂d
  -- 1. the gather
  let G : GEnv := ⟨P, W, c.nreg ALLOC, c.nmem, c.nreg, c₁.nreg 211009, c₁.nreg ALLOC,
    L.length + 1, c.nreg 211013, Qof P, BuildNF.buildNF (interiorModel (Qof P)) (Qof P) L E, Lx⟩
  have hGK : G.K₂ = K₂ := rfl
  have hGG : GGood G := ⟨by show c₁.nreg 211009 + 3 * (L.length + 1) ≤ c₁.nreg ALLOC; omega,
    hA1, fun r hr => (hreg r hr).2, hMx, by show c.nreg ALLOC + 5 * G.K₂ + 1 ≤ W; omega⟩
  obtain ⟨cg, kg, xg, hkg0, wg, v20₀, v21₀, v22₀, v23, v24₀, Ag₀, keepg, lowg₀, CLg₀, bkg₀, RFg₀⟩ :=
    gather_exec (G := G) hGG hw rfl rfl rfl h12 h11 (by rw [c09]) rfl c03
      (by show 4 * L.length + 3 ≤ W; omega) (by show 4 * c.nreg 211013 ≤ W; omega)
  have hkg : kg ≤ 8 * K₂ + (35 * c.nreg 211013 + 32) * (L.length + 1) + 26 := hkg0
  have v20 : cg.nreg 210020 = c.nreg ALLOC := v20₀
  have v21 : cg.nreg 210021 = K₂ := v21₀
  have v22 : cg.nreg 210022 = c.nreg ALLOC + 3 * K₂ := v22₀
  have v24 : cg.nreg 210024 = 4 * c.nreg 211013 := v24₀
  have Ag : cg.nreg ALLOC = c.nreg ALLOC + 5 * K₂ := Ag₀
  have lowg : ∀ a, a < c.nreg ALLOC → cg.nmem a = c.nmem a := lowg₀
  have CLg : ChordListAt cg.nmem (c.nreg ALLOC) L₂ := CLg₀
  have bkg : ∀ q, q < 2 * K₂ → cg.nmem (c.nreg ALLOC + 3 * K₂ + q) =
      DrvR.keyBkt (Qof P) (BuildNF.buildNF (interiorModel (Qof P)) (Qof P) L E)
        (DrvR.endPos L₂ q) := bkg₀
  have RFg : Restore.RF DrvR.drvBands (c.nreg ALLOC) c cg kg := RFg₀
  have gk : ∀ r, BL r = false → r ≠ ALLOC → cg.nreg r = c.nreg r := keepg
  have g01 : cg.nreg 210001 = c₁.nreg 210001 := by rw [gk _ (by decide) (by decide), c01]
  have g02 : cg.nreg 210002 = c₁.nreg 210002 := by rw [gk _ (by decide) (by decide), c02]
  have g03 : cg.nreg 210003 = L.length := by rw [gk _ (by decide) (by decide), c03]
  have g04 : cg.nreg 210004 = c₁.nreg 210004 := by rw [gk _ (by decide) (by decide), c04]
  have g00 : cg.nreg 210000 = lam := by rw [gk _ (by decide) (by decide), c00]
  have g07 : cg.nreg 211007 = 2 ^ (Cost.ceilBeta (DrvR.nextLvl lam) + 12) := by
    rw [gk _ (by decide) (by decide), c07]
  -- the memory below the table
  have hTA : c₁.nreg 211009 ≤ c.nreg ALLOC := by omega
  have memg : ∀ a, a < c₁.nreg 211009 → cg.nmem a = c₁.nmem a := fun a ha => by
    rw [lowg a (by omega)]; exact hlow a ha
  have hMD : ModelDescAt cg.nmem (c₁.nreg 210001) (Qof P) (interiorModel (Qof P)) :=
    X.md cg.nmem memg
  have hone : cg.nmem (c₁.nreg 210001) = 1 := DrvD.desc_one hMD
  have hmdA := X.mdA
  have hlA := X.lA
  have heA := X.eA
  have hGM : GoodModel (interiorModel (Qof P)) :=
    Or.inr ⟨Qof P, (shearInvariance (epsOf P) P).1 X.good.1, rfl⟩
  -- the buckets
  have hbkOf : ∀ q, q < 2 * K₂ → DrvR.bkOf cg q =
      DrvR.keyBkt (Qof P) (BuildNF.buildNF (interiorModel (Qof P)) (Qof P) L E)
        (DrvR.endPos L₂ q) := fun q hq => by
    show cg.nmem (cg.nreg 210022 + q) = _
    rw [v22]; exact bkg q hq
  have harcs : (BuildNF.buildNF (interiorModel (Qof P)) (Qof P) L E).arcs.length ≤
      2 * L.length + 1 := DrvD.arcs_length_le (by rw [X.perm.length_eq, List.length_range])
  -- 2. the splice
  have hsplCost : DrvR.splCost κB cg = DrvR.κSpl κB * (L.length + K₂ + (4 * L.length + 3) + 1) *
      (Nat.clog 2 (4 * c.nreg 211013) + 1) := by
    unfold DrvR.splCost
    simp only [rd, bandReg, bDownDrv, Nat.reduceMul, Nat.reduceAdd]
    rw [g03, v21, v23, v24]
  obtain ⟨cs, ks, xs, hks, ⟨keepS, postS⟩, Fs⟩ := DrvR.splice_meets hB P W cg wg
    ⟨X.good, X.wh, by
      show ModelDescWF P (cg.nreg ALLOC) cg.nmem (cg.nreg 210001)
      rw [g01]
      exact ⟨by rw [Ag]; omega, fun h0 => absurd (hone.symm.trans h0) (by norm_num)⟩,
      interiorModel (Qof P), L, L₂, E, by
      show ModelDescAt cg.nmem (cg.nreg 210001) (Qof P) (interiorModel (Qof P))
      rw [g01]; exact hMD, hGM, by show cg.nreg 210003 = _; exact g03, by
      show cg.nreg 210002 + 3 * L.length ≤ cg.nreg ALLOC
      rw [g02, Ag]; omega, by
      show ChordListAt cg.nmem (cg.nreg 210002) L
      rw [g02]; exact X.lmem cg.nmem memg, by
      show cg.nreg 210021 = _; rw [v21], by
      show cg.nreg 210020 + 3 * L₂.length ≤ cg.nreg ALLOC
      rw [v20, Ag]; omega, by
      show ChordListAt cg.nmem (cg.nreg 210020) L₂
      rw [v20]; exact CLg, hok', by
      show cg.nreg 210004 + 2 * L.length ≤ cg.nreg ALLOC
      rw [g04, Ag]; omega, by
      show seg cg.nmem (cg.nreg 210004) (2 * L.length) = E
      rw [g04]; exact X.emem cg.nmem memg, X.perm, X.sort, by
      show cg.nreg 210022 + 2 * L₂.length ≤ cg.nreg ALLOC
      rw [v22, Ag]; omega,
      fun q hq => by
        show DrvR.bkOf cg q ≤ cg.nreg 210023
        rw [hbkOf q hq, v23]
        have := hbk q hq
        omega,
      fun q q' hq hq' hb => by
        rw [hbkOf q hq, hbkOf q' hq'] at hb
        exact hcode q q' hq hq' hb,
      fun b => by
        show DrvR.bcnt (DrvR.bkOf cg) (2 * L₂.length) b ≤ cg.nreg 210024
        rw [v24, DrvLM.bcnt_congr (bk' := fun q => DrvR.keyBkt (Qof P)
          (BuildNF.buildNF (interiorModel (Qof P)) (Qof P) L E) (DrvR.endPos L₂ q))
          (fun q hq => hbkOf q hq)]
        exact hbcnt b⟩
    (by show cg.nreg ALLOC + DrvR.splCost κB cg ≤ W; rw [hsplCost, Ag]; omega)
  have ws := xs.wb_right
  have hks' : ks ≤ DrvR.κSpl κB * (L.length + K₂ + (4 * L.length + 3) + 1) *
      (Nat.clog 2 (4 * c.nreg 211013) + 1) := by
    have h : ks ≤ DrvR.splCost κB cg := hks
    rw [hsplCost] at h; exact h
  obtain ⟨p3, p2l, p2b, p2, p4l, p4b, pperm, psort, p5l, pNW⟩ := postS (interiorModel (Qof P)) L L₂
    (by show ModelDescAt cg.nmem (cg.nreg 210001) (Qof P) (interiorModel (Qof P)); rw [g01]; exact hMD)
    (by show cg.nreg 210003 = _; exact g03)
    (by show ChordListAt cg.nmem (cg.nreg 210002) L; rw [g02]; exact X.lmem cg.nmem memg)
    (by show cg.nreg 210021 = _; rw [v21])
    (by show ChordListAt cg.nmem (cg.nreg 210020) L₂; rw [v20]; exact CLg)
  simp only [rd, bandReg, bDownDrv, Nat.reduceMul, Nat.reduceAdd] at p3 p2l p2b p2 p4l p4b
  simp only [rd, bandReg, bDownDrv, Nat.reduceMul, Nat.reduceAdd] at pperm psort p5l pNW
  have hLL : (L ++ L₂).length = L.length + L₂.length := List.length_append
  have As : cg.nreg ALLOC ≤ cs.nreg ALLOC := Fs.2.2.2.2.2.1
  have As' : cs.nreg ALLOC ≤ cg.nreg ALLOC + ks := Fs.2.2.2.2.2.2
  set E' := seg cs.nmem (cs.nreg 210004) (2 * (L.length + L₂.length)) with hE'
  have hperm' : E'.Perm (List.range (2 * (L ++ L₂).length)) := by rw [hLL]; exact pperm
  have hsort' : E'.Pairwise (BuildNF.codeLe (interiorModel (Qof P)) (Qof P) (L ++ L₂)) := psort
  obtain ⟨fsub, fdeg, fsg, fcnt⟩ := hfam E' hperm' hsort'
  -- 3. the arguments of the rounds
  obtain ⟨cr, kr0, xr0, hkr0, u00, u01, mr, fr⟩ := ltRd_exec (P := P) cs ws (by omega)
  have gr : ∀ q, q ≠ 216000 → q ≠ 216001 → cr.nreg q = cs.nreg q := fun q h1 h2 =>
    fr.1 q (by simp [h1, h2])
  have wr := xr0.wb_right
  have Ar : cr.nreg ALLOC = cs.nreg ALLOC := gr _ (by unfold ALLOC; omega) (by unfold ALLOC; omega)
  have r1 : cr.nreg 210001 = c₁.nreg 210001 := by
    rw [gr _ (by norm_num) (by norm_num), keepS _ (Or.inl ⟨by norm_num, by norm_num⟩), g01]
  have rγ : cr.nreg 216001 = 2 ^ (Cost.ceilBeta (DrvR.nextLvl lam) + 12) := by
    rw [u01, keepS _ (Or.inr (Or.inr ⟨by norm_num, by norm_num⟩)), g07]
  -- the frames so far
  have RFs : Restore.RF DrvR.drvBands (c.nreg ALLOC) cg cs ks :=
    (Restore.RF.of_frame Fs (by rw [Ag]; omega)).mono DrvD.splBands_sub le_rfl
  have RFr : Restore.RF DrvR.drvBands (c.nreg ALLOC) cs cr kr0 :=
    DrvD.rf_of_frameB (fun r hr => by
      simp only [decide_eq_true_eq] at hr
      exact ⟨DrvD.mem_drvBands (by omega) (by omega), by unfold ALLOC; omega⟩) fr
  have RF3 := RFg.trans (RFs.trans RFr)
  have memr : ∀ a, a < c₁.nreg 211009 → cr.nmem a = c₁.nmem a := fun a ha => by
    rw [RF3.2.2.1 a (by omega)]; exact hlow a ha
  have hcore : ∀ i, i < 10000 → cr.nreg (coreReg i) = c₁.nreg (coreReg i) := fun i hi => by
    have hb : bandOf (coreReg i) ∉ DrvR.drvBands := by
      rw [DrvR.coreReg_band i hi]; exact DrvR.bCore_notin_drvBands
    rw [RF3.1 _ hb (DrvR.coreReg_ne_alloc i hi), hnreg _ hb (DrvR.coreReg_ne_alloc i hi)]
  have Acr : c.nreg ALLOC ≤ cr.nreg ALLOC := RF3.2.2.2.2.2.1
  -- the state after the splice
  have hst : DrvR.StateAt P cr (L ++ L₂) E' := by
    have r2 : cr.nreg 210002 = cs.nreg 210002 := gr _ (by norm_num) (by norm_num)
    have r3 : cr.nreg 210003 = cs.nreg 210003 := gr _ (by norm_num) (by norm_num)
    have r4 : cr.nreg 210004 = cs.nreg 210004 := gr _ (by norm_num) (by norm_num)
    have r5 : cr.nreg 210005 = cs.nreg 210005 := gr _ (by norm_num) (by norm_num)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, hok', hperm', hsort', ?_⟩ <;>
      simp only [rd, bandReg, bDownDrv, Nat.reduceMul, Nat.reduceAdd]
    · rw [r1]; omega
    · rw [r1]; exact (X.md.transport memr).mono (by omega)
    · rw [r3, p3, hLL]
    · rw [r2, Ar, hLL]; exact p2b
    · rw [r2, Ar, mr]; exact DrvD.chordListAt_robust p2 (by rw [hLL]; exact p2b)
    · rw [r4, Ar, hLL]; exact p4b
    · rw [r4, Ar, mr, hLL]; exact DrvD.seg_robust (by omega)
    · rw [r5, Ar, mr]; exact pNW
  -- 4. the rounds
  have hcostR : κRd (cr.nreg 216000) * (rd cr bDownDrv 3 + 1) *
      DrvR.shCost κo (cr.nreg 216001) * DrvR.cuCost κo (cr.nreg 216001) *
      (cutGran (cr.nreg 216001) + Nat.clog 2 (cr.nreg 216001) + 1) =
      κRd 134 * (L.length + K₂ + 1) *
        (DrvR.shCost κo (DrvR.lvGr (DrvR.nextLvl lam)) *
          DrvR.cuCost κo (DrvR.lvGr (DrvR.nextLvl lam)) *
          (cutGran (DrvR.lvGr (DrvR.nextLvl lam)) +
            Nat.clog 2 (DrvR.lvGr (DrvR.nextLvl lam)) + 1)) := by
    have e3 : rd cr bDownDrv 3 = L.length + K₂ := by
      show cr.nreg 210003 = _
      rw [gr _ (by norm_num) (by norm_num), p3]
    rw [e3, u00, rγ]
    unfold DrvR.lvGr
    ring
  obtain ⟨c', k₄, x₄, hk₄, ⟨keepR, postR⟩, F₄⟩ := hRd P W cr wr
    ⟨X.envD (hcore 0 (by norm_num)) (hcore 1 (by norm_num)) memr (by omega), by rw [u00]; norm_num,
      by rw [rγ]; exact Nat.one_le_two_pow, by rw [rγ]; exact X.big2, L ++ L₂, E', hst,
      by rw [u00]; exact fdeg, by rw [rγ]; exact fsg⟩
    (by
      show cr.nreg ALLOC + κRd (cr.nreg 216000) * (rd cr bDownDrv 3 + 1) *
        DrvR.shCost κo (cr.nreg 216001) * DrvR.cuCost κo (cr.nreg 216001) *
        (cutGran (cr.nreg 216001) + Nat.clog 2 (cr.nreg 216001) + 1) ≤ W
      rw [hcostR, Ar]; omega)
  obtain ⟨L', E'', st', sub', deg', sg', cnt'⟩ := postR (L ++ L₂) E' hst
  have hk₄' : k₄ ≤ κRd (cr.nreg 216000) * (rd cr bDownDrv 3 + 1) *
      DrvR.shCost κo (cr.nreg 216001) * DrvR.cuCost κo (cr.nreg 216001) *
      (cutGran (cr.nreg 216001) + Nat.clog 2 (cr.nreg 216001) + 1) := hk₄
  rw [hcostR] at hk₄'
  have RF4 : Restore.RF DrvR.drvBands (c.nreg ALLOC) cr c' k₄ :=
    Restore.RF.of_frame F₄ Acr
  have RFall := RF3.trans RF4
  refine ⟨c', kg + (ks + (kr0 + k₄)), Exec.seq xg (Exec.seq xs (Exec.seq xr0 x₄)), ?_,
    (RFall.mono subset_rfl (by omega)).to_frame, ?_, ?_⟩
  · -- the cost
    omega
  · -- the level register
    rw [keepR _ (Or.inl rfl), gr _ (by norm_num) (by norm_num),
      keepS _ (Or.inl ⟨by norm_num, by norm_num⟩), g00]
  · -- `Inv(μ)`
    obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11⟩ := st'
    refine ⟨s1, s2, L', E'', s3, s4, s5, s6, s7, s8, s9, s10, s11, deg', by rw [← rγ]; exact sg',
      ?_⟩
    have h2 : L'.length + 1 ≤ 2 ^ (DrvR.regCap + 4) * ((L ++ L₂).length + 1) := by
      rw [u00] at cnt'; exact cnt'
    exact i3_step X.h16 X.hlp hI3 (n_le_top P) X.r06 fcnt h2

set_option maxHeartbeats 8000000 in
/-- **One level** (the body of `LevelSpec (gradeCtx O) lvCnt n₀` for the explicit program
`levelT sH sR sX sB sRd`; the proof of `DrvLS.levelSpec_of_loop`). -/
theorem level_meets {O : OracleIface} {sH sR sX sB sRd : Stmt} {κH κR κX κB κo κc n₀ : ℕ}
    {κRd : ℕ → ℕ}
    (hH : HostMeets sH κH) (hR : RegMeets O sR κR) (hXm : ExtMeets sX κX)
    (hR1 : HostR1Spec) (hLM : LevelMathSpec)
    (hB : SortedMeets sB κB) (hRd : RoundMeets (gradeCtx O) (shCost κo) (cuCost κo) cutGran sRd κRd)
    (hκc : TailCost κo κc)
    (hn₀ : ∀ n, n₀ ≤ n → 2 ^ (Cost.ceilBeta (topGrade n) + 13) + 200 ≤ n) :
    Meets (levelT sH sR sX sB sRd) drvBands
      (fun P W c => EnvD (gradeCtx O) P W c ∧ n₀ ≤ P.n ∧ 16 ≤ rd c bDownDrv 0 ∧
        rd c bDownDrv 0 ≤ topGrade P.n ∧ InvAt lvCnt P c (rd c bDownDrv 0))
      (fun P c c' => rd c' bDownDrv 0 = rd c bDownDrv 0 ∧
        InvAt lvCnt P c' (nextLvl (rd c bDownDrv 0)))
      (fun _ c => κLv κH κR κX κc (tailK κB κc κRd) *
        ((rd c bDownDrv 3 + 1) * (lemma41Nat (nextLvl (rd c bDownDrv 0)) + 1))) := by
  intro P W c hw hpre hroom
  set κT := tailK κB κc κRd with hκT
  obtain ⟨hE, hn, h16, hlp, hInv⟩ := hpre
  beta_reduce at hroom ⊢
  obtain ⟨hG, hW3, hWh, hS, hXh, hcap⟩ := hE
  obtain ⟨lam, hlam⟩ : ∃ lam, c.nreg 210000 = lam := ⟨_, rfl⟩
  simp only [rd21, Nat.reduceAdd] at h16 hlp hInv hroom
  rw [hlam] at h16 hlp hInv hroom
  obtain ⟨hD, hDa, L, E, hK, hLb, hLa, hEb, hEa, hok, hperm, hsort, hN, hdeg, hwt, hcnt⟩ := hInv
  have hQ : (Qof P).Simple := (shearInvariance (epsOf P) P).1 hG.1
  obtain ⟨-, -, -, reg, g1, g2, g3, g4, -⟩ := DownMath.isNF_build hQ hok hperm hsort
  set X := lemma41Nat (nextLvl lam) + 1 with hX
  set K := L.length with hKdef
  have hX1 : 1 ≤ X := by omega
  have hμ15 := nextLvl_ge h16
  have hNc : lvNch (nextLvl lam) ≤ κc * X := (hκc _ hμ15).1
  set Kb := lvKb κH κR κX lam with hKb
  have hcost := lv_cost K X κH κR κX κc κT (lvNch (nextLvl lam)) Kb hX1 hNc rfl
  have hκ : κLv κH κR κX κc κT = 89 + κH + κR + κX + κX * κc + κc + κT := rfl
  rw [← hκ] at hcost
  have hK' : c.nreg 210003 = K := hK
  replace hroom : c.nreg ALLOC + κLv κH κR κX κc κT * ((K + 1) * X) ≤ W := by
    rw [hK'] at hroom; exact hroom
  have hW11 : 11 ≤ W := by unfold hostWords at hWh; omega
  -- 1. the parameters
  obtain ⟨c₁, k₁, e₁, hk₁, a00, a01, a02, a03, a04, a06, a07, b08, b08', a14, a15, a16, a17, d09,
    d11, d99, d10, d12, d13, w₁, hreg, hmm, F₁⟩ := lvPar_exec (P := P) c hw (S := c.nreg 230000)
      (n := P.n) rfl hlam (MD := c.nreg 210001) rfl (K := K) hK' hS.holds h16 hlp hD
      (by generalize κLv κH κR κX κc κT * ((K + 1) * X) = u at hcost hroom
          generalize (Kb + 2) * (K + 1) = v at hcost
          generalize κT * (K + 1) * X = w at hcost
          omega) hW11
  have keep : ∀ q, 210000 ≤ q → q ≤ 210005 → c₁.nreg q = c.nreg q := fun q h1 h2 =>
    hreg q (by omega) (by omega) (by omega) (by unfold ALLOC; omega)
  have k230 : ∀ q, 230000 ≤ q → q ≤ 230001 → c₁.nreg q = c.nreg q := fun q h1 h2 =>
    hreg q (by omega) (by omega) (by omega) (by unfold ALLOC; omega)
  have hc0 : c₁.nreg (coreReg 0) = c.nreg (coreReg 0) := k230 230000 le_rfl (by norm_num)
  have hc1 : c₁.nreg (coreReg 1) = c.nreg (coreReg 1) := k230 230001 (by norm_num) le_rfl
  -- 2. the context
  have ctx : LvCtx O P W c₁ L E reg lam := by
    refine ⟨hG, hW3, hWh, ?_, ?_, ?_, h16, hlp, ne_nil_of_big hG hperm hwt hlp (hn₀ _ hn), hok,
      hperm, hsort, hdeg, hwt, ⟨g1, g2, g3, g4⟩, ?_, by rw [keep _ le_rfl (by norm_num), hlam],
      a02, a04, a06, a07, b08, ?_, ?_, a14, (big_of h16 hlp (hn₀ _ hn)).1,
      (big_of h16 hlp (hn₀ _ hn)).2, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [d09, hmm, hc0]; exact hS
    · rw [d09, hmm, hc1]; exact hXh
    · rw [hmm, hc1]; exact hcap
    · rw [d09, hmm, keep _ (by norm_num) le_rfl]; exact hN
    · rw [b08']; exact li_of_desc hDa.holds
    · rw [d09, d99]
    · rw [d09, hmm, keep _ (by norm_num) (by norm_num)]; exact hDa
    · rw [d09, keep _ (by norm_num) (by norm_num)]; exact hD
    · rw [keep _ (by norm_num) (by norm_num)]; exact hK
    · rw [d09, keep _ (by norm_num) (by norm_num)]; exact hLb
    · rw [d09, hmm, keep _ (by norm_num) (by norm_num)]; exact hLa
    · rw [d09, keep _ (by norm_num) (by norm_num)]; exact hEb
    · rw [d09, hmm, keep _ (by norm_num) (by norm_num)]; exact hEa
  -- 3. the loop invariant at the start
  have hn3 : 3 ≤ (Qof P).n := hQ.1
  have inv0 : LvInv O P W c₁ L E reg Kb 0 c₁ := by
    refine ⟨w₁, d10, by rw [d11], fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
      fun _ _ _ => rfl, fun _ _ => rfl, rfl, le_rfl, by simp,
      fun _ => ⟨Qof P, 0, 1, le_rfl, by omega⟩,
      fun _ => BuildNF.buildNF (interiorModel (Qof P)) (Qof P) L E, fun _ => 0, fun _ => [],
      by rw [d12]; simp, fun r hr => absurd hr (Nat.not_lt_zero r), Or.inl d13,
      fun r hr => absurd hr (Nat.not_lt_zero r)⟩
  -- 4. the loop
  have hA₁ : c₁.nreg ALLOC = c.nreg ALLOC + 3 * (K + 1) := d99
  obtain ⟨c₂, k₂, e₂, I₂, hk₂, hA₂⟩ := lvLoop_exec hH hR hXm hR1 hLM ctx (Kb := Kb) le_rfl
    (by rw [hA₁]
        have hkb : (K + 1) * Kb ≤ (Kb + 2) * (K + 1) := by
          rw [Nat.mul_comm]; exact Nat.mul_le_mul_right _ (by omega)
        generalize κLv κH κR κX κc κT * ((K + 1) * X) = u at hcost hroom
        generalize (Kb + 2) * (K + 1) = v at hcost hkb
        generalize κT * (K + 1) * X = w at hcost
        generalize (K + 1) * Kb = z at hkb ⊢
        omega) inv0
  -- 5. the tail
  obtain ⟨c₃, k₃, e₃, hk₃, F₃, h00, hInv₃⟩ := tail_meets hB hRd hκc Kb P W c₁ c₂ L E reg lam ctx
    hcnt I₂
    (by generalize κLv κH κR κX κc κT * ((K + 1) * X) = u at hcost hroom
        generalize (Kb + 2) * (K + 1) = v at hcost hk₂
        generalize κT * (K + 1) * X = w at hcost ⊢
        omega)
  obtain ⟨-, -, -, -, m₂, rm₂, r₂, rr₂, o₂, a₂, -, -⟩ := I₂
  have ex : Exec P W (levelT sH sR sX sB sRd) c c₃ (k₁ + (k₂ + k₃)) :=
    .seq e₁ (.seq e₂ e₃)
  have b21 : bDownDrv ∈ drvBands := bDownDrv_mem_drvBands
  refine ⟨c₃, _, ex, ?_, ⟨?_, ?_⟩, ?_⟩
  · -- the cost
    simp only [rd21, Nat.reduceAdd]
    rw [hlam, hK']
    generalize κLv κH κR κX κc κT * ((K + 1) * X) = u at hcost hroom ⊢
    generalize (Kb + 2) * (K + 1) = v at hcost hk₂
    generalize κT * (K + 1) * X = w at hcost hk₃
    omega
  · simp only [rd21, Nat.reduceAdd]; rw [h00, hlam]
  · simp only [rd21, Nat.reduceAdd]; rw [hlam]; exact hInv₃
  · -- the frame
    have hA9 : c₁.nreg 211009 = c.nreg ALLOC := d09
    refine ⟨fun r hr hrA => ?_, fun r hr => ?_, fun a ha => ?_, fun a ha => ?_, ?_, ?_, ?_⟩
    · rw [F₃.1 r hr hrA, r₂ r hr hrA, F₁.1 r (fun h => hr (by
        simp only [Finset.mem_singleton] at h; rw [h]; exact b21)) hrA]
    · rw [F₃.2.1 r hr, rr₂ r hr, F₁.2.1 r (fun h => hr (by
        simp only [Finset.mem_singleton] at h; rw [h]; exact b21))]
    · rw [F₃.2.2.1 a (by omega), m₂ a (by omega), hmm]
    · rw [F₃.2.2.2.1 a (by omega), rm₂ a (by omega), F₁.2.2.2.1 a ha]
    · rw [F₃.2.2.2.2.1, o₂, F₁.2.2.2.2.1]
    · have := F₃.2.2.2.2.2.1; omega
    · have := F₃.2.2.2.2.2.2; have := F₁.2.2.2.2.2.2; omega

end

end Chazelle.Refinement
