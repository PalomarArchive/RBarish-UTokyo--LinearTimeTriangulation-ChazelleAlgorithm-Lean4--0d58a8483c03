module

public import Chazelle.Core.DownPhaseDrvLTMain
public import Chazelle.Refinement.DownTrans
public import Chazelle.Core.DownPhaseDrvRLvC
public import Chazelle.Refinement.DownRounds

/-!
# Refinement, down phase: the tail of a level (closed part)

The tail of a level (`DrvLT.tailS sB sRd`: gather the kept lists of the region table, splice them
into the chord list of the current submap, sorted rebuild, restoration rounds) makes no merge
call (`NoHook`, empty log).  The refinement needs its effect on the submap (paper §4.2, the end
of a level: the chords kept by the regions are added to the submap, then conformality is
restored by adding chords):

**`tail_det`**: from the hypotheses of `LvTailSpec` (the region loop's invariant after all
`K + 1` regions, the budget of `DrvLT.lvTailSpec`), every run of `tailS sB sRd` ends with the
level invariant `Inv(μ)` and a state `(L', E')` whose family contains the old submap
`famOf L` and every kept list of the region table (`RegMem`), i.e. `S ∪ ⋃_R kept R S_R ⊆ S'`.

The proof follows the steps of `DrvLT.lvTailSpec` (gather, splice, round arguments, rounds),
identifying each intermediate configuration by determinism (`Exec.det`); the containments are
`sub'` of the rounds (`RoundMeets`) and `famOf (L ++ L₂) ⊇ famOf L ∪ famOf L₂`.
-/

namespace Chazelle.Refinement

open Machine Chazelle Chazelle.Core Machine.Stmt Programs SignK BuildRam DrvLT
open SortL (seg)
open BuildRegions (famOf)

@[expose] public section

/-- The constant of the tail (`DrvLT.lvTailSpec`). -/
def tailK (κB κc : ℕ) (κRd : ℕ → ℕ) : ℕ := 300 + 48 * κc + 5 * DrvR.κSpl κB * κc + κRd 134 * κc

set_option maxHeartbeats 64000000 in
/-- **The tail of a level, by determinism.**  Every run of `tailS sB sRd` from the region loop's
invariant after all regions (within the budget of `DrvLT.lvTailSpec`) keeps `λ`, establishes
`Inv(μ)`, and ends with a state `(L', E')` whose family (of degree `≤ 4`,
`2^(⌈βμ⌉+12)`-semigranular) contains the submap `famOf L` of the level and the chords of every
kept list of the region table. -/
theorem tail_det {O : OracleIface} {sB sRd : Stmt} {κB κo κc : ℕ} {κRd : ℕ → ℕ}
    (hB : DrvR.SortedMeets sB κB)
    (hRd : RoundMeetsL (gradeCtx O) (DrvR.shCost κo) (DrvR.cuCost κo) cutGran sRd κRd)
    (hκc : ∀ μ, 15 ≤ μ →
      DrvR.lvNch μ ≤ κc * (lemma41Nat μ + 1) ∧
      (DrvR.lvNch μ + 1) * (Nat.clog 2 (4 * DrvR.lvNch μ + 4) + 1) ≤ κc * (lemma41Nat μ + 1) ∧
      (DrvR.lvNch μ + 1) * DrvR.shCost κo (DrvR.lvGr μ) * DrvR.cuCost κo (DrvR.lvGr μ) *
          (cutGran (DrvR.lvGr μ) + Nat.clog 2 (DrvR.lvGr μ) + 1) ≤ κc * (lemma41Nat μ + 1))
    {Kb : ℕ} {P : Polygon} {W : ℕ} {c₁ c : Config} {L : List (ℕ × ℕ × ℕ)} {E : List ℕ}
    {reg : ℕ → Set Point} {lam : ℕ} (X : DrvR.LvCtx O P W c₁ L E reg lam)
    (hI3 : L.length * 2 ^ Cost.ceilBeta lam ≤
      DrvR.lvCnt lam * (2 ^ topGrade P.n + 2 ^ Cost.ceilBeta lam))
    (hInv : DrvR.LvInv O P W c₁ L E reg Kb (L.length + 1) c)
    (hroom : c.nreg ALLOC + tailK κB κc κRd * (L.length + 1) *
      (lemma41Nat (DrvR.nextLvl lam) + 1) ≤ W)
    {c₄ : Config} {k : ℕ} (e : Exec P W (tailS sB sRd) c c₄ k) :
    c₄.nreg 210000 = lam ∧ DrvR.InvAt DrvR.lvCnt P c₄ (DrvR.nextLvl lam) ∧
      ∃ (L' : List (ℕ × ℕ × ℕ)) (E' : List ℕ), DrvR.StateAt P c₄ L' E' ∧
        (interiorModel (Qof P)).DegLe (famOf (interiorModel (Qof P)) (Qof P) L') 4 ∧
        (interiorModel (Qof P)).Semigranular (famOf (interiorModel (Qof P)) (Qof P) L')
          (2 ^ (Cost.ceilBeta (DrvR.nextLvl lam) + 12)) ∧
        famOf (interiorModel (Qof P)) (Qof P) L ⊆ famOf (interiorModel (Qof P)) (Qof P) L' ∧
        (∀ r, r < L.length + 1 → ∀ Lx : List (ℕ × ℕ × ℕ),
          DrvR.RegMem c.nmem (c.nreg ALLOC) (c₁.nreg 211009) (c₁.nreg ALLOC) (Qof P)
            (BuildNF.buildNF (interiorModel (Qof P)) (Qof P) L E) r Lx →
          famOf (interiorModel (Qof P)) (Qof P) Lx ⊆ famOf (interiorModel (Qof P)) (Qof P) L') ∧
        RestLocal (interiorModel (Qof P))
          (famOf (interiorModel (Qof P)) (Qof P) L ∪
            {x | ∃ r, r < L.length + 1 ∧ ∃ Lx : List (ℕ × ℕ × ℕ),
              DrvR.RegMem c.nmem (c.nreg ALLOC) (c₁.nreg 211009) (c₁.nreg ALLOC) (Qof P)
                (BuildNF.buildNF (interiorModel (Qof P)) (Qof P) L E) r Lx ∧
              x ∈ famOf (interiorModel (Qof P)) (Qof P) Lx})
          (famOf (interiorModel (Qof P)) (Qof P) L') := by
  classical
  -- the pieces of the run
  obtain ⟨cg₀, kg₀, cs₀, ks₀, cr₀, kr₀, k₄₀, eg, es, er, e4⟩ : ∃ cg₀ kg₀ cs₀ ks₀ cr₀ kr₀ k₄₀,
      Exec P W gatherS c cg₀ kg₀ ∧ Exec P W (DrvR.splS sB) cg₀ cs₀ ks₀ ∧
        Exec P W ltRd cs₀ cr₀ kr₀ ∧ Exec P W sRd cr₀ c₄ k₄₀ := by
    have e' : Exec P W (.seq gatherS (.seq (DrvR.splS sB) (.seq ltRd sRd))) c c₄ k := e
    cases e' with
    | seq e₁ e₂ =>
      cases e₂ with
      | seq e₂ e₃ =>
        cases e₃ with
        | seq e₃ e₄ => exact ⟨_, _, _, _, _, _, _, e₁, e₂, e₃, e₄⟩
  unfold tailK at hroom
  have hInv' := hInv
  obtain ⟨hw, -, h11, hfix, hlow, -, hnreg, -, -, hA1, -, C, NR, γR, Lx, h12, hMx, hMor, hreg⟩ :=
    hInv'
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
  obtain ⟨hdg, hdk⟩ := xg.det eg
  subst cg₀ kg₀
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
  obtain ⟨hds, hdks⟩ := xs.det es
  subst cs₀ ks₀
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
  obtain ⟨hdr, hdkr⟩ := xr0.det er
  subst cr₀ kr₀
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
  obtain ⟨c', k₄, x₄, hk₄, ⟨keepR, postR⟩, F₄⟩ := hRd.1 P W cr wr
    ⟨X.envD (hcore 0 (by norm_num)) (hcore 1 (by norm_num)) memr (by omega), by rw [u00]; norm_num,
      by rw [rγ]; exact Nat.one_le_two_pow, by rw [rγ]; exact X.big2, L ++ L₂, E', hst,
      by rw [u00]; exact fdeg, by rw [rγ]; exact fsg⟩
    (by
      show cr.nreg ALLOC + κRd (cr.nreg 216000) * (rd cr bDownDrv 3 + 1) *
        DrvR.shCost κo (cr.nreg 216001) * DrvR.cuCost κo (cr.nreg 216001) *
        (cutGran (cr.nreg 216001) + Nat.clog 2 (cr.nreg 216001) + 1) ≤ W
      rw [hcostR, Ar]; omega)
  obtain ⟨hd4, hdk4⟩ := x₄.det e4
  subst c₄ k₄₀
  obtain ⟨L', E'', st', sub', deg', sg', cnt'⟩ := postR (L ++ L₂) E' hst
  have locR := hRd.2 P W cr wr
    ⟨X.envD (hcore 0 (by norm_num)) (hcore 1 (by norm_num)) memr (by omega), by rw [u00]; norm_num,
      by rw [rγ]; exact Nat.one_le_two_pow, by rw [rγ]; exact X.big2, L ++ L₂, E', hst,
      by rw [u00]; exact fdeg, by rw [rγ]; exact fsg⟩
    (by
      show cr.nreg ALLOC + κRd (cr.nreg 216000) * (rd cr bDownDrv 3 + 1) *
        DrvR.shCost κo (cr.nreg 216001) * DrvR.cuCost κo (cr.nreg 216001) *
        (cutGran (cr.nreg 216001) + Nat.clog 2 (cr.nreg 216001) + 1) ≤ W
      rw [hcostR, Ar]; omega)
    c' k₄ x₄ (L ++ L₂) L' E' E'' hst st'
  have hk₄' : k₄ ≤ κRd (cr.nreg 216000) * (rd cr bDownDrv 3 + 1) *
      DrvR.shCost κo (cr.nreg 216001) * DrvR.cuCost κo (cr.nreg 216001) *
      (cutGran (cr.nreg 216001) + Nat.clog 2 (cr.nreg 216001) + 1) := hk₄
  rw [hcostR] at hk₄'
  have RF4 : Restore.RF DrvR.drvBands (c.nreg ALLOC) cr c' k₄ :=
    Restore.RF.of_frame F₄ Acr
  -- the conclusion
  have hsub : famOf (interiorModel (Qof P)) (Qof P) (L ++ L₂) ⊆
      famOf (interiorModel (Qof P)) (Qof P) L' := by
    have := sub'; rwa [DrvT.F_buildNF, DrvT.F_buildNF] at this
  have st'' := st'
  refine ⟨?_, ?_, L', E'', st'', by rw [← DrvT.F_buildNF]; exact deg',
    by rw [← DrvT.F_buildNF, ← rγ]; exact sg', fun x hx => hsub ?_,
    ⟨fun r hr Lx' hRM x hx => hsub ?_, ?_⟩⟩
  · rw [keepR _ (Or.inl rfl), gr _ (by norm_num) (by norm_num),
      keepS _ (Or.inl ⟨by norm_num, by norm_num⟩), g00]
  · obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11⟩ := st'
    refine ⟨s1, s2, L', E'', s3, s4, s5, s6, s7, s8, s9, s10, s11, deg', by rw [← rγ]; exact sg',
      ?_⟩
    have h2 : L'.length + 1 ≤ 2 ^ (DrvR.regCap + 4) * ((L ++ L₂).length + 1) := by
      rw [u00] at cnt'; exact cnt'
    exact i3_step X.h16 X.hlp hI3 (n_le_top P) X.r06 fcnt h2
  · obtain ⟨y, hy, rfl⟩ := hx
    exact ⟨y, List.mem_append_left _ hy, rfl⟩
  · have hreg' := (hreg r hr).2
    have hLx : Lx' = Lx r := BuildNF.chordListAt_unique hRM.2.2.2.1 hreg'.2.2.2.1
      (hRM.1.symm.trans hreg'.1)
    subst hLx
    obtain ⟨y, hy, rfl⟩ := hx
    exact ⟨y, List.mem_append_right _ (List.mem_flatMap.2 ⟨r, List.mem_range.2 hr, hy⟩), rfl⟩

  · -- the locality of the rounds
    have hF0 : famOf (interiorModel (Qof P)) (Qof P) (L ++ L₂) =
        famOf (interiorModel (Qof P)) (Qof P) L ∪
          {x | ∃ r, r < L.length + 1 ∧ ∃ Lx : List (ℕ × ℕ × ℕ),
            DrvR.RegMem c.nmem (c.nreg ALLOC) (c₁.nreg 211009) (c₁.nreg ALLOC) (Qof P)
              (BuildNF.buildNF (interiorModel (Qof P)) (Qof P) L E) r Lx ∧
            x ∈ famOf (interiorModel (Qof P)) (Qof P) Lx} := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        rcases List.mem_append.1 hy with hy | hy
        · exact Or.inl ⟨y, hy, rfl⟩
        · obtain ⟨r, hr, hyr⟩ := List.mem_flatMap.1 hy
          exact Or.inr ⟨r, List.mem_range.1 hr, Lx r, (hreg r (List.mem_range.1 hr)).2,
            y, hyr, rfl⟩
      · rintro (⟨y, hy, rfl⟩ | ⟨r, hr, Lx', hRM, y, hy, rfl⟩)
        · exact ⟨y, List.mem_append_left _ hy, rfl⟩
        · have hLx : Lx' = Lx r := BuildNF.chordListAt_unique hRM.2.2.2.1
            (hreg r hr).2.2.2.2.1 (hRM.1.symm.trans (hreg r hr).2.1)
          subst hLx
          exact ⟨y, List.mem_append_right _ (List.mem_flatMap.2 ⟨r, List.mem_range.2 hr, hy⟩),
            rfl⟩
    rw [← hF0]
    exact locR

end

end Chazelle.Refinement
