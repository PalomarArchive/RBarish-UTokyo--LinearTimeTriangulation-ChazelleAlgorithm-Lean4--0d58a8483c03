module

public import Chazelle.Core.DownPhaseDrvRLvE
public import Chazelle.Refinement.L41Base
public import Chazelle.Refinement.HookDet

/-!
# Refinement, down phase: one iteration of the region loop, by determinism

One iteration of the region loop of a level (`DrvR.lvBody sH sR sX`, region `j`) is

```
lvRegA ; sH ; lvRegB ; sR ; (lvRegC ; sX ; lvRegE ; lvRegD)
```

(host RAM, region procedure, extraction, table entry).  Only the region procedure `sR` makes
merge calls.  The existing lemma `DrvR.lvBody_exec` gives the invariant `LvInv` after the
iteration; it hides two facts the refinement needs:

* the configuration at which the region procedure starts satisfies its precondition (`RegPre`,
  the precondition of `RegMeets`), with the host `regHost li n N j` of region `j`;
* the kept chords stored in the table entry `j` are `Extract.kept (reg j) S_R`, where `S_R` is
  the submap computed by the region procedure (the normal form at register `219211` on its
  exit, read for the host chain), and the iteration keeps the memory below the allocator
  outside the table entry.

**`lvBody_det`** states them for every run of the pieces (by determinism, `Exec.det`, against the
steps of `DrvR.lvBody_exec`).
-/

namespace Chazelle.Refinement

open Machine Chazelle Chazelle.Core Machine.Stmt Programs SignK BuildRam DrvR
open BuildNF (codeLe)

@[expose] public section

/-- **The precondition of the region procedure** (`RegMeets`, D5): the environment, the merge
grade `μ ≥ 7` in register `219202`, `C = 2^μ`, the target granularity `γ₀` of the pieces, the
host `H` at `219200` (at most `20` items, well formed, regular, simple, runs of at most `2 C`
edges). -/
def RegPre (O : OracleIface) (P : Polygon) (W : ℕ) (c : Config) : Prop :=
  GoodEnv P ∧ hostWords P.n ≤ W ∧
    (gradeCtx O).holds P c.nmem (c.nreg 219205) (c.nreg ALLOC) ∧
    7 ≤ c.nreg 219202 ∧ c.nreg 219202 ≤ c.nmem (c.nreg 219205) ∧
    c.nreg 219203 = 2 ^ c.nreg 219202 ∧
    2 * gradeGran (c.nreg 219202) ≤ c.nreg 219204 ∧ 128 ≤ c.nreg 219204 ∧
    c.nreg 219204 ≤ 4096 * 2 ^ Cost.ceilBeta (c.nreg 219202) ∧
    c.nreg 219204 + 129 ≤ (gradeCtx O).cap P c.nmem (c.nreg 219205) ∧
    ∃ H : Host, Robust (c.nreg ALLOC) c.nmem (fun m => HostAt m (c.nreg 219200) H) ∧
      c.nreg 219200 + 3 * H.length + 1 ≤ c.nreg ALLOC ∧
      H.length ≤ 20 ∧ HostWF (Qof P).n H ∧ HostRegular (Qof P).n H ∧
      (H.poly (Qof P)).Simple ∧
      c.nreg 219201 = (H.pts (Qof P).n).length ∧ 3 ≤ c.nreg 219201 ∧
      ∀ a ℓ, HostItem.run a ℓ ∈ H → ℓ ≤ 2 * c.nreg 219203

/-- The rest of an iteration after the region procedure. -/
def lvRest (sX : Stmt) : Stmt := .seq lvRegC (.seq sX (.seq lvRegE lvRegD))

theorem lvBody_eq (sH sR sX : Stmt) :
    lvBody sH sR sX = .seq lvRegA (.seq sH (.seq lvRegB (.seq sR (lvRest sX)))) := rfl

section exec

variable {P : Polygon} {W : ℕ}

open Classical in
set_option maxHeartbeats 16000000 in
/-- **One iteration of the region loop, by determinism.**  For every run of the pieces before
the region procedure: the region precondition holds at its start (with the host of region `j`,
within the region budget); for every run of the region procedure and of the rest: the invariant
`LvInv` after `j + 1` regions, the memory below the allocator is kept outside the table entry
`T + 3 j`, and the kept list in the table entry `j` decodes to `Extract.kept (reg j) S_R`, `S_R`
the submap of the normal form at register `219211` on the exit of the region procedure, read
for the host chain. -/
theorem lvBody_det {O : OracleIface} {sH sR sX : Stmt} {κH κR κX : ℕ}
    (hH : HostMeets sH κH) (hR : RegMeets O sR κR) (hX : ExtMeets sX κX)
    (hR1 : HostR1Spec) (hLM : LevelMathSpec)
    {c₁ : Config} {L : List (ℕ × ℕ × ℕ)} {E : List ℕ} {reg : ℕ → Set Point} {lam : ℕ}
    (ctx : LvCtx O P W c₁ L E reg lam) {Kb : ℕ}
    (hKb : 30 + κH + κR * (lemma41Nat (nextLvl lam) + 1) + κX * (lvNch (nextLvl lam) + 1) +
      lvNch (nextLvl lam) ≤ Kb)
    (hroom : c₁.nreg ALLOC + (L.length + 1) * Kb ≤ W)
    {j : ℕ} {c : Config} (hj : j < L.length + 1) (hinv : LvInv O P W c₁ L E reg Kb j c)
    {cA cH cB : Config} {kA kH kB : ℕ} (eA : Exec P W lvRegA c cA kA) (eH : Exec P W sH cA cH kH)
    (eB : Exec P W lvRegB cH cB kB) :
    RegPre O P W cB ∧ cB.nreg ALLOC + κR * (lemma41Nat (cB.nreg 219202) + 1) ≤ W ∧
      cB.nreg 219202 = nextLvl lam ∧ cB.nreg 219204 = 3 * 2 ^ (Cost.ceilBeta (nextLvl lam) + 10) ∧
      cB.nreg 219205 = c₁.nreg (coreReg 1) ∧ (∀ a, a < c.nreg ALLOC → cB.nmem a = c.nmem a) ∧
      HostAt cB.nmem (cB.nreg 219200) (regHost (decide (Mountain.LeftInside (Qof P))) (Qof P).n
        (BuildNF.buildNF (interiorModel (Qof P)) (Qof P) L E) j) ∧
      ∀ {cR cD : Config} {kR kD : ℕ}, Exec P W sR cB cR kR → Exec P W (lvRest sX) cR cD kD →
        LvInv O P W c₁ L E reg Kb (j + 1) cD ∧ c.nreg ALLOC ≤ cD.nreg ALLOC ∧
        (∀ a, a < c.nreg ALLOC → (a < c₁.nreg 211009 + 3 * j ∨ c₁.nreg 211009 + 3 * j + 3 ≤ a) →
          cD.nmem a = c.nmem a) ∧
        (∃ (NR : NF) (C : Chain), NFAt cR.nmem (cR.nreg 219211) NR ∧
          C.P = (regHost (decide (Mountain.LeftInside (Qof P))) (Qof P).n
            (BuildNF.buildNF (interiorModel (Qof P)) (Qof P) L E) j).poly (Qof P) ∧
          C.s = 0 ∧ C.m + 1 = C.P.n) ∧
        ∀ (NR : NF), NFAt cR.nmem (cR.nreg 219211) NR → ∀ (C : Chain),
          C.P = (regHost (decide (Mountain.LeftInside (Qof P))) (Qof P).n
            (BuildNF.buildNF (interiorModel (Qof P)) (Qof P) L E) j).poly (Qof P) →
          C.s = 0 → C.m + 1 = C.P.n → ∀ Lx : List (ℕ × ℕ × ℕ),
          RegMem cD.nmem (cD.nreg ALLOC) (c₁.nreg 211009) (c₁.nreg ALLOC) (Qof P)
            (BuildNF.buildNF (interiorModel (Qof P)) (Qof P) L E) j Lx →
          {x | ∃ y ∈ Lx, x = (recOf y).toSet (interiorModel (Qof P)) (Qof P)} =
            Extract.kept (reg j) (NR.F (chainModel C) (Qof P)) := by
  have hinv' := hinv
  obtain ⟨hw, h10, h11, hfix, hmem, hrmem, hoth, hroth, hout, hA1, hA2, C, NR, γR, Lx, htot, hMx,
    hM0, hdat⟩ := hinv'
  set Q := Qof P with hQ
  set N := BuildNF.buildNF (interiorModel Q) Q L E with hN
  set T := c₁.nreg 211009 with hT
  set A₁ := c₁.nreg ALLOC with hA₁
  set μ := nextLvl lam with hμ
  set γ₀ := 3 * 2 ^ (Cost.ceilBeta μ + 10) with hγ₀
  have hT9 : T + 3 * (L.length + 1) = A₁ := ctx.r09
  have fx : ∀ q, LvFixed q → c.nreg q = c₁.nreg q := hfix
  have f05 := fx 210005 (by unfold LvFixed; omega)
  have f02 := fx 211002 (by unfold LvFixed; omega)
  have f04 := fx 211004 (by unfold LvFixed; omega)
  have f06 := fx 211006 (by unfold LvFixed; omega)
  have f08 := fx 211008 (by unfold LvFixed; omega)
  have f09 := fx 211009 (by unfold LvFixed; omega)
  have f14 := fx 211014 (by unfold LvFixed; omega)
  have f31 := fx 230001 (by unfold LvFixed; omega)
  have f30 := fx 230000 (by unfold LvFixed; omega)
  have hjr : j < N.nRegions := by rw [nRegions_bnf]; exact hj
  have hjK : (j + 1) * Kb ≤ (L.length + 1) * Kb := Nat.mul_le_mul_right _ (by omega)
  have hjK' : (j + 1) * Kb = j * Kb + Kb := by ring
  -- the math of region `j`
  obtain ⟨hHwf, hHreg, hHsimp, -, -, -, -⟩ :=
    hR1 P L E reg j ctx.good ctx.hL ctx.ok ctx.perm ctx.sort ctx.deg ctx.regs hjr
  have hsz := (hLM P L E reg lam ctx.good ctx.hL ctx.ok ctx.perm ctx.sort ctx.deg ctx.wt
    ctx.regs).1
  obtain ⟨hH20, hrun, hpt3, hpt10⟩ := hsz j hjr
  set H := regHost (decide (Mountain.LeftInside Q)) Q.n N j with hHdef
  -- A: the arguments of the host RAM
  obtain ⟨cA', kA', eA', hkA, a00, a01, a02⟩ := lvRegA_exec (P := P) c hw
  obtain ⟨hcA, hkA'⟩ := eA'.det eA
  subst cA kA
  have gA : FrameB BregA c cA' := exec_frameB eA' wr_lvRegA
  have hwA := eA'.wb_right
  have AA : cA'.nreg ALLOC = c.nreg ALLOC := gA.1 _ (by decide)
  have hnfA : NFWithin cA'.nmem (cA'.nreg 215000) (cA'.nreg ALLOC) N := by
    rw [a00, f05, gA.2.2.1, AA]
    exact (ctx.nf.transport hmem).mono (by omega)
  -- H: the host
  obtain ⟨cH', kH', eH', hkH, frH, keepH, b10, b10', hHA, b12⟩ := callH hH cA' hwA ctx.good
    ctx.wh ctx.hL ctx.ok ctx.perm ctx.sort ctx.deg hnfA (by rw [a02, f08]; exact ctx.r08)
    (by rw [a02, f08]; exact ctx.r08') (by rw [a01, h10]) hj (by rw [AA]; omega)
  obtain ⟨hcH, hkH'⟩ := eH'.det eH
  subst cH kH
  have hwH := eH'.wb_right
  have AH : cH'.nreg ALLOC ≤ cA'.nreg ALLOC + kH' := frH.2.2.2.2.2.2
  have AH' : cA'.nreg ALLOC ≤ cH'.nreg ALLOC := frH.2.2.2.2.2.1
  set HB := cH'.nreg 215010 with hHB
  -- B: the arguments of the region procedure
  obtain ⟨cB', kB', eB', hkB, d00, d01, d02, d03, d04, d05⟩ := lvRegB_exec (P := P) cH' hwH
  obtain ⟨hcB, hkB'⟩ := eB'.det eB
  subst cB kB
  have gB : FrameB BregB cH' cB' := exec_frameB eB' wr_lvRegB
  have hwB := eB'.wb_right
  have AB : cB'.nreg ALLOC = cH'.nreg ALLOC := gB.1 _ (by decide)
  have kHq : ∀ q, bandOf q = bDownDrv → (q < 215000 ∨ 216000 ≤ q) → cH'.nreg q = c.nreg q :=
    fun q hq hr => (keepH q hq hr).trans (gA.1 q (by
      simp only [BregA, decide_eq_false_iff_not]; omega))
  have core : ∀ q, bandOf q ∉ ({bDownDrv} : Finset ℕ) → q ≠ ALLOC → cH'.nreg q = c.nreg q :=
    fun q hq hA => (frH.1 q hq hA).trans (gA.1 q (by
      simp only [Finset.mem_singleton, bandOf, bDownDrv] at hq
      simp only [BregA, decide_eq_false_iff_not]; omega))
  have mB : ∀ a, a < c.nreg ALLOC → cB'.nmem a = c.nmem a := fun a ha => by
    rw [gB.2.2.1, frH.2.2.1 a (by omega), gA.2.2.1]
  have envB : EnvD (gradeCtx O) P W cB' := ctx.envD
    (by rw [show coreReg 0 = 230000 from rfl, gB.1 _ (by decide), core _ (by decide) (by decide)]
        exact f30)
    (by rw [show coreReg 1 = 230001 from rfl, gB.1 _ (by decide), core _ (by decide) (by decide)]
        exact f31)
    (fun a ha => (mB a (by omega)).trans (hmem a ha)) (by omega)
  have g31 : cB'.nreg 219205 = c₁.nreg (coreReg 1) := by
    rw [d05, core _ (by decide) (by decide)]; exact f31
  have hXB : (gradeCtx O).holds P cB'.nmem (c₁.nreg (coreReg 1)) (cB'.nreg ALLOC) := by
    have := envB.2.2.2.2.1
    rwa [gB.1 _ (by decide), core _ (by decide) (by decide), show coreReg 1 = 230001 from rfl,
      f31] at this
  have hcapB : P.n - 1 ≤ (gradeCtx O).cap P cB'.nmem (c₁.nreg (coreReg 1)) := by
    have := envB.2.2.2.2.2
    rwa [gB.1 _ (by decide), core _ (by decide) (by decide), show coreReg 1 = 230001 from rfl,
      f31] at this
  have hHrob : Robust (cB'.nreg ALLOC) cB'.nmem (fun m => HostAt m HB H) := by
    rw [AB, gB.2.2.1]; exact hostAt_robust hHA b10'
  have hjKb : c.nreg ALLOC + Kb ≤ W := by
    have := hA2; omega
  have hroomR : cB'.nreg ALLOC + κR * (lemma41Nat μ + 1) ≤ W := by
    have e1 : cB'.nreg ALLOC ≤ c.nreg ALLOC + κH := by omega
    have e2 : 30 + κH + κR * (lemma41Nat μ + 1) ≤ Kb := by omega
    omega
  -- the region precondition
  have r02 : cB'.nreg 219202 = μ := by
    rw [d02, kHq _ (by decide) (by decide), f02]; exact ctx.r02
  have r03 : cB'.nreg 219203 = 2 ^ μ := by
    rw [d03, kHq _ (by decide) (by decide), f04]; exact ctx.r04
  have r04 : cB'.nreg 219204 = γ₀ := by
    rw [d04, kHq _ (by decide) (by decide), f06]; exact ctx.r06
  have h7 : 7 ≤ μ := by rw [hμ]; unfold nextLvl; omega
  have hμg := mu_le_grades hcapB ctx.h16 ctx.hlp
  have hpre : RegPre O P W cB' :=
    ⟨ctx.good, ctx.wh, by rw [g31]; exact hXB, by rw [r02]; exact h7,
      by rw [r02, g31]; exact hμg, by rw [r03, r02], by rw [r02, r04]; exact (g0_facts μ).1,
      by rw [r04]; exact (g0_facts μ).2.1, by rw [r02, r04]; exact (g0_facts μ).2.2,
      by rw [r04, g31]; exact le_trans ctx.big hcapB,
      H, by rw [d00]; exact hHrob, by rw [d00, AB]; exact b10', hH20, hHwf, hHreg, hHsimp,
      by rw [d01, b12], by rw [d01, b12]; exact hpt3, by rw [r03]; exact hrun⟩
  refine ⟨hpre, by rw [r02]; exact hroomR, r02, r04, g31, mB, by rw [d00, gB.2.2.1]; exact hHA,
    fun {cR cD kR kD} eR eRest => ?_⟩
  -- R: the region procedure
  obtain ⟨cR', kR', eR', hkR, frR, keepR, e10, e11, e12, e12', hmwf, hmd, NRj, hNRj, hcj⟩ :=
    callR hR cB' hwB ctx.good ctx.wh (HB := HB) (H := H) d00 (by rw [d01, b12])
      r02 r03 r04 g31 hXB h7 hμg (g0_facts μ).1 (g0_facts μ).2.1 (g0_facts μ).2.2
      (le_trans ctx.big hcapB) hHrob (by rw [AB]; exact b10') hH20 hHwf hHreg hHsimp hpt3
      hrun hroomR
  obtain ⟨hcR, hkR''⟩ := eR'.det eR
  subst cR kR
  have hwR := eR'.wb_right
  have hkR' : kR' ≤ κR * (lemma41Nat μ + 1) := hkR
  have AR : cR'.nreg ALLOC ≤ cB'.nreg ALLOC + kR' := frR.2.2.2.2.2.2
  have AR' : cB'.nreg ALLOC ≤ cR'.nreg ALLOC := frR.2.2.2.2.2.1
  have kRq : ∀ q, bandOf q = bDownDrv → (q < 218000 ∨ 220000 ≤ q) → ¬(219200 ≤ q ∧ q ≤ 219205) →
      cR'.nreg q = cH'.nreg q := fun q hq hr hb => (keepR q hq hr).trans (gB.1 q (by
        simp only [BregB, decide_eq_false_iff_not]; omega))
  -- the rest
  have eRest' : Exec P W (.seq lvRegC (.seq sX (.seq lvRegE lvRegD))) cR' cD kD := eRest
  obtain ⟨cC, kC, cX, kX, cE, kE, kD₀, eC, eX, eE, eD⟩ : ∃ cC kC cX kX cE kE kD₀,
      Exec P W lvRegC cR' cC kC ∧ Exec P W sX cC cX kX ∧ Exec P W lvRegE cX cE kE ∧
        Exec P W lvRegD cE cD kD₀ := by
    cases eRest' with
    | seq e₁ e₂ =>
      cases e₂ with
      | seq e₂ e₃ =>
        cases e₃ with
        | seq e₃ e₄ => exact ⟨_, _, _, _, _, _, _, e₁, e₂, e₃, e₄⟩
  -- C: the arguments of the extraction
  obtain ⟨cC', kC', eC', hkC, x00, x01, x02, x03, x04, x05, x06⟩ := lvRegC_exec (P := P) cR' hwR
  obtain ⟨hcC, hkC'⟩ := eC'.det eC
  subst cC kC
  have gC : FrameB BregC cR' cC' := exec_frameB eC' wr_lvRegC
  have hwC := eC'.wb_right
  have AC : cC'.nreg ALLOC = cR'.nreg ALLOC := gC.1 _ (by decide)
  have mC : ∀ a, a < c.nreg ALLOC → cC'.nmem a = c.nmem a := fun a ha => by
    rw [gC.2.2.1, frR.2.2.1 a (by omega), mB a ha]
  have hnfC : NFWithin cC'.nmem (cC'.nreg 217000) (cC'.nreg ALLOC) N := by
    rw [x00, kRq _ (by decide) (by decide) (by decide), kHq _ (by decide) (by decide), f05]
    exact ((ctx.nf.transport fun a ha => (mC a (by omega)).trans (hmem a ha)).mono (by omega))
  have hHrobC : Robust (cC'.nreg ALLOC) cC'.nmem (fun m => HostAt m HB H) := by
    rw [AC, gC.2.2.1]; exact hHrob.frame frR
  have hpt : (hostChainOf Q H hpt3).m + 1 ≤ 10 * 2 ^ μ + 8 := by
    rw [hostChainOf_m]; show (H.poly Q).n ≤ _; rw [DownMath.host_poly_n]; exact hpt10
  have hnch : NRj.chords.length ≤ lvNch μ := nch_le hHsimp hcj e12 hpt rfl
  have hroomX : cC'.nreg ALLOC + κX * (NRj.chords.length + 1) ≤ W := by
    have e1 : cC'.nreg ALLOC ≤ c.nreg ALLOC + κH + κR * (lemma41Nat μ + 1) := by
      have := hkR'; omega
    have e2 : κX * (NRj.chords.length + 1) ≤ κX * (lvNch μ + 1) :=
      Nat.mul_le_mul_left _ (by omega)
    have e3 : 30 + κH + κR * (lemma41Nat μ + 1) + κX * (lvNch μ + 1) ≤ Kb := by omega
    omega
  -- X: the extraction
  obtain ⟨cX', kX', eX', hkX, frX, keepX, Lj, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10⟩ :=
    callX hX cC' hwC ctx.good ctx.wh ctx.hL ctx.ok ctx.perm ctx.sort ctx.deg ctx.regs hnfC
      (by rw [x02, kRq _ (by decide) (by decide) (by decide), kHq _ (by decide) (by decide), f08]
          exact ctx.r08)
      (by rw [x02, kRq _ (by decide) (by decide) (by decide), kHq _ (by decide) (by decide), f08]
          exact ctx.r08')
      (by rw [x01, kRq _ (by decide) (by decide) (by decide), kHq _ (by decide) (by decide), h10])
      hj (by rw [x03, kRq _ (by decide) (by decide) (by decide)]) x05 hHrobC
      (by rw [AC]; omega) (by rw [x04, kRq _ (by decide) (by decide) (by decide)]; exact b12)
      (hostChainOf_P _ _ hpt3) (hostChainOf_s _ _ hpt3) (hostChainOf_m _ _ hpt3)
      (by rw [AC, gC.2.2.1]; exact hmwf) (by rw [AC, gC.2.2.1]; exact hmd)
      (by rw [x06, AC, gC.2.2.1]; exact hNRj) hcj.1 hroomX
  obtain ⟨hcX, hkX''⟩ := eX'.det eX
  subst cX kX
  have hwX := eX'.wb_right
  have AX : cX'.nreg ALLOC ≤ cC'.nreg ALLOC + kX' := frX.2.2.2.2.2.2
  have AX' : cC'.nreg ALLOC ≤ cX'.nreg ALLOC := frX.2.2.2.2.2.1
  have kXq : ∀ q, bandOf q = bDownDrv → q < 215000 → cX'.nreg q = c.nreg q := fun q hq hr => by
    rw [keepX q hq (by omega), gC.1 q (by simp only [BregC, decide_eq_false_iff_not]; omega),
      kRq q hq (by omega) (by omega), kHq q hq (by omega)]
  -- the lengths of the kept lists
  have hLj : Lj.length ≤ lvNch μ := by
    have h2 := len_le_of_kept y7 y8 (fun x hx => hx.1) hcj.1.1.1
    rw [Gran.ncard_F hcj.1] at h2
    exact h2.trans hnch
  have hlen_r : ∀ r, r < j → (Lx r).length ≤ lvNch μ := by
    intro r hr
    have hrr : r < N.nRegions := by rw [nRegions_bnf]; omega
    obtain ⟨hok_r, -⟩ := hdat r hr
    have hok_r' := hok_r
    obtain ⟨hCP, -, hCm, -⟩ := hok_r'
    have simp_r := (hR1 P L E reg r ctx.good ctx.hL ctx.ok ctx.perm ctx.sort ctx.deg ctx.regs
      hrr).2.2.1
    have sz := (hsz r hrr).2.2.2
    rw [ctx.r06] at hok_r
    refine regOK_len (μ := μ) hok_r (by rw [hCP]; exact simp_r) ?_
    rw [hCm, hCP, DownMath.host_poly_n]; exact sz
  have htot_le : ((List.range j).flatMap Lx).length ≤ j * lvNch μ := by
    rw [List.length_flatMap]
    have := List.sum_le_length_nsmul ((List.range j).map fun r => (Lx r).length) (lvNch μ)
      (fun x hx => by
        obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hx
        exact hlen_r r (List.mem_range.1 hr))
    simpa using this
  -- E: the largest length
  obtain ⟨cE', kE', eE', hkE, z13⟩ := lvRegE_exec (P := P) cX' hwX
  obtain ⟨hcE, hkE'⟩ := eE'.det eE
  subst cE kE
  have gE : FrameB BregE cX' cE' := exec_frameB eE' wr_lvRegE
  have hwE := eE'.wb_right
  have kEq : ∀ q, q ≠ 211013 → cE'.nreg q = cX'.nreg q := fun q hq => gE.1 q (by
    simp only [BregE, decide_eq_false_iff_not]; exact hq)
  -- D: the table entry
  have hNK1 : (j + 1) * lvNch μ ≤ (j + 1) * Kb := Nat.mul_le_mul_left _ (by omega)
  have hjm : (j + 1) * lvNch μ = j * lvNch μ + lvNch μ := by ring
  obtain ⟨cD', kD', eD', hkD, w12, w10, wp, wl, wb, wm, wrr, wrm, wout⟩ :=
    lvRegD_exec (P := P) cE' hwE (T := T) (j := j) (ℓ := Lj.length)
      (tot := ((List.range j).flatMap Lx).length)
      (by rw [kEq _ (by decide), kXq _ (by decide) (by decide)]; exact f09)
      (by rw [kEq _ (by decide), kXq _ (by decide) (by decide)]; exact h10)
      (by rw [kEq _ (by decide), kXq _ (by decide) (by decide), f14]; exact ctx.r14)
      (kEq _ (by decide)) (by rw [kEq _ (by decide)]; exact y5) (kEq _ (by decide))
      (by rw [kEq _ (by decide), kXq _ (by decide) (by decide)]; exact htot)
      (by omega) (by omega) (by omega)
  obtain ⟨hcD, hkD'⟩ := eD'.det eD
  subst cD kD₀
  have gD : FrameM BregD cE' cD' := exec_frameM eD' wrM_lvRegD
  have kDq : ∀ q, q ≠ 211020 → q ≠ 211012 → q ≠ 211010 → cD'.nreg q = cE'.nreg q :=
    fun q h1 h2 h3 => gD.1 q (by simp only [BregD, decide_eq_false_iff_not]; omega)
  have AD : cD'.nreg ALLOC = cX'.nreg ALLOC := by
    rw [kDq _ (by decide) (by decide) (by decide), kEq _ (by decide)]
  -- the memory
  have hmD : ∀ a, a < c.nreg ALLOC → (a < T + 3 * j ∨ T + 3 * j + 3 ≤ a) →
      cD'.nmem a = c.nmem a := fun a ha hb => by
    rw [wm a hb, gE.2.2.1, frX.2.2.1 a (by omega), mC a ha]
  -- the invariant, from `lvBody_exec`
  have ex : Exec P W (lvBody sH sR sX) c cD' (kA' + (kH' + (kB' + (kR' + (kC' + (kX' +
      (kE' + kD'))))))) := .seq eA' (.seq eH' (.seq eB' (.seq eR' (.seq eC' (.seq eX'
        (.seq eE' eD'))))))
  obtain ⟨c₀, k₀, e₀, hI₀, -, -⟩ := lvBody_exec hH hR hX hR1 hLM ctx hKb hroom hj hinv
  have hc₀ : c₀ = cD' := (e₀.det ex).1
  rw [hc₀] at hI₀
  refine ⟨hI₀, by omega, hmD, ⟨NRj, hostChainOf Q H hpt3, hNRj.nfAt, hostChainOf_P _ _ hpt3,
    hostChainOf_s _ _ hpt3, hostChainOf_m _ _ hpt3⟩, fun NR hNR C' hCP hCs hCm Lx' hRM => ?_⟩
  -- the kept list of region `j`
  have hC' : C' = hostChainOf Q H hpt3 :=
    L41.chain_eq (by rw [hCP]; rfl) (by rw [hCs]; rfl) (by
      have := hostChainOf_m Q H hpt3
      rw [hostChainOf_P] at this
      rw [hCP] at hCm
      omega)
  subst hC'
  have hF : NR.F (chainModel (hostChainOf Q H hpt3)) Q =
      NRj.F (chainModel (hostChainOf Q H hpt3)) Q := hNR.F_eq hNRj.nfAt _ _
  rw [hF, ← y7]
  obtain ⟨m1, -, -, m4, -⟩ := hRM
  have hCLj : ChordListAt cD'.nmem (cD'.nmem (T + 3 * j)) Lj := by
    rw [wp]
    exact clAt_congr y6 fun x hx1 hx2 => by rw [wm x (by right; omega), gE.2.2.1]
  have hlen : Lx'.length = Lj.length := by rw [← m1, wl]
  rw [BuildNF.chordListAt_unique m4 hCLj hlen]

end exec

end

end Chazelle.Refinement
