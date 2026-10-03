module

public import Chazelle.Refinement.DownLv
public import Chazelle.Refinement.DownTail
public import Chazelle.Refinement.Alg.Down
public import Chazelle.Refinement.Template
public import Chazelle.Core.DownPhaseDrvLSMain
public import Chazelle.Refinement.DownHostGap

/-!
# Refinement, down phase: one level, its log

One level of the down phase is the template `levelT sH sRT sX sB sRd`:

```
lvPar ; lvLoop sH sRT sX ; tailS sB sRd
```

(the parameters and the region table, the region loop with the region template `sRT`, the tail);
`chzLevelH` is `levelT hostS (rgS pieceT hook) xS sortedStmt (roundsS …)` (`chzLevelH_eq`).

**`downLevel_log`**: from the precondition of `LevelSpec` at level `λ` (within the budget of
`DrvLS.levelSpec_of_loop` with the tail constant `tailK`), every observed run of the level keeps
`λ`, establishes `Inv(μ)`, and its log decodes to the merges of a level of the abstract model
(`Alg.LevelRun`) from the current submap `S` on entry to the current submap `S'` on exit
(`DrvFam`): the regions of `S` (`reg r`, `r ≤ K`, from the region correspondence of the normal
form), their hosts `regHost li n N r` (`HostFor`, from H-R1), their region runs (the log
contract `RegLog` of the region template, `hRlog`), and the restoration
`S ∪ ⋃_R kept R S_R ⊆ S'` (`tail_det`).

The steps of `DrvLS.levelSpec_of_loop` (parameters, context, invariant at `0`) are followed,
identifying the configurations by determinism.
-/

namespace Chazelle.Refinement

open Machine Chazelle Chazelle.Core Machine.Stmt Programs DrvR DrvLS
open BuildNF (codeLe)
open BuildRegions (famOf)

@[expose] public section

/-- **One level, as a template**: parameters, the region loop with the region template `sRT`,
the tail. -/
def levelT (sH sRT sX sB sRd : Stmt) : Stmt :=
  .seq lvPar (.seq (lvLoop sH sRT sX) (DrvLT.tailS sB sRd))

theorem chzLevelH_eq : chzLevelH = levelT DrvH.hostS
    (DrvG.rgS (DrvP.pieceS (L41.l41S hook) Hardening.Program.chzBrute BuildRam.buildStmt
      Hardening.Program.chzGran) hook) DrvX.xS DownNF.sortedStmt
    (DrvD.roundsS
      (Restore.findS (IOrc.shI (ShootCut.shooter OracleR.qry)) (IOrc.cuI ShootCut.cutter))
      DownNF.sortedStmt) := rfl

/-- The cost conditions of the tail (`LvCostSpec`, for the oracle constant `κo`). -/
def TailCost (κo κc : ℕ) : Prop :=
  ∀ μ, 15 ≤ μ →
    lvNch μ ≤ κc * (lemma41Nat μ + 1) ∧
    (lvNch μ + 1) * (Nat.clog 2 (4 * lvNch μ + 4) + 1) ≤ κc * (lemma41Nat μ + 1) ∧
    (lvNch μ + 1) * shCost κo (lvGr μ) * cuCost κo (lvGr μ) *
        (cutGran (lvGr μ) + Nat.clog 2 (lvGr μ) + 1) ≤ κc * (lemma41Nat μ + 1)

section level

variable {P : Polygon} {W : ℕ}

open Classical in
set_option maxHeartbeats 16000000 in
/-- **One level, observed.** -/
theorem downLevel_log {O : OracleIface} {h sH sRT sX sB sRd : Stmt} {κH κR κX κB κo κc n₀ : ℕ}
    {κRd : ℕ → ℕ} {Step : Polygon → Alg.MergeEv → Prop}
    {TabD : Polygon → (ℕ → ℕ) → ℕ → (ℕ → ℕ → Set (Set Point)) → Prop}
    (hNH : NoHook sH) (hNX : NoHook sX) (hNT : NoHook (DrvLT.tailS sB sRd))
    (hH : HostMeets sH κH) (hR : RegMeets O (sRT.fill h) κR) (hXm : ExtMeets sX κX)
    (hR1 : HostR1Spec) (hLM : LevelMathSpec)
    (hB : SortedMeets sB κB) (hRd : RoundMeetsL (gradeCtx O) (shCost κo) (cuCost κo) cutGran sRd κRd)
    (hκc : TailCost κo κc)
    (hn₀ : ∀ n, n₀ ≤ n → 2 ^ (Cost.ceilBeta (topGrade n) + 13) + 200 ≤ n)
    (hRlog : ∀ (c₁ : Config) (lam : ℕ) (T : ℕ → ℕ → Set (Set Point)),
      (gradeCtx O).holds P c₁.nmem (c₁.nreg (coreReg 1)) (c₁.nreg 211009) →
      TabD P c₁.nmem (c₁.nreg (coreReg 1)) T →
      RegLog O P W h sRT κR c₁ lam
        (Alg.RegionRun (Step P) (Qof P) T (Alg.nextGrade lam) (Alg.lvGamma0 (Alg.nextGrade lam))))
    {c : Config} (hw : WordsBounded W c)
    (hpre : EnvD (gradeCtx O) P W c ∧ n₀ ≤ P.n ∧ 16 ≤ rd c bDownDrv 0 ∧
      rd c bDownDrv 0 ≤ topGrade P.n ∧ InvAt lvCnt P c (rd c bDownDrv 0))
    (hroom : c.nreg ALLOC + κLv κH κR κX κc (tailK κB κc κRd) *
      ((rd c bDownDrv 3 + 1) * (lemma41Nat (nextLvl (rd c bDownDrv 0)) + 1)) ≤ W)
    {c' : Config} {k : ℕ} {Lg : List Call}
    (e : ExecH P W (Exec P W h) (levelT sH sRT sX sB sRd) c c' k Lg) :
    c'.nreg 210000 = c.nreg 210000 ∧ InvAt lvCnt P c' (nextLvl (c.nreg 210000)) ∧
      ∀ T, TabD P c.nmem (c.nreg (coreReg 1)) T →
        ∃ (evs : List Alg.MergeEv) (S S' : Set (Set Point)), LogDec P (Lg.map Call.io) evs ∧
          DrvFam P c S ∧ DrvFam P c' S' ∧
          Alg.LevelRun (Step P) (Qof P) T (c.nreg 210000) S evs S' := by
  obtain ⟨hE, hn, h16, hlp, hInv⟩ := hpre
  obtain ⟨hG, hW3, hWh, hS, hXh, hcap⟩ := hE
  obtain ⟨lam, hlam⟩ : ∃ lam, c.nreg 210000 = lam := ⟨_, rfl⟩
  simp only [rd21, Nat.reduceAdd] at h16 hlp hInv hroom
  rw [hlam] at h16 hlp hInv hroom
  rw [hlam]
  obtain ⟨hD, hDa, L, E, hK, hLb, hLa, hEb, hEa, hok, hperm, hsort, hN, hdeg, hwt, hcnt⟩ := hInv
  have hQ : (Qof P).Simple := (shearInvariance (epsOf P) P).1 hG.1
  obtain ⟨-, -, -, reg, g1, g2, g3, g4, -⟩ := DownMath.isNF_build hQ hok hperm hsort
  set X := lemma41Nat (nextLvl lam) + 1 with hX
  set K := L.length with hKdef
  set κT := tailK κB κc κRd with hκT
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
  have hKb' : 30 + κH + κR * (lemma41Nat (nextLvl lam) + 1) + κX * (lvNch (nextLvl lam) + 1) +
      lvNch (nextLvl lam) ≤ Kb := le_rfl
  have hA₁ : c₁.nreg ALLOC = c.nreg ALLOC + 3 * (K + 1) := d99
  have hroomL : c₁.nreg ALLOC + (L.length + 1) * Kb ≤ W := by
    rw [hA₁]
    have hkb : (K + 1) * Kb ≤ (Kb + 2) * (K + 1) := by
      rw [Nat.mul_comm]; exact Nat.mul_le_mul_right _ (by omega)
    generalize κLv κH κR κX κc κT * ((K + 1) * X) = u at hcost hroom
    generalize (Kb + 2) * (K + 1) = v at hcost hkb
    generalize κT * (K + 1) * X = w at hcost
    generalize (K + 1) * Kb = z at hkb ⊢
    omega
  -- the observed run: parameters, loop, tail
  have e' : ExecH P W (Exec P W h) (.seq lvPar (.seq (lvLoop sH sRT sX) (DrvLT.tailS sB sRd)))
      c c' k Lg := e
  obtain ⟨cP, kP, k₂₃, LP, L₂₃, eP, e₂₃, -, rfl⟩ := e'.seq_split
  obtain ⟨xP, rfl⟩ := eP.noHook_toExec noHook_lvPar
  obtain ⟨hcP, hkP⟩ := e₁.det xP
  subst cP kP
  obtain ⟨c₂, k₂, k₃, LL, LT, eL, eT, -, rfl⟩ := e₂₃.seq_split
  obtain ⟨xT, rfl⟩ := eT.noHook_toExec hNT
  have xL : Exec P W (lvLoop sH (sRT.fill h) sX) c₁ c₂ k₂ := by
    have := eL.erase
    rwa [lvLoop_fill, hNH.fill_eq, hNX.fill_eq] at this
  -- 4. the loop
  obtain ⟨c₂', k₂', e₂', I₂, hk₂, hA₂⟩ :=
    lvLoop_exec hH hR hXm hR1 hLM ctx hKb' hroomL inv0
  obtain ⟨hc₂, hk₂'⟩ := e₂'.det xL
  subst c₂' k₂'
  -- 5. the tail
  have hroomT : c₂.nreg ALLOC + tailK κB κc κRd * (L.length + 1) *
      (lemma41Nat (nextLvl lam) + 1) ≤ W := by
    rw [← hκT]
    generalize κLv κH κR κX κc κT * ((K + 1) * X) = u at hcost hroom
    generalize (Kb + 2) * (K + 1) = v at hcost hk₂
    generalize κT * (K + 1) * X = w at hcost ⊢
    omega
  obtain ⟨t00, tInv, L', E', hst', hdeg', hsg', hsubS, hsubK, hlocT⟩ :=
    tail_det hB hRd hκc ctx hcnt I₂ hroomT xT
  refine ⟨t00, tInv, fun T hT => ?_⟩
  -- the log of the loop
  have hT1 : TabD P c₁.nmem (c₁.nreg (coreReg 1)) T := by rw [hmm, hc1]; exact hT
  obtain ⟨-, -, evs, SR, hdec, hrr⟩ :=
    lvLoop_log hNH hNX hH hR hXm hR1 hLM ctx hKb' hroomL (hRlog c₁ lam T ctx.holds hT1) inv0 eL
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, C₂, NR₂, γR₂, Lx₂, -, -, -, hdat₂⟩ := I₂
  set Q := Qof P with hQdef
  set N := BuildNF.buildNF (interiorModel Q) Q L E with hNdef
  have hnR : N.nRegions = L.length + 1 := nRegions_bnf
  have hFN : N.F (interiorModel Q) Q = famOf (interiorModel Q) Q L := DrvT.F_buildNF _ _ _ _
  refine ⟨(List.range (L.length + 1)).flatMap evs, famOf (interiorModel Q) Q L,
    famOf (interiorModel Q) Q L', ?_, ⟨L, hK', hLa.holds, rfl⟩,
    ⟨L', hst'.2.2.1, hst'.2.2.2.2.1.holds, rfl⟩, ?_⟩
  · simpa using hdec
  -- the level of the abstract model
  refine ⟨(List.range (L.length + 1)).map fun r =>
      ⟨reg r, regHost (decide (Mountain.LeftInside Q)) Q.n N r, SR r, evs r⟩,
    ?_, fun U => ?_, fun d hd => ?_, ?_, ?_⟩
  · rw [List.map_map]
    refine List.Nodup.map_on (fun r hr r' hr' hrr' => ?_) List.nodup_range
    exact g1.2.1 r r' (by rw [hnR]; exact List.mem_range.1 hr)
      (by rw [hnR]; exact List.mem_range.1 hr') hrr'
  · rw [List.map_map, ← hFN]
    constructor
    · intro hU
      obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hU
      exact g1.1 r (by rw [hnR]; exact List.mem_range.1 hr)
    · intro hU
      obtain ⟨r, hr, rfl⟩ := g1.2.2 U hU
      exact List.mem_map.2 ⟨r, List.mem_range.2 (by rw [← hnR]; exact hr), rfl⟩
  · obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hd
    have hr' := List.mem_range.1 hr
    obtain ⟨a1, -, a3, a4, a5, a6, -⟩ :=
      hR1 P L E reg r hG ctx.hL hok hperm hsort hdeg ⟨g1, g2, g3, g4⟩ (by rw [hnR]; exact hr')
    refine ⟨⟨a1, a3, a4, ?_, ?_, ?_⟩, (hrr r hr').1⟩
    · rw [← hFN]; exact a5
    · rw [← hFN]; exact a6
    · obtain ⟨cg, hcg, hseg⟩ := regHost_gap P L E reg r hG ctx.hL hok hperm hsort
        ⟨g1, g2, g3, g4⟩ (by rw [hnR]; exact hr')
      exact ⟨cg, by rw [← hFN]; exact hcg, hseg⟩
  · rw [List.flatMap_map]
  · refine ⟨?_, ?_, hdeg', hsg', ?_⟩
    · rintro x (hx | hx)
      · exact hsubS hx
      · obtain ⟨_, ⟨d, hd, rfl⟩, hxd⟩ := hx
        obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hd
        have hr' := List.mem_range.1 hr
        have hM := (hdat₂ r hr').2
        have hkept := (hrr r hr').2 _ hM
        exact hsubK r hr' _ hM (by
          show x ∈ {c | ∃ y ∈ Lx₂ r, c = (recOf y).toSet (interiorModel Q) Q}
          rw [hkept]; exact hxd)
    · exact hst'.2.2.2.2.2.2.2.1.1
    · -- the locality of the restoration
      have hF0 : famOf (interiorModel Q) Q L ∪
          ⋃₀ ((fun d : Alg.RegionData => Extract.kept d.R d.S) ''
            {d | d ∈ (List.range (L.length + 1)).map fun r =>
              (⟨reg r, regHost (decide (Mountain.LeftInside Q)) Q.n N r, SR r, evs r⟩ :
                Alg.RegionData)}) =
          famOf (interiorModel Q) Q L ∪
            {x | ∃ r, r < L.length + 1 ∧ ∃ Lx : List (ℕ × ℕ × ℕ),
              RegMem c₂.nmem (c₂.nreg ALLOC) (c₁.nreg 211009) (c₁.nreg ALLOC) Q N r Lx ∧
              x ∈ famOf (interiorModel Q) Q Lx} := by
        ext x
        constructor
        · rintro (hx | ⟨_, ⟨d, hd, rfl⟩, hxd⟩)
          · exact Or.inl hx
          · obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hd
            have hr' := List.mem_range.1 hr
            have hM := (hdat₂ r hr').2
            have hkept := (hrr r hr').2 _ hM
            refine Or.inr ⟨r, hr', Lx₂ r, hM, ?_⟩
            show x ∈ {c | ∃ y ∈ Lx₂ r, c = (recOf y).toSet (interiorModel Q) Q}
            rw [hkept]; exact hxd
        · rintro (hx | ⟨r, hr, Lx, hM, hxL⟩)
          · exact Or.inl hx
          · have hkept := (hrr r hr).2 _ hM
            refine Or.inr ⟨_, ⟨_, List.mem_map.2 ⟨r, List.mem_range.2 hr, rfl⟩, rfl⟩, ?_⟩
            show x ∈ Extract.kept (reg r) (SR r)
            rw [← hkept]; exact hxL
      rw [hF0]
      exact hlocT

end level

end

end Chazelle.Refinement
