module

public import Chazelle.Refinement.DownLevelRun
public import Chazelle.Refinement.DownRg
public import Chazelle.Core.DownPhaseDrvMain
public meta import Chazelle.Refinement.HookTac

/-!
# Refinement, down phase: the whole phase, its log

The down phase is the template

```
downS transS (levelT sH sRT sX sB sRd) sBase n₀
  = transS ; (lamP ; guardS) ; while 15 < g (level ; lamNext ; guardS) ; sBase ; copy
```

(`chzDownH = downT …` for the program's parts, `chzDownH_eq`).  Only the levels make merge calls
(in the region template `sRT`).

* `regLog_of`: the log contract `RegLog` of the region template at the loop's configurations,
  from `RegMeetsH` (`DownRg`) and the locality of the table decoding (`TabLocal`);
* **`down_log`**: from the precondition of `DownPhaseSpecH` within the budget of
  `DrvR.downPhaseH_of_parts`, every observed run of the down phase has a log decoding into the
  merges of a down run of the abstract model (`Alg.DownRun`) for the grade table `T` decoded at
  `coreReg 1` and the submap `Stop` of the top chain decoded at `coreReg 2` (the shape of
  `DownGood`, `Main.lean`).

The steps of `DrvR.downPhaseH_of_parts` are followed, identifying the configurations by
determinism; the level loop is followed with `ExecH.whileLtN_induct`, the invariant being
`DrvR.LoopI` with the current submap (`DrvFam`), the calls so far, and the levels so far as a
prefix of a down run.
-/

namespace Chazelle.Refinement

open Machine Chazelle Chazelle.Core Machine.Stmt Programs DrvR DrvLS
open BuildRegions (famOf)

@[expose] public section

/-! ## Closed pieces -/

theorem noHook_guardS (n₀ : ℕ) : NoHook (guardS n₀) := by
  unfold guardS
  refine .seq (NoHook.block ?_) (.ifLtN .skip (.instr rfl))
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl <;> rfl

theorem noHook_lamP : NoHook lamP := NoHook.of_hookFreeB (by decide)

theorem noHook_lamNext : NoHook lamNext := NoHook.of_hookFreeB (by decide)

/-- The tail of the program's levels has no marker. -/
theorem noHook_chzTail : NoHook (DrvLT.tailS DownNF.sortedStmt
    (DrvD.roundsS
      (Restore.findS (IOrc.shI (ShootCut.shooter OracleR.qry)) (IOrc.cuI ShootCut.cutter))
      DownNF.sortedStmt)) := by no_hook

/-- Filling the level template. -/
theorem levelT_fill {sH sRT sX sB sRd : Stmt} (h : Stmt) (hNH : NoHook sH) (hNX : NoHook sX)
    (hNT : NoHook (DrvLT.tailS sB sRd)) :
    (levelT sH sRT sX sB sRd).fill h = levelT sH (sRT.fill h) sX sB sRd := by
  unfold levelT
  rw [fill_seq, fill_seq, noHook_lvPar.fill_eq, lvLoop_fill, hNH.fill_eq, hNX.fill_eq,
    hNT.fill_eq]

/-! ## The region contract at the loop's configurations -/

/-- **`RegLog` from `RegMeetsH`**: the region template's log contract, at every configuration of
the region loop of a level (the table decoding is local below the table of the context). -/
theorem regLog_of {O : OracleIface} {h sRT : Stmt} {κR : ℕ} {Step : Polygon → Alg.MergeEv → Prop}
    {TabD : TabDec} (hRH : RegMeetsH O (callsOf h) Step TabD sRT κR) (hTL : TabLocal O TabD)
    {P : Polygon} {W : ℕ} (c₁ : Config) (lam : ℕ) (T : ℕ → ℕ → Set (Set Point))
    (hX : (gradeCtx O).holds P c₁.nmem (c₁.nreg (coreReg 1)) (c₁.nreg 211009))
    (hT : TabD P c₁.nmem (c₁.nreg (coreReg 1)) T) :
    RegLog O P W h sRT κR c₁ lam
      (Alg.RegionRun (Step P) (Qof P) T (Alg.nextGrade lam) (Alg.lvGamma0 (Alg.nextGrade lam))) := by
  intro cB hpre hbud h02 h04 h05 hmem cR kR LR eR H hH
  obtain ⟨cR', kR', LR', eR', -, -, -, hgood⟩ := hRH P W cB eR.wb_left hpre hbud
  obtain ⟨rfl, rfl, rfl⟩ := ExecH.det (callFun_exec P W h) eR' eR
  have hTB : TabD P cB.nmem (cB.nreg 219205) T := by
    rw [h05]; exact hTL P c₁.nmem cB.nmem _ _ T hX hmem hT
  obtain ⟨evs, SR, hdec, hrun, hNF⟩ := hgood T hTB H hH
  rw [h02, h04] at hrun
  exact ⟨evs, SR, hdec, hrun, hNF⟩

/-! ## The down phase -/

/-- The precondition of the down phase (`DownPhaseSpecH`). -/
def DownPreD (X : MemCtx) (P : Polygon) (W : ℕ) (c : Config) : Prop :=
  GoodEnv P ∧ P.n + 3 ≤ W ∧
    Robust (c.nreg ALLOC) c.nmem (fun m => SetupAt m (c.nreg (coreReg 0)) P.n (c.nreg ALLOC)) ∧
    X.holds P c.nmem (c.nreg (coreReg 1)) (c.nreg ALLOC) ∧
    P.n - 1 ≤ X.cap P c.nmem (c.nreg (coreReg 1)) ∧
    ∃ C N, TopChain P C ∧ Robust (c.nreg ALLOC) c.nmem (fun m => NFAt m (c.nreg (coreReg 2)) N) ∧
      IsCanonicalNF (chainModel C) (Qof P) N (topGran P.n) 4

/-- The constant of the down phase (`DrvR.downPhaseH_of_parts`). -/
noncomputable def downK (κT κB Cb κL n₀ : ℕ) : ℕ := κT + κB + 2 * potConst Cb (κL + 20) + n₀ + 300

/-- The constant of a level (`DrvLS.levelSpec_of_loop` with the tail `tail_meets`). -/
def levelK (κH κR κX κc κB : ℕ) (κRd : ℕ → ℕ) : ℕ := κLv κH κR κX κc (tailK κB κc κRd)


/-- The postcondition of the down phase (`DownPhaseSpecH`). -/
def DownPostD (P : Polygon) (_ c' : Config) : Prop :=
  ∃ N, Robust (c'.nreg ALLOC) c'.nmem (fun m => NFAt m (c'.nreg (coreReg 3)) N) ∧
    IsNF (interiorModel (Qof P)) (Qof P) N ∧
    N.F (interiorModel (Qof P)) (Qof P) = (interiorModel (Qof P)).Full ∧
    ∀ k, k < N.nChords → (N.chord k).h < P.n

set_option maxHeartbeats 8000000 in
/-- **The down phase for explicit programs** (the body of `DownPhaseSpecH (gradeCtx O)` for
`downS transS sL sB n₀`; the proof of `DrvR.downPhaseH_of_parts`). -/
theorem down_meets {O : OracleIface} {sL sB : Stmt} {κTr κL κB n₀ C : ℕ}
    (hc : ∀ l, lvCnt l ≤ C)
    (hT : Meets DrvT.transS drvBands
      (fun P W c => EnvD (gradeCtx O) P W c ∧
        ∃ C N, TopChain P C ∧ Robust (c.nreg ALLOC) c.nmem (fun m => NFAt m (c.nreg (coreReg 2)) N) ∧
          IsCanonicalNF (chainModel C) (Qof P) N (topGran P.n) 4)
      (fun P _ c' => InvAt lvCnt P c' (topGrade P.n))
      (fun P _ => κTr * (P.n + 1)))
    (hL : Meets sL drvBands
      (fun P W c => EnvD (gradeCtx O) P W c ∧ n₀ ≤ P.n ∧ 16 ≤ rd c bDownDrv 0 ∧
        rd c bDownDrv 0 ≤ topGrade P.n ∧ InvAt lvCnt P c (rd c bDownDrv 0))
      (fun P c c' => rd c' bDownDrv 0 = rd c bDownDrv 0 ∧
        InvAt lvCnt P c' (nextLvl (rd c bDownDrv 0)))
      (fun _ c => κL * ((rd c bDownDrv 3 + 1) * (lemma41Nat (nextLvl (rd c bDownDrv 0)) + 1))))
    (hB : Meets sB drvBands
      (fun P W c => EnvD (gradeCtx O) P W c ∧
        ∃ lam, lam ≤ topGrade P.n ∧ (lam < 16 ∨ P.n < n₀) ∧ InvAt lvCnt P c lam)
      (fun P _ c' => ∃ N, Robust (c'.nreg ALLOC) c'.nmem (fun m => NFAt m (rd c' bDownDrv 6) N) ∧
        IsNF (interiorModel (Qof P)) (Qof P) N ∧
        N.F (interiorModel (Qof P)) (Qof P) = (interiorModel (Qof P)).Full)
      (fun P _ => κB * (P.n + 1))) :
    Meets (downS DrvT.transS sL sB n₀) phaseBands (DownPreD (gradeCtx O)) DownPostD
      (fun P _ => downK κTr κB C κL n₀ * (P.n + 1)) := by
  have hX : (gradeCtx O).CapLocal := gradeCtx_capLocal O
  intro P W c hw hpre hroom
  unfold downK at hroom
  obtain ⟨hG, hn3, hSet, hXh, hcap, hTop⟩ := hpre
  replace hroom : c.nreg ALLOC + (κTr + κB + 2 * potConst C (κL + 20) + n₀ + 300) * (P.n + 1) ≤ W :=
    hroom
  obtain ⟨κ, hκ⟩ : ∃ κ, κTr + κB + 2 * potConst C (κL + 20) + n₀ + 300 = κ := ⟨_, rfl⟩
  rw [hκ] at hroom
  obtain ⟨f, hf⟩ : ∃ f, lvlBudget (κL + 20) lvCnt (topGrade P.n) = f := ⟨_, rfl⟩
  have hn1 : n₀ + 300 ≤ κ * (P.n + 1) := by
    have := Nat.le_mul_of_pos_right κ (show 0 < P.n + 1 by omega)
    omega
  have hWh : hostWords P.n ≤ W := by
    have := hostWords_le (n := P.n) (show 272 ≤ κ by omega); omega
  have hE : EnvD (gradeCtx O) P W c := ⟨hG, hn3, hWh, hSet, hXh, hcap⟩
  have hpot : pot f (topGrade P.n) ≤ potConst C (κL + 20) * (2 * P.n + 2) := hf ▸
    (pot_lvlBudget_le hc (κL + 20) (topGrade P.n) _ le_rfl).trans
      (Nat.mul_le_mul_left _ (two_pow_topGrade_le P.n))
  have hbud : κTr * (P.n + 1) + κB * (P.n + 1) + 1 + pot f (topGrade P.n) + 13 ≤ κ * (P.n + 1) := by
    have : potConst C (κL + 20) * (2 * P.n + 2) = 2 * potConst C (κL + 20) * (P.n + 1) := by ring
    rw [← hκ]; nlinarith
  -- the transition
  obtain ⟨c₁, k₁, e₁, hk₁, hInv₁, hF₁⟩ := hT P W c hw ⟨hE, hTop⟩ (by
    show c.nreg ALLOC + κTr * (P.n + 1) ≤ W; omega)
  replace hk₁ : k₁ ≤ κTr * (P.n + 1) := hk₁
  have hw₁ := e₁.wb_right
  have hE₁ := hE.frame hX hF₁ bCore_notin_drvBands
  have hA₁ := hF₁.2.2.2.2.2.2
  -- `λ := p` and the guard
  have hS₁ := hE₁.setup
  have hSA := hS₁.2.2.2
  obtain ⟨c₂, k₂, e₂, hk₂, hl₂, hr₂, hr₂', hm₂, hrr₂, hrm₂, ho₂⟩ :=
    lamP_exec (P := P) c₁ hw₁ rfl (by omega)
  have hw₂ := e₂.wb_right
  rw [hS₁.2.1] at hl₂
  obtain ⟨c₃, k₃, e₃, hk₃, hg₃, h15₃, hr₃, hr₃', hl₃, hm₃, hrr₃, hrm₃, ho₃⟩ :=
    guardS_exec (P := P) n₀ c₂ hw₂ (by omega) (by omega)
  have hw₃ := e₃.wb_right
  have hF₂ : Frame {bDownDrv} c₁ c₂ k₂ := frame_drv hr₂ hm₂ hrr₂ hrm₂ ho₂
  have hF₃ : Frame {bDownDrv} c₂ c₃ k₃ := frame_drv hr₃ hm₃ hrr₃ hrm₃ ho₃
  have hA2 : c₂.nreg ALLOC = c₁.nreg ALLOC := hr₂ ALLOC (by unfold ALLOC; omega)
  have hA3 : c₃.nreg ALLOC = c₂.nreg ALLOC := hr₃ ALLOC (by unfold ALLOC; omega)
  have hl3 : rd c₃ bDownDrv 0 = topGrade P.n := by rw [rd_drv, Nat.add_zero, hl₃, hl₂]
  have hInv₃ : InvAt lvCnt P c₃ (topGrade P.n) :=
    hInv₁.transport (fun i h1 h5 => by
      rw [rd_drv, rd_drv, hr₃' _ (by omega) (by omega), hr₂' _ (by omega) (by omega)])
      (by rw [hA3, hA2]) (fun a _ => by rw [hm₃, hm₂])
  have hE₃ : EnvD (gradeCtx O) P W c₃ := hE₁.frame hX (hF₂.trans hF₃) (by simp [bCore, bDownDrv])
  have hI₃ : LoopI (gradeCtx O) lvCnt n₀ f (κB * (P.n + 1) + 1) P W c₃ := by
    refine ⟨hw₃, hE₃, by rw [hl3], by rw [hl3]; exact hInv₃, ?_, h15₃, ?_⟩
    · rw [hg₃, hl₃]
    · rw [hl3, hA3, hA2]; omega
  -- the level loop
  obtain ⟨c₄, k₄, e₄, hI₄, hx₄, hF₄, hk₄⟩ := whileLtN_potential_frame (P := P) (W := W)
    (a := 210008) (b := 210007) (body := levelBody sL n₀) (B := drvBands)
    (LoopI (gradeCtx O) lvCnt n₀ f (κB * (P.n + 1) + 1) P W) (fun c => pot f (rd c bDownDrv 0))
    (fun c h => h.1)
    (fun c h ht => hf ▸ levelBody_step hX hL (P := P) (W := W) (by omega) (hf ▸ h) ht) hI₃
  rw [hl3] at hk₄
  obtain ⟨hw₄, hE₄, hlp₄, hInv₄, hg₄, h15₄, hroom₄⟩ := hI₄
  -- the base
  have hbase : 16 > rd c₄ bDownDrv 0 ∨ P.n < n₀ := by
    by_cases h : n₀ ≤ P.n
    · rw [ite_eq_left h] at hg₄; left; show c₄.nreg 210000 < 16; omega
    · right; omega
  obtain ⟨c₅, k₅, e₅, hk₅, ⟨N, hN, hNF, hFull⟩, hF₅⟩ := hB P W c₄ hw₄
    ⟨hE₄, rd c₄ bDownDrv 0, hlp₄, by omega, hInv₄⟩ (by
      show c₄.nreg ALLOC + κB * (P.n + 1) ≤ W; omega)
  replace hk₅ : k₅ ≤ κB * (P.n + 1) := hk₅
  have hw₅ := e₅.wb_right
  -- the final copy
  have e₆ := Exec.copyN (P := P) hw₅ 230003 210006
  refine ⟨_, k₁ + ((k₂ + k₃) + (k₄ + (k₅ + 1))),
    Exec.seq e₁ (Exec.seq (Exec.seq e₂ e₃) (Exec.seq e₄ (Exec.seq e₅ e₆))), ?_, ?_, ?_⟩
  · show _ ≤ (κTr + κB + 2 * potConst C (κL + 20) + n₀ + 300) * (P.n + 1)
    rw [hκ]; omega
  · refine ⟨N, ?_, hNF, hFull, fun k hk => ?_⟩
    · show Robust _ _ fun m => NFAt m ((upd c₅.nreg 230003 (c₅.nreg 210006)) 230003) N
      rw [Machine.upd_same]
      have hA : (upd c₅.nreg 230003 (c₅.nreg 210006)) ALLOC = c₅.nreg ALLOC := by
        rw [Machine.upd_other]; unfold ALLOC; omega
      show Robust ((upd c₅.nreg 230003 (c₅.nreg 210006)) ALLOC) c₅.nmem _
      rw [hA]; exact hN
    · have := hNF.2.2.2.choose_spec.2.2.2.2.2.1 k hk
      rwa [show (Qof P).n = P.n from shear_n _ _] at this
  · have hF₆ : Frame {bCore} c₅ { c₅ with nreg := upd c₅.nreg 230003 (c₅.nreg 210006) } 1 :=
      frame_core (fun r hr => by rw [Config.nreg_mk, Machine.upd_other _ _ _ hr]) rfl rfl rfl rfl
    have h23 : (drvBands ∪ (({bDownDrv} : Finset ℕ) ∪ {bDownDrv} ∪ (drvBands ∪ (drvBands ∪ {bCore}))))
        ⊆ phaseBands := by
      intro x hx
      simp only [Finset.mem_union, Finset.mem_singleton] at hx
      rcases hx with hx | ((hx | hx) | hx | hx | hx)
      · exact drvBands_subset hx
      · rw [hx]; decide
      · rw [hx]; decide
      · exact drvBands_subset hx
      · exact drvBands_subset hx
      · rw [hx]; decide
    exact (hF₁.trans ((hF₂.trans hF₃).trans (hF₄.trans (hF₅.trans hF₆)))).mono h23 le_rfl

section down

variable {P : Polygon} {W : ℕ}

open Classical in
set_option maxHeartbeats 32000000 in
/-- **The down phase, observed.** -/
theorem down_log {O : OracleIface} {h sH sRT sX sB sRd sBase : Stmt}
    {κTr κBs κH κR κX κB κo κc n₀ Cb : ℕ} {κRd : ℕ → ℕ} {Step : Polygon → Alg.MergeEv → Prop}
    {TabD : TabDec}
    (hNH : NoHook sH) (hNX : NoHook sX) (hNT : NoHook (DrvLT.tailS sB sRd)) (hNBase : NoHook sBase)
    (hκTr : DrvT.κT ≤ κTr)
    (hTm : Meets DrvT.transS drvBands
      (fun P W c => EnvD (gradeCtx O) P W c ∧
        ∃ C N, TopChain P C ∧ Robust (c.nreg ALLOC) c.nmem (fun m => NFAt m (c.nreg (coreReg 2)) N) ∧
          IsCanonicalNF (chainModel C) (Qof P) N (topGran P.n) 4)
      (fun P _ c' => InvAt lvCnt P c' (topGrade P.n))
      (fun P _ => κTr * (P.n + 1)))
    (_hBm : Meets sBase drvBands
      (fun P W c => EnvD (gradeCtx O) P W c ∧
        ∃ lam, lam ≤ topGrade P.n ∧ (lam < 16 ∨ P.n < n₀) ∧ InvAt lvCnt P c lam)
      (fun P _ c' => ∃ N, Robust (c'.nreg ALLOC) c'.nmem (fun m => NFAt m (rd c' bDownDrv 6) N) ∧
        IsNF (interiorModel (Qof P)) (Qof P) N ∧
        N.F (interiorModel (Qof P)) (Qof P) = (interiorModel (Qof P)).Full)
      (fun P _ => κBs * (P.n + 1)))
    (hH : HostMeets sH κH) (hR : RegMeets O (sRT.fill h) κR) (hXm : ExtMeets sX κX)
    (hR1 : HostR1Spec) (hLM : LevelMathSpec)
    (hB : SortedMeets sB κB) (hRd : RoundMeetsL (gradeCtx O) (shCost κo) (cuCost κo) cutGran sRd κRd)
    (hκc : TailCost κo κc)
    (hn₀ : ∀ n, n₀ ≤ n → 2 ^ (Cost.ceilBeta (topGrade n) + 13) + 200 ≤ n)
    (hCb : ∀ l, lvCnt l ≤ Cb)
    (hRlog : ∀ (c₁ : Config) (lam : ℕ) (T : ℕ → ℕ → Set (Set Point)),
      (gradeCtx O).holds P c₁.nmem (c₁.nreg (coreReg 1)) (c₁.nreg 211009) →
      TabD P c₁.nmem (c₁.nreg (coreReg 1)) T →
      RegLog O P W h sRT κR c₁ lam
        (Alg.RegionRun (Step P) (Qof P) T (Alg.nextGrade lam) (Alg.lvGamma0 (Alg.nextGrade lam))))
    (hTL : TabLocal O TabD)
    {c : Config} (hw : WordsBounded W c) (hpre : DownPreD (gradeCtx O) P W c)
    (hroom : c.nreg ALLOC + downK κTr κBs Cb (levelK κH κR κX κc κB κRd) n₀ * (P.n + 1) ≤ W)
    {c' : Config} {k : ℕ} {L : List Call}
    (e : ExecH P W (Exec P W h) (downS DrvT.transS (levelT sH sRT sX sB sRd) sBase n₀) c c' k L) :
    ∀ T, TabD P c.nmem (c.nreg (coreReg 1)) T → ∀ Stop,
      NodeD P c.nmem (c.nreg (coreReg 2)) 0 (P.n - 1) Stop →
        ∃ evs, Alg.DownRun (Step P) (Qof P) T n₀ Stop evs ∧ LogDec P (L.map Call.io) evs := by
  intro T hT Stop hStop
  have hX : (gradeCtx O).CapLocal := gradeCtx_capLocal O
  obtain ⟨hG, hn3, hSet, hXh, hcap, C, N, hC, hNr, hN⟩ := hpre
  have hStopEq : Stop = N.F (chainModel C) (Qof P) :=
    (hStop N hNr.holds C hC.1 hC.2.1 (by have := hC.2.2; omega)).symm
  subst hStopEq
  set κL := levelK κH κR κX κc κB κRd with hκL
  have hLm := level_meets (sR := sRT.fill h) hH hR hXm hR1 hLM hB hRd.1 hκc hn₀
  replace hroom : c.nreg ALLOC +
      (κTr + κBs + 2 * potConst Cb (κL + 20) + n₀ + 300) * (P.n + 1) ≤ W := hroom
  obtain ⟨κ, hκ⟩ : ∃ κ, κTr + κBs + 2 * potConst Cb (κL + 20) + n₀ + 300 = κ := ⟨_, rfl⟩
  rw [hκ] at hroom
  obtain ⟨f, hf⟩ : ∃ f, lvlBudget (κL + 20) lvCnt (topGrade P.n) = f := ⟨_, rfl⟩
  have hn1 : n₀ + 300 ≤ κ * (P.n + 1) := by
    have := Nat.le_mul_of_pos_right κ (show 0 < P.n + 1 by omega)
    omega
  have hWh : hostWords P.n ≤ W := by
    have := hostWords_le (n := P.n) (show 272 ≤ κ by omega); omega
  have hE : EnvD (gradeCtx O) P W c := ⟨hG, hn3, hWh, hSet, hXh, hcap⟩
  have hpot : pot f (topGrade P.n) ≤ potConst Cb (κL + 20) * (2 * P.n + 2) := hf ▸
    (pot_lvlBudget_le hCb (κL + 20) (topGrade P.n) _ le_rfl).trans
      (Nat.mul_le_mul_left _ (two_pow_topGrade_le P.n))
  have hbud : κTr * (P.n + 1) + κBs * (P.n + 1) + 1 + pot f (topGrade P.n) + 13 ≤
      κ * (P.n + 1) := by
    have : potConst Cb (κL + 20) * (2 * P.n + 2) = 2 * potConst Cb (κL + 20) * (P.n + 1) := by
      ring
    rw [← hκ]; nlinarith
  have hn₀W : n₀ + 15 ≤ W := by omega
  -- the observed run
  have e' : ExecH P W (Exec P W h) (.seq DrvT.transS (.seq (.seq lamP (guardS n₀))
      (.seq (levelLoop (levelT sH sRT sX sB sRd) n₀) (.seq sBase (.instr (.copyN 230003 210006))))))
      c c' k L := e
  obtain ⟨c₁', k₁', kr, LT, Lr, eT, er, -, rfl⟩ := e'.seq_split
  obtain ⟨xT, rfl⟩ := eT.noHook_toExec noHook_transS
  obtain ⟨c₃', kg', kr2, LG, Lr2, eG, er2, -, rfl⟩ := er.seq_split
  obtain ⟨xG, rfl⟩ := eG.noHook_toExec (.seq noHook_lamP (noHook_guardS n₀))
  obtain ⟨c₄', k₄', kr3, LLp, Lr3, eLp, er3, -, rfl⟩ := er2.seq_split
  obtain ⟨-, rfl⟩ := er3.noHook_toExec (.seq hNBase (.instr rfl))
  -- the transition
  obtain ⟨c₁, k₁, e₁, hk₁, hInv₁, hF₁⟩ := hTm P W c hw ⟨hE, C, N, hC, hNr, hN⟩ (by
    show c.nreg ALLOC + κTr * (P.n + 1) ≤ W; omega)
  obtain ⟨hc₁, -⟩ := e₁.det xT
  subst c₁'
  have hfam₁ := transS_fam hw hE hC hNr hN
    (by have := Nat.mul_le_mul_right (P.n + 1) hκTr; omega) xT
  replace hk₁ : k₁ ≤ κTr * (P.n + 1) := hk₁
  have hw₁ := e₁.wb_right
  have hE₁ := hE.frame hX hF₁ bCore_notin_drvBands
  have hA₁ := hF₁.2.2.2.2.2.2
  -- `λ := p` and the guard
  have hS₁ := hE₁.setup
  have hSA := hS₁.2.2.2
  obtain ⟨c₂, k₂, e₂, hk₂, hl₂, hr₂, hr₂', hm₂, hrr₂, hrm₂, ho₂⟩ :=
    lamP_exec (P := P) c₁ hw₁ rfl (by omega)
  have hw₂ := e₂.wb_right
  rw [hS₁.2.1] at hl₂
  obtain ⟨c₃, k₃, e₃, hk₃, hg₃, h15₃, hr₃, hr₃', hl₃, hm₃, hrr₃, hrm₃, ho₃⟩ :=
    guardS_exec (P := P) n₀ c₂ hw₂ (by omega) (by omega)
  have hw₃ := e₃.wb_right
  obtain ⟨c₂', kq₂, kq₃, e₂', e₃', -⟩ : ∃ c₂' kq₂ kq₃, Exec P W lamP c₁ c₂' kq₂ ∧
      Exec P W (guardS n₀) c₂' c₃' kq₃ ∧ True := by
    cases xG with
    | seq x₁ x₂ => exact ⟨_, _, _, x₁, x₂, trivial⟩
  obtain ⟨hc₂, -⟩ := e₂.det e₂'
  subst c₂'
  obtain ⟨hc₃, -⟩ := e₃.det e₃'
  subst c₃'
  have hF₂ : Frame {bDownDrv} c₁ c₂ k₂ := frame_drv hr₂ hm₂ hrr₂ hrm₂ ho₂
  have hF₃ : Frame {bDownDrv} c₂ c₃ k₃ := frame_drv hr₃ hm₃ hrr₃ hrm₃ ho₃
  have hA2 : c₂.nreg ALLOC = c₁.nreg ALLOC := hr₂ ALLOC (by unfold ALLOC; omega)
  have hA3 : c₃.nreg ALLOC = c₂.nreg ALLOC := hr₃ ALLOC (by unfold ALLOC; omega)
  have hl3 : rd c₃ bDownDrv 0 = topGrade P.n := by rw [rd_drv, Nat.add_zero, hl₃, hl₂]
  have hInv₃ : InvAt lvCnt P c₃ (topGrade P.n) :=
    hInv₁.transport (fun i h1 h5 => by
      rw [rd_drv, rd_drv, hr₃' _ (by omega) (by omega), hr₂' _ (by omega) (by omega)])
      (by rw [hA3, hA2]) (fun a _ => by rw [hm₃, hm₂])
  have hE₃ : EnvD (gradeCtx O) P W c₃ := hE₁.frame hX (hF₂.trans hF₃) (by simp [bCore, bDownDrv])
  have hI₃ : LoopI (gradeCtx O) lvCnt n₀ f (κBs * (P.n + 1) + 1) P W c₃ := by
    refine ⟨hw₃, hE₃, by rw [hl3], by rw [hl3]; exact hInv₃, ?_, h15₃, ?_⟩
    · rw [hg₃, hl₃]
    · rw [hl3, hA3, hA2]; omega
  have hfam₃ : DrvFam P c₃ (Trans.pieces (Qof P) (N.F (chainModel C) (Qof P))) :=
    hfam₁.transport (by rw [hr₃' _ (by norm_num) (by norm_num), hr₂' _ (by norm_num) (by norm_num)])
      (by rw [hr₃' _ (by norm_num) (by norm_num), hr₂' _ (by norm_num) (by norm_num)])
      (fun a _ _ => by rw [hm₃, hm₂])
  have hT₃ : TabD P c₃.nmem (c₃.nreg (coreReg 1)) T := by
    have hc1 : c₃.nreg (coreReg 1) = c.nreg (coreReg 1) := by
      rw [show coreReg 1 = 230001 from rfl, hr₃ _ (by omega), hr₂ _ (by omega)]
      exact hF₁.1 (coreReg 1) (by rw [DrvR.coreReg_band 1 (by norm_num)]; exact bCore_notin_drvBands)
        (DrvR.coreReg_ne_alloc 1 (by norm_num))
    rw [hc1]
    exact hTL P c.nmem c₃.nmem _ _ T hXh (fun a ha => by rw [hm₃, hm₂]; exact hF₁.2.2.1 a ha) hT
  -- the level loop
  have hn : (Qof P).n = P.n := shear_n _ _
  obtain ⟨⟨hIe, -, S, evs, -, hdec, hcont⟩, hte⟩ := ExecH.whileLtN_induct
    (fun d l => LoopI (gradeCtx O) lvCnt n₀ f (κBs * (P.n + 1) + 1) P W d ∧
      TabD P d.nmem (d.nreg (coreReg 1)) T ∧
      ∃ S evs, DrvFam P d S ∧ LogDec P l evs ∧
        ∀ evs', Alg.Levels (Step P) (Qof P) T n₀ (d.nreg 210000) S evs' →
          Alg.DownRun (Step P) (Qof P) T n₀ (N.F (chainModel C) (Qof P)) (evs ++ evs'))
    (fun d l d' kb Lb ⟨hI, hTd, S, evs, hS, hdec, hcont⟩ ht eb => by
      -- the pieces of the iteration
      have eb' : ExecH P W (Exec P W h)
          (.seq (levelT sH sRT sX sB sRd) (.seq lamNext (guardS n₀))) d d' kb Lb := eb
      obtain ⟨dL, kL, kN, LLv, LN, eLv, eN, -, rfl⟩ := eb'.seq_split
      obtain ⟨xN, rfl⟩ := eN.noHook_toExec (.seq noHook_lamNext (noHook_guardS n₀))
      have xLv : Exec P W (levelT sH (sRT.fill h) sX sB sRd) d dL kL := by
        have := eLv.erase; rwa [levelT_fill h hNH hNX hNT] at this
      -- the existing step: the invariant at the next test
      obtain ⟨d'', k'', e'', hI'', hF'', -⟩ :=
        levelBody_step hX hLm (P := P) (W := W) hn₀W (hf ▸ hI) ht
      obtain ⟨hd'', -⟩ := e''.det (Exec.seq xLv xN)
      subst d''
      -- the precondition and the budget of the level
      have hI0 := hI
      obtain ⟨hwd, hEd, hlpd, hInvd, hgd, h15d, hroomd⟩ := hI0
      have hn₀n : n₀ ≤ P.n := by
        by_contra hc
        rw [ite_eq_right hc] at hgd; omega
      have h16 : 16 ≤ rd d bDownDrv 0 := by
        rw [ite_eq_left hn₀n] at hgd; show 16 ≤ d.nreg 210000; omega
      have hpotd := pot_of_le (f := f) h16
      have hK := InvAt.len_le hInvd
      have hcost : κL * ((rd d bDownDrv 3 + 1) * (lemma41Nat (nextLvl (rd d bDownDrv 0)) + 1)) +
          20 ≤ f (rd d bDownDrv 0) := by
        rw [← hf]
        unfold lvlBudget kBound
        have h1 : (rd d bDownDrv 3 + 1) * (lemma41Nat (nextLvl (rd d bDownDrv 0)) + 1) ≤
            (lvCnt (rd d bDownDrv 0) * (2 ^ topGrade P.n + 2 ^ Cost.ceilBeta (rd d bDownDrv 0)) /
                2 ^ Cost.ceilBeta (rd d bDownDrv 0) + 1) *
              (lemma41Nat (nextLvl (rd d bDownDrv 0)) + 1) := Nat.mul_le_mul_right _ (by omega)
        have h2 : 1 ≤ (rd d bDownDrv 3 + 1) * (lemma41Nat (nextLvl (rd d bDownDrv 0)) + 1) :=
          Nat.one_le_iff_ne_zero.2 (by positivity)
        nlinarith
      have hbudL : d.nreg ALLOC + κL *
          ((rd d bDownDrv 3 + 1) * (lemma41Nat (nextLvl (rd d bDownDrv 0)) + 1)) ≤ W := by
        omega
      have hpreL : EnvD (gradeCtx O) P W d ∧ n₀ ≤ P.n ∧ 16 ≤ rd d bDownDrv 0 ∧
          rd d bDownDrv 0 ≤ topGrade P.n ∧ InvAt lvCnt P d (rd d bDownDrv 0) :=
        ⟨hEd, hn₀n, h16, hlpd, hInvd⟩
      -- the log of the level
      obtain ⟨-, -, good⟩ := downLevel_log hNH hNX hNT hH hR hXm hR1 hLM hB hRd hκc hn₀ hRlog hwd
        hpreL hbudL eLv
      obtain ⟨evsL, S1, S', hdecL, hS1, hS', hLR⟩ := good T hTd
      obtain rfl : S1 = S := hS1.unique hS
      -- the level, `λ := ⌈βλ⌉ + 11` and the guard
      obtain ⟨dL', kL', eL', hkL, ⟨h0L, -⟩, hFL⟩ := hLm P W d hwd hpreL hbudL
      obtain ⟨hdL, -⟩ := eL'.det xLv
      subst dL'
      replace hkL : kL' ≤ κL *
          ((rd d bDownDrv 3 + 1) * (lemma41Nat (nextLvl (rd d bDownDrv 0)) + 1)) := hkL
      have hwL := eL'.wb_right
      have hEL := hEd.frame hX hFL bCore_notin_drvBands
      have hSL := hEL.setup
      have hSAL := hSL.2.2.2
      have hAL := hFL.2.2.2.2.2.2
      have hlL : dL.nreg 210000 = rd d bDownDrv 0 := h0L
      have hpL : dL.nmem (dL.nreg 230000 + 1) = topGrade P.n := hSL.2.1
      have hnextL := setup_next hSL hlpd
      have hpn := topGrade_le P.n
      have hSLW : dL.nreg 230000 + topGrade P.n + 4 + rd d bDownDrv 0 ≤ W := by omega
      have hlt := Cost.ceilBeta_add_eleven_lt h16
      have hnW := hEd.2.1
      obtain ⟨d₂, k₂', e₂L, -, hl₂', hr₂L, hr₂L', hm₂L, -, -, -⟩ :=
        lamNext_exec (P := P) dL hwL rfl hpL hlL hSLW (by rw [hnextL]; omega)
      rw [hnextL] at hl₂'
      obtain ⟨d₃, k₃', e₃L, -, -, -, hr₃L, hr₃L', hl₃', hm₃L, -, -, -⟩ :=
        guardS_exec (P := P) n₀ d₂ e₂L.wb_right hn₀W (by omega)
      obtain ⟨d₂', kq₂, kq₃, x₂, x₃, -⟩ : ∃ d₂' kq₂ kq₃, Exec P W lamNext dL d₂' kq₂ ∧
          Exec P W (guardS n₀) d₂' d' kq₃ ∧ True := by
        cases xN with
        | seq x₁ x₂ => exact ⟨_, _, _, x₁, x₂, trivial⟩
      obtain ⟨hd₂, -⟩ := e₂L.det x₂
      subst d₂'
      obtain ⟨hd₃, -⟩ := e₃L.det x₃
      subst d₃
      have hnx : d'.nreg 210000 = Alg.nextGrade (d.nreg 210000) := by
        rw [hl₃', hl₂']; rfl
      -- the invariant at the next test
      have hcore : d'.nreg (coreReg 1) = d.nreg (coreReg 1) :=
        hF''.1 (coreReg 1) (by rw [DrvR.coreReg_band 1 (by norm_num)]; exact bCore_notin_drvBands)
          (DrvR.coreReg_ne_alloc 1 (by norm_num))
      refine ⟨hf ▸ hI'', ?_, S', evs ++ evsL, ?_, ?_, fun evs'' hL'' => ?_⟩
      · rw [hcore]
        exact hTL P d.nmem d'.nmem _ _ T hEd.2.2.2.2.1 (fun a ha => hF''.2.2.1 a ha) hTd
      · exact hS'.transport
          (by rw [hr₃L' _ (by norm_num) (by norm_num), hr₂L' _ (by norm_num) (by norm_num)])
          (by rw [hr₃L' _ (by norm_num) (by norm_num), hr₂L' _ (by norm_num) (by norm_num)])
          (fun a _ _ => by rw [hm₃L, hm₂L])
      · simpa [Function.comp_def] using hdec.append hdecL
      · rw [hnx] at hL''
        have hstep := Alg.Levels.step h16 (by rw [hn]; exact hn₀n) hLR hL''
        simpa [List.append_assoc] using hcont _ hstep)
    eLp (l := []) ⟨hI₃, hT₃, _, [], hfam₃, List.Forall₂.nil, fun evs' hL => by
      show Alg.Levels _ _ _ _ _ _ _
      have hl3' : c₃.nreg 210000 = topGrade P.n := hl3
      rw [hn]; rw [hl3'] at hL; simpa using hL⟩
  -- the end of the loop: the base case takes no merge
  obtain ⟨-, -, -, -, hg₄, h15₄, -⟩ := hIe
  refine ⟨evs ++ [], hcont [] (.stop ?_), ?_⟩
  · rintro ⟨h16, hn'⟩
    rw [hn] at hn'
    rw [ite_eq_left hn'] at hg₄
    exact hte (by omega)
  · simpa [Function.comp_def] using hdec

end down

/-- **The log property of the down phase** (`DownGood` of `Main.lean`, with the table decoding
`TabD`): for the grade table `T` decoded at `coreReg 1` and the submap `Stop` of the top chain
decoded at `coreReg 2` on entry, the calls decode into the merges of a down run. -/
def DownGoodD (Step : Polygon → Alg.MergeEv → Prop) (TabD : TabDec) (n₀ : ℕ) :
    Polygon → ℕ → Config → Config → List Call → Prop := fun P _ c _ L =>
  ∀ T, TabD P c.nmem (c.nreg (coreReg 1)) T → ∀ Stop,
    NodeD P c.nmem (c.nreg (coreReg 2)) 0 (P.n - 1) Stop →
      ∃ evs, Alg.DownRun (Step P) (Qof P) T n₀ Stop evs ∧ LogDec P (L.map Call.io) evs

/-- **The down phase with its log** (`MeetsH`): the template `downS transS (levelT …) sBase n₀`
with the calls of `h` meets the contract of `DownPhaseSpecH (gradeCtx O)`, and its log is a down
run of the abstract model. -/
theorem down_meetsH {O : OracleIface} {h sH sRT sX sB sRd sBase : Stmt}
    {κTr κBs κH κR κX κB κo κc n₀ Cb : ℕ} {κRd : ℕ → ℕ} {Step : Polygon → Alg.MergeEv → Prop}
    {TabD : TabDec}
    (hNH : NoHook sH) (hNX : NoHook sX) (hNT : NoHook (DrvLT.tailS sB sRd)) (hNBase : NoHook sBase)
    (hκTr : DrvT.κT ≤ κTr)
    (hTm : Meets DrvT.transS drvBands
      (fun P W c => EnvD (gradeCtx O) P W c ∧
        ∃ C N, TopChain P C ∧ Robust (c.nreg ALLOC) c.nmem (fun m => NFAt m (c.nreg (coreReg 2)) N) ∧
          IsCanonicalNF (chainModel C) (Qof P) N (topGran P.n) 4)
      (fun P _ c' => InvAt lvCnt P c' (topGrade P.n))
      (fun P _ => κTr * (P.n + 1)))
    (hBm : Meets sBase drvBands
      (fun P W c => EnvD (gradeCtx O) P W c ∧
        ∃ lam, lam ≤ topGrade P.n ∧ (lam < 16 ∨ P.n < n₀) ∧ InvAt lvCnt P c lam)
      (fun P _ c' => ∃ N, Robust (c'.nreg ALLOC) c'.nmem (fun m => NFAt m (rd c' bDownDrv 6) N) ∧
        IsNF (interiorModel (Qof P)) (Qof P) N ∧
        N.F (interiorModel (Qof P)) (Qof P) = (interiorModel (Qof P)).Full)
      (fun P _ => κBs * (P.n + 1)))
    (hH : HostMeets sH κH) (hRH : RegMeetsH O (callsOf h) Step TabD sRT κR)
    (hTL : TabLocal O TabD) (hXm : ExtMeets sX κX)
    (hR1 : HostR1Spec) (hLM : LevelMathSpec)
    (hB : SortedMeets sB κB) (hRd : RoundMeetsL (gradeCtx O) (shCost κo) (cuCost κo) cutGran sRd κRd)
    (hκc : TailCost κo κc)
    (hn₀ : ∀ n, n₀ ≤ n → 2 ^ (Cost.ceilBeta (topGrade n) + 13) + 200 ≤ n)
    (hCb : ∀ l, lvCnt l ≤ Cb) :
    MeetsH (callsOf h) (downS DrvT.transS (levelT sH sRT sX sB sRd) sBase n₀) phaseBands
      (DownPreD (gradeCtx O)) DownPostD
      (fun P _ => downK κTr κBs Cb (levelK κH κR κX κc κB κRd) n₀ * (P.n + 1))
      (DownGoodD Step TabD n₀) := by
  have hR : RegMeets O (sRT.fill h) κR := hRH.toMeets
  have hD := down_meets (O := O) (κL := levelK κH κR κX κc κB κRd) hCb hTm
    (level_meets hH hR hXm hR1 hLM hB hRd.1 hκc hn₀) hBm
  intro P W c hw hpre hroom
  obtain ⟨c', k, ex, hk, hpost, hF⟩ := hD P W c hw hpre hroom
  have hfill : (downS DrvT.transS (levelT sH sRT sX sB sRd) sBase n₀).fill h =
      downS DrvT.transS (levelT sH (sRT.fill h) sX sB sRd) sBase n₀ := by
    rw [downS_fill, noHook_transS.fill_eq, levelT_fill h hNH hNX hNT, hNBase.fill_eq]
  rw [← hfill] at ex
  obtain ⟨L, eL⟩ := (exec_fill_iff (h := h)).1 ex
  exact ⟨c', k, L, eL, hk, hpost, hF,
    down_log hNH hNX hNT hNBase hκTr hTm hBm hH hR hXm hR1 hLM hB hRd hκc hn₀ hCb
      (fun c₁ lam T hX hT => regLog_of hRH hTL c₁ lam T hX hT) hTL hw hpre hroom eL⟩

end

end Chazelle.Refinement
