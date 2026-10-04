module

public import Chazelle.Refinement.DownLf
public import Chazelle.Core.DownPhaseDrvGMain
public import Chazelle.Refinement.Alg.Down

/-!
# Refinement of the down phase, part 6: the region procedure

* `lfLoop_execH`, `finCon_execH`: the leaf loop and the last connector, observed;
* `rgS_runH`: `DrvG.rgS_run` for the template `rgS sp hook`, with the log: for every grade table
  `T` decoded at the handle `r219205` and the host `H` at `r219200`, the log decodes into the
  merges of `Alg.RegionRun` (the accumulation along all the pieces of the host), whose submap is
  that of the output normal form `r219211` in the host chain;
* `RegMeetsH`, `regMeetsH`: the region contract (`DrvR.RegMeets`) with this log property
  (design `docs/hardening/refinement-down.md` §5.2).
-/

namespace Chazelle.Refinement

open Chazelle Chazelle.Core Chazelle.Machine
open Chazelle.Machine.Stmt Chazelle.Programs Chazelle.Core.BuildRam Chazelle.Core.DrvR
open Chazelle.Core.DrvG

@[expose] public section

/-- **The region contract with its log property** (`DrvR.RegMeets` and `Alg.RegionRun`). -/
def RegMeetsH (O : OracleIface) (R : Polygon → ℕ → Config → Config → ℕ → Prop)
    (Step : Polygon → Alg.MergeEv → Prop) (TabD : TabDec) (s : Stmt) (κ : ℕ) : Prop :=
  MeetsH R s drvBands
    (fun P W c => GoodEnv P ∧ hostWords P.n ≤ W ∧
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
        ∀ a ℓ, HostItem.run a ℓ ∈ H → ℓ ≤ 2 * c.nreg 219203)
    (fun P c c' =>
      (∀ q, bandOf q = bDownDrv → (q < 218000 ∨ 220000 ≤ q) → c'.nreg q = c.nreg q) ∧
      c.nreg ALLOC ≤ c'.nreg 219210 ∧ c.nreg ALLOC ≤ c'.nreg 219211 ∧
      c.nreg 219204 ≤ c'.nreg 219212 ∧ c'.nreg 219212 ≤ c.nreg 219204 + 128 ∧
      ModelDescWF P (c'.nreg ALLOC) c'.nmem (c'.nreg 219210) ∧
      ∀ (H : Host) (C : Chain), HostAt c.nmem (c.nreg 219200) H → C.P = H.poly (Qof P) →
        C.s = 0 → C.m + 1 = C.P.n →
        Robust (c'.nreg ALLOC) c'.nmem
          (fun m => m (c'.nreg 219210) = 0 ∧
            ChainDescAt m (c'.nreg 219210 + 1) (Qof P) H C ∧
            m (c'.nreg 219210 + 1) = c.nreg 219200) ∧
        ∃ N, NFWithin c'.nmem (c'.nreg 219211) (c'.nreg ALLOC) N ∧
          IsCanonicalNF (chainModel C) (Qof P) N (c'.nreg 219212) regCap)
    (fun _ c => κ * (lemma41Nat (c.nreg 219202) + 1))
    (fun P _ c c' L => ∀ T, TabD P c.nmem (c.nreg 219205) T →
      ∀ H, HostAt c.nmem (c.nreg 219200) H →
        ∃ evs SR, LogDec P (L.map Call.io) evs ∧
          Alg.RegionRun (Step P) (Qof P) T (c.nreg 219202) (c.nreg 219204) H evs SR ∧
          ∀ (N : NF) (C : Chain), NFAt c'.nmem (c'.nreg 219211) N → C.P = H.poly (Qof P) →
            C.s = 0 → C.m + 1 = C.P.n → N.F (chainModel C) (Qof P) = SR)

section exec

variable {O : OracleIface} {P : Polygon} {W : ℕ} {R : RData}

theorem piecesFrom_nil (NP pos : ℕ) :
    Alg.piecesFrom NP [] pos = if pos < NP - 1 then [.conn pos (NP - 1 - pos)] else [] := by
  simp [Alg.piecesFrom]

/-- **The leaf loop, observed** (`DrvG.lfLoop_exec`), with the log invariant `LogI`. -/
theorem lfLoop_execH {sp sM : Stmt} {κP κs : ℕ} {κ : ℕ → ℕ}
    {Step : Polygon → Alg.MergeEv → Prop} {TabD : TabDec} (hTL : TabLocal O TabD)
    (hsp : PcMeetsH O (callsOf sM) Step TabD sp κP) (hSt : StepOK sM (gradeCtx O) Step)
    (hM : L41.MergeMeets sM κ (L41.scF κs) (L41.scG κs) cutGran (gradeCtx O) OkModel)
    (hF : RFacts O P W R) {V : ℕ → ℕ} {Rb : ℕ} (e : Config)
    (hI : LInv P W R V (lfB (pcB κP (κ 130) κs (lemma41Nat R.μ))) Rb 0 e)
    (hL : LogI P Step TabD R 0 [] e) :
    ∃ e' k L, ExecH P W (callsOf sM P W) (lfLoop sp hook) e e' k L ∧
      LInv P W R V (lfB (pcB κP (κ 130) κs (lemma41Nat R.μ))) Rb (R.leaves P).length e' ∧
      k ≤ (lfB (pcB κP (κ 130) κs (lemma41Nat R.μ)) + 2) * (R.leaves P).length + 2 ∧
      Frame drvBands e e' k ∧ LogI P Step TabD R (R.leaves P).length L e' := by
  obtain ⟨e', k, L, ex, ⟨hI', hL'⟩, hk, fr⟩ := ExecH.forLoopF (P := P) (W := W)
    (R := callsOf sM P W) (ir := 219220) (nr := 219004) (B := drvBands)
    (fun j _ L c => LInv P W R V (lfB (pcB κP (κ 130) κs (lemma41Nat R.μ))) Rb j c ∧
      LogI P Step TabD R j L c)
    (lfB (pcB κP (κ 130) κs (lemma41Nat R.μ))) (R.leaves P).length
    (fun j t L c h => ⟨h.1.wb, h.1.r20, h.1.r04⟩)
    (fun j t L c hj ⟨h, hl⟩ => by
      obtain ⟨c', k, Lb, eb, hI', hk, hf, h21, hlog⟩ :=
        lfBody_execH hTL hsp hSt hM hF c hj h
      refine ⟨c', k, Lb, eb, ⟨hI', fun T hT => ?_⟩, hk, hf⟩
      obtain ⟨done, evs, st, hdec, hacc, hst, hpcs⟩ := hl T hT
      obtain ⟨evs', st', hdec', hacc', hst'⟩ := hlog T hT st hst
      have hdrop : (R.leaves P).drop j = (R.leaves P).getD j (0, 0, 0) :: (R.leaves P).drop (j + 1) := by
        rw [List.getD_eq_getElem _ _ hj]; exact List.drop_eq_getElem_cons hj
      refine ⟨done ++ leafPieces (c.nreg 219221) ((R.leaves P).getD j (0, 0, 0)), evs ++ evs', st',
        ?_, Alg.AccSteps.append hacc hacc', hst', ?_⟩
      · have h := LogDec.append hdec hdec'
        simpa [Function.comp_def] using h
      · rw [hpcs, hdrop, piecesFrom_cons, h21, List.append_assoc])
    ⟨hI, hL⟩ (Nat.zero_le _)
  exact ⟨e', k, L, ex, hI', by simpa using hk, fr, hL'⟩

set_option maxHeartbeats 4000000 in
/-- **The last connector, observed** (`DrvG.finCon_exec`). -/
theorem finCon_execH {sp sM : Stmt} {κP κs : ℕ} {κ : ℕ → ℕ}
    {Step : Polygon → Alg.MergeEv → Prop} {TabD : TabDec} (hTL : TabLocal O TabD)
    (hsp : PcMeetsH O (callsOf sM) Step TabD sp κP) (hSt : StepOK sM (gradeCtx O) Step)
    (hM : L41.MergeMeets sM κ (L41.scF κs) (L41.scG κs) cutGran (gradeCtx O) OkModel)
    (hF : RFacts O P W R) {V : ℕ → ℕ} {Lb : ℕ} (e : Config)
    (hI : LInv P W R V Lb (pcB κP (κ 130) κs (lemma41Nat R.μ) + 2) (R.leaves P).length e) :
    ∃ e' k L γ, ExecH P W (callsOf sM P W) (finCon sp hook) e e' k L ∧
      k ≤ pcB κP (κ 130) κs (lemma41Nat R.μ) + 6 ∧
      WordsBounded W e' ∧ REnv R e' ∧ AccOK P R e' (R.NP - 1) γ ∧ R.γ₀ ≤ γ ∧
      γ ≤ R.γ₀ + 2 * (R.leaves P).length ∧
      (∀ q, bandOf q = bDownDrv → (q < 218000 ∨ 220000 ≤ q) → e'.nreg q = e.nreg q) ∧
      Frame drvBands e e' k ∧
      ∀ T, TabD P R.m₁ R.g T → ∀ st, StAcc P R e (e.nreg 219221) st →
        ∃ evs st', LogDec P (L.map Call.io) evs ∧
          Alg.AccSteps (Step P) (Qof P) T R.H R.γ₀ st
            (Alg.piecesFrom R.NP [] (e.nreg 219221)) evs st' ∧
          StAcc P R e' (R.NP - 1) st' := by
  set pc := pcB κP (κ 130) κs (lemma41Nat R.μ) with hpc
  have E := hI.env
  have hw := hI.wb
  have hNP3 := hF.hNP3
  have hroom := hI.room
  obtain ⟨pos, γ, hpos, hgap, hst⟩ := hI.st
  rw [List.drop_length] at hgap
  obtain ⟨g1, g2⟩ := hgap
  by_cases hlt : pos < R.NP - 1
  · obtain ⟨e₂, k₂, ex₂, hk₂, w40, w41, w42, w43, m₂, f₂⟩ : ∃ e₂ k₂, Exec P W
        (block [.copyN 219240 219221, .subN 219241 219223 219221, .constN 219242 0,
          .constN 219243 0]) e e₂ k₂ ∧ k₂ = 4 ∧ e₂.nreg 219240 = pos ∧
        e₂.nreg 219241 = R.NP - 1 - pos ∧ e₂.nreg 219242 = 0 ∧ e₂.nreg 219243 = 0 ∧
        e₂.nmem = e.nmem ∧ FrameM (fun q => decide (219240 ≤ q ∧ q ≤ 219243)) e e₂ := by
      obtain ⟨e₂, k₂, ex₂, hk₂, w40, w41, w42, w43, m₂⟩ : ∃ e₂ k₂, Exec P W
          (block [.copyN 219240 219221, .subN 219241 219223 219221, .constN 219242 0,
            .constN 219243 0]) e e₂ k₂ ∧ k₂ = 4 ∧ e₂.nreg 219240 = pos ∧
          e₂.nreg 219241 = R.NP - 1 - pos ∧ e₂.nreg 219242 = 0 ∧ e₂.nreg 219243 = 0 ∧
          e₂.nmem = e.nmem := by
        exec_block
        all_goals try (config_simp; (try simp only [hpos, E.r223]); omega)
        refine ⟨rfl, ?_, ?_, ?_, ?_, rfl⟩ <;> config_simp <;> simp only [hpos, E.r223]
      exact ⟨e₂, k₂, ex₂, hk₂, w40, w41, w42, w43, m₂, exec_frameM ex₂ (by decide)⟩
    have fr₂ : Frame drvBands e e₂ k₂ := frame_band (fun q hq => by
      simp only [decide_eq_true_eq] at hq; simp only [bandOf, bDownDrv]; omega) f₂ m₂ k₂
    have hA₂ : e₂.nreg ALLOC = e.nreg ALLOC := f₂.1 ALLOC (by decide)
    have E₂ : REnv R e₂ := E.keep (fun q hq => f₂.1 q (by
      obtain ⟨-, -, -, -, b5⟩ := envRegs_band2 q hq
      simp only [decide_eq_false_iff_not]; omega)) (fun a _ => by rw [m₂]) (by omega)
    have u₂ : ∀ q, (q < 219240 ∨ 219243 < q) → e₂.nreg q = e.nreg q := fun q hq => f₂.1 q (by
      simp only [decide_eq_false_iff_not]; omega)
    have hacc : (e₂.nreg 219222 = 0 ∧ pos = 0 ∧ (if pos = 0 then R.γ₀ else γ) = R.γ₀) ∨
        (0 < pos ∧ AccOK P R e₂ pos (if pos = 0 then R.γ₀ else γ)) := by
      rcases hst with ⟨-, hp0, h22⟩ | ⟨-, hp0, A, -⟩
      · left; refine ⟨?_, hp0, by rw [ite_eq_left hp0]⟩
        rw [u₂ _ (by omega), h22]
      · right; refine ⟨hp0, ?_⟩
        rw [ite_eq_right (by omega)]
        exact A.keep fr₂ fun q hq => u₂ q (by omega)
    have hK60 := leaves_length_le hF
    have hγb : R.γ₀ ≤ (if pos = 0 then R.γ₀ else γ) ∧
        (if pos = 0 then R.γ₀ else γ) + 1 ≤ R.γ₀ + 2 * (R.leaves P).length + 1 := by
      rcases hst with ⟨-, hp0, -⟩ | ⟨hi0, hp0, -, h1, h2, -⟩
      · rw [ite_eq_left hp0]; omega
      · rw [ite_eq_right (by omega)]; omega
    obtain ⟨e₃, k₃, L₃, ex₃, hk₃, E₃, A₃, u₃, fr₃, hlog₃⟩ := pcS_execH (P := P) (W := W) hTL hsp hSt
      hM hF e₂ ex₂.wb_right E₂ w40 w41 w42 w43 hacc hγb.1 (by omega) (by omega) (by omega)
      (by omega) (fun h => absurd h (by norm_num)) (fun _ => by omega)
      (fun hp => by
        rcases hst with ⟨-, hp0, -⟩ | ⟨-, -, -, -, -, hj⟩
        · omega
        · exact hj)
      (by rw [hA₂]; omega)
    have xc₂ : ExecH P W (callsOf sM P W) (block [.copyN 219240 219221, .subN 219241 219223 219221,
        .constN 219242 0, .constN 219243 0]) e e₂ k₂ [] :=
      ExecH.ofExec_noHook (NoHook.of_hookFreeB (by decide)) ex₂
    refine ⟨e₃, k₂ + k₃ + 1, _, if pos = 0 then R.γ₀ else γ + 1, ExecH.ifLtN_true (by
      rw [hpos, E.r223]; exact hlt) (ExecH.seq xc₂ ex₃), by omega, ex₃.wb_right, E₃,
      by rw [show pos + (R.NP - 1 - pos) = R.NP - 1 by omega] at A₃; split_ifs at A₃ ⊢ <;> exact A₃,
      ?_, ?_, fun q hq hq' => by rw [u₃ q hq (by omega), u₂ q (by omega)], ?_,
      fun T hT st hst' => ?_⟩
    · split_ifs <;> omega
    · rcases hst with ⟨hi0, hp0, -⟩ | ⟨-, hp0, -, -, h2, -⟩
      · rw [ite_eq_left hp0]; omega
      · rw [ite_eq_right (by omega)]; omega
    · have := fr₂.trans fr₃
      rw [Finset.union_self] at this
      exact this.mono (le_refl _) (by omega)
    · rw [hpos] at hst' ⊢
      have hst₂ : StAcc P R e₂ pos st :=
        hst'.keep_eq (u₂ _ (by omega)) (u₂ _ (by omega)) (u₂ _ (by omega)) m₂
      obtain ⟨evs, st', hdec, hstep, hst₃⟩ := hlog₃ T hT st hst₂
      rw [show pos + (R.NP - 1 - pos) = R.NP - 1 by omega] at hst₃
      refine ⟨evs, st', by simpa [Function.comp_def] using hdec, ?_, hst₃⟩
      rw [piecesFrom_nil, ite_eq_left hlt]
      exact Alg.AccSteps.single (by simpa [pieceOf] using hstep)
  · have heq : pos = R.NP - 1 := by omega
    rcases hst with ⟨-, hp0, -⟩ | ⟨hi0, hp0, A, h1, h2, -⟩
    · omega
    refine ⟨e, 0 + 2, [], γ, ExecH.ifLtN_false (by rw [hpos, E.r223]; exact hlt) (.skip hw),
      by omega, hw, E, by rw [← heq]; exact A, h1, by omega, fun q _ _ => rfl, frame_refl _ _ _,
      fun T _ st hst' => ⟨[], st, List.Forall₂.nil, ?_, by rw [← heq, ← hpos]; exact hst'⟩⟩
    rw [piecesFrom_nil, ite_eq_right (by rw [hpos]; exact hlt)]
    exact Alg.AccSteps.nil _

theorem noHook_rgInit0 : NoHook rgInit0 := NoHook.of_hookFreeB (by decide)
theorem noHook_plS : NoHook plS := NoHook.of_hookFreeB (by decide)
theorem noHook_rgPad : NoHook rgPad := NoHook.of_hookFreeB (by decide)
theorem noHook_rgInit1 : NoHook rgInit1 := NoHook.of_hookFreeB (by decide)
theorem noHook_rgOut : NoHook rgOut := NoHook.of_hookFreeB (by decide)

set_option maxHeartbeats 16000000 in
/-- **The region procedure, one run, observed** (`DrvG.rgS_run` for the template `rgS sp hook`). -/
theorem rgS_runH {sp sM : Stmt} {κP κs : ℕ} {κ : ℕ → ℕ}
    {Step : Polygon → Alg.MergeEv → Prop} {TabD : TabDec} (hTL : TabLocal O TabD)
    (hsp : PcMeetsH O (callsOf sM) Step TabD sp κP) (hSt : StepOK sM (gradeCtx O) Step)
    (hM : L41.MergeMeets sM κ (L41.scF κs) (L41.scG κs) cutGran (gradeCtx O) OkModel)
    (c : Config) (hw : WordsBounded W c)
    (hPre : GoodEnv P ∧ hostWords P.n ≤ W ∧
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
        ∀ a ℓ, HostItem.run a ℓ ∈ H → ℓ ≤ 2 * c.nreg 219203)
    (hroom : c.nreg ALLOC + rgK κP (κ 130) κs * (lemma41Nat (c.nreg 219202) + 1) ≤ W) :
    ∃ c' k L, ExecH P W (callsOf sM P W) (rgS sp hook) c c' k L ∧
      k ≤ rgK κP (κ 130) κs * (lemma41Nat (c.nreg 219202) + 1) ∧
      ((∀ q, bandOf q = bDownDrv → (q < 218000 ∨ 220000 ≤ q) → c'.nreg q = c.nreg q) ∧
      c.nreg ALLOC ≤ c'.nreg 219210 ∧ c.nreg ALLOC ≤ c'.nreg 219211 ∧
      c.nreg 219204 ≤ c'.nreg 219212 ∧ c'.nreg 219212 ≤ c.nreg 219204 + 128 ∧
      ModelDescWF P (c'.nreg ALLOC) c'.nmem (c'.nreg 219210) ∧
      ∀ (H : Host) (C : Chain), HostAt c.nmem (c.nreg 219200) H → C.P = H.poly (Qof P) →
        C.s = 0 → C.m + 1 = C.P.n →
        Robust (c'.nreg ALLOC) c'.nmem
          (fun m => m (c'.nreg 219210) = 0 ∧
            ChainDescAt m (c'.nreg 219210 + 1) (Qof P) H C ∧
            m (c'.nreg 219210 + 1) = c.nreg 219200) ∧
        ∃ N, NFWithin c'.nmem (c'.nreg 219211) (c'.nreg ALLOC) N ∧
          IsCanonicalNF (chainModel C) (Qof P) N (c'.nreg 219212) regCap) ∧
      Frame drvBands c c' k ∧
      ∀ T, TabD P c.nmem (c.nreg 219205) T →
      ∀ H, HostAt c.nmem (c.nreg 219200) H →
        ∃ evs SR, LogDec P (L.map Call.io) evs ∧
          Alg.RegionRun (Step P) (Qof P) T (c.nreg 219202) (c.nreg 219204) H evs SR ∧
          ∀ (N : NF) (C : Chain), NFAt c'.nmem (c'.nreg 219211) N → C.P = H.poly (Qof P) →
            C.s = 0 → C.m + 1 = C.P.n → N.F (chainModel C) (Qof P) = SR := by
  obtain ⟨hG, hWn, hX0, hμ7, hμg0, hC, hg0, h128, hg1, hcap0, H, hHA0, hHB0, hHl, hwf, hreg,
    hsimp, hNP, hNP3, hruns⟩ := hPre
  have hAL : ALLOC = 9999 := rfl
  have hqn : (Qof P).n = P.n := shear_n _ _
  have hn3 : 3 ≤ P.n := hG.1.1
  have hhw : hostWords P.n = 256 * P.n + 16 := rfl
  set μ := c.nreg 219202 with hμ
  set L := lemma41Nat μ with hLdef
  set pc := pcB κP (κ 130) κs L with hpc
  have hrgK : 121 * pc + 5000 ≤ rgK κP (κ 130) κs * (L + 1) := by
    unfold rgK; rw [hpc]; unfold pcB
    have h1 : mcK (κ 130) κs * L ≤ mcK (κ 130) κs * (L + 1) := Nat.mul_le_mul_left _ (by omega)
    nlinarith
  have hHA0' : HostAt c.nmem (c.nreg 219200) H := hHA0.holds
  have hwfP : HostWF P.n H := hqn ▸ hwf
  have hK60 : (hostLeaves P.n (2 ^ μ) 0 H).length ≤ 60 := by
    have := hostLeaves_length_le (n := P.n) (C := 2 ^ μ) Nat.one_le_two_pow H 0
      (fun a ℓ hm => by have := hruns a ℓ hm; rw [hC] at this; exact this)
    omega
  have hptsW : (Host.pts P.n H).length + 2 * P.n + 1 ≤ W := by
    have := Host.pts_length_le hwfP
    have : H.length * P.n ≤ 20 * P.n := Nat.mul_le_mul_right _ hHl
    omega
  -- the planner's arguments
  obtain ⟨c₁, k₁, e₁, hk₁, a00, a02, m₁, f₁, rr₁⟩ := rgInit0_exec (P := P) c hw
  have hw₁ := e₁.wb_right
  have hA₁ : c₁.nreg ALLOC = c.nreg ALLOC := f₁.1 ALLOC (by decide)
  have g₁ : ∀ q, q ≠ 219000 → q ≠ 219002 → c₁.nreg q = c.nreg q := fun q h1 h2 => f₁.1 q (by
    simp only [decide_eq_false_iff_not]; omega)
  -- the leaf table
  obtain ⟨c₂, k₂, e₂, hk₂, hw₂, t03, t04, tA, tT, tlow, tK, tB, rr₂, rm₂, ro₂⟩ :=
    plS_exec (C := 2 ^ μ) Nat.one_le_two_pow hn3 c₁ hw₁ (H := H) a00 (by rw [a02, hC])
      (by rw [m₁]; exact hHA0') hwfP (by rw [hA₁]; omega)
      (by rw [hA₁]; have := hrgK; omega) hptsW
  set K := (hostLeaves P.n (2 ^ μ) 0 H).length with hK
  have t9 : c₂.nreg 9999 = c.nreg ALLOC + 3 * K := by have := tA; rw [hA₁] at this; exact this
  have g₂ : ∀ q, (q < 219001 ∨ 219029 < q) → q ≠ 9999 → c₂.nreg q = c₁.nreg q := fun q h1 h2 =>
    tB q (by simp only [Bpl, Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega)
  -- the padding
  obtain ⟨c₃, e₃, g₃, rr₃, m₃, rm₃, ro₃⟩ := rgPad_exec (P := P) c₂ hw₂ (by rw [t03, t9]; omega)
    (by omega)
  have hw₃ := e₃.wb_right
  have t9₃ : c₃.nreg 9999 = c.nreg ALLOC + 3 * K := by rw [g₃ _ (by decide) (by decide), t9]
  have hk₃ : 3 * (c₂.nreg 9999 - c₂.nreg 219003) + 4 = 9 * K + 4 := by rw [t03, t9]; omega
  have g₀₃ : ∀ q, (q < 219000 ∨ (219029 < q ∧ q ≠ 219250 ∧ q ≠ 219251)) → q ≠ 9999 →
      c₃.nreg q = c.nreg q := fun q h1 h2 => by
    rw [g₃ q (by omega) (by omega), g₂ q (by omega) h2, g₁ q (by omega) (by omega)]
  have hm₃ : ∀ a, a < c.nreg ALLOC → c₃.nmem a = c.nmem a := fun a ha => by
    rw [m₃, tlow a (by rw [hA₁]; exact ha), m₁]
  -- the constants and the loop state
  obtain ⟨c₄, k₄, e₄, hk₄, mg₄, b100, b101, b103, b104, b107, b230, b231, b220, b221, b222, b223,
      b224, b9, hm₄, f₄, rr₄⟩ := rgInit1_exec (P := P) c₃ hw₃ (HB := c.nreg 219200)
    (NP := c.nreg 219201) (T := c.nreg ALLOC) (Hl := H.length)
    (g₀₃ _ (by omega) (by decide)) (g₀₃ _ (by omega) (by decide)) (by rw [g₃ _ (by decide)
      (by decide), t03, hA₁])
    (by rw [hm₃ _ (by omega)]; exact hHA0'.1) (by rw [t9₃]; have := hrgK; omega)
  have hw₄ := e₄.wb_right
  have g₄ : ∀ q, Bi1 q = false → c₄.nreg q = c₃.nreg q := f₄.1
  have g₀₄ : ∀ q, (q < 219000 ∨ (219029 < q ∧ q < 219100) ∨ (219107 < q ∧ q < 219140) ∨
      (219146 < q ∧ q < 219220) ∨ (219231 < q ∧ q ≠ 219250 ∧ q ≠ 219251)) → q ≠ 9999 →
      c₄.nreg q = c.nreg q := fun q h1 h2 => by
    rw [g₄ q (by simp only [Bi1, Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega),
      g₀₃ q (by omega) h2]
  have hA₄ : c₄.nreg ALLOC = c.nreg ALLOC + 3 * K + 3 := by
    show c₄.nreg 9999 = _; rw [b9, t9₃]
  have hT₄ : c₄.nreg 219003 = c.nreg ALLOC := by
    rw [g₄ _ (by decide), g₃ _ (by decide) (by decide), t03, hA₁]
  have hK₄ : c₄.nreg 219004 = K := by
    rw [g₄ _ (by decide), g₃ _ (by decide) (by decide), t04]
  have hm₄' : ∀ a, a < c.nreg ALLOC → c₄.nmem a = c.nmem a := fun a ha => by
    rw [hm₄, hm₃ a ha]
  -- the data of the run
  let R : RData := ⟨H, c.nreg 219200, c.nreg 219201, μ, c.nreg 219204, c.nreg 219205, c₄.nmem,
    c₄.nreg ALLOC, c.nreg ALLOC⟩
  have hleaves : R.leaves P = hostLeaves P.n (2 ^ μ) 0 H := by
    show hostLeaves (Qof P).n (2 ^ μ) 0 H = _; rw [hqn]
  have hglt : c.nreg 219205 < c.nreg ALLOC := gradeRaw_handle_lt (O := O) hX0
  have hF : RFacts O P W R := by
    refine ⟨hG, hWn, (hHA0.transport hm₄').mono (by show c.nreg ALLOC ≤ c₄.nreg ALLOC; omega),
      by show c.nreg 219200 + 3 * H.length + 4 ≤ c₄.nreg ALLOC; omega, hHl, hwf, hreg, hsimp, hNP,
      hNP3,
      fun a ℓ hm => by have := hruns a ℓ hm; rw [hC] at this; exact this, hμ7,
      by show μ ≤ c₄.nmem (c.nreg 219205); rw [hm₄' _ hglt]; exact hμg0, hg0, h128, hg1,
      by show _ ≤ (gradeCtx O).cap P c₄.nmem (c.nreg 219205)
         rw [gradeCtx_capLocal O P c.nmem c₄.nmem _ _ hm₄' hX0]; exact hcap0,
      ((gradeCtx O).local_ P _ _ _ _ (fun a ha => (hm₄' a ha).symm) hX0 |> (gradeCtx O).mono P _ _ _
        _ (by show c.nreg ALLOC ≤ c₄.nreg ALLOC; omega)), ?_, ?_, ?_⟩
    · show ChordListAt c₄.nmem (c.nreg ALLOC) (R.leaves P)
      rw [hleaves, hm₄, m₃, ← hA₁]; exact tT
    · show c.nreg ALLOC + 3 * (R.leaves P).length ≤ c₄.nreg ALLOC
      rw [hleaves, hA₄]; omega
    · have := gradeCtx_cap_le (by omega) hX0
      show c.nreg 219204 + 129 ≤ W; omega
  have hRl : (R.leaves P).length = K := by rw [hleaves]
  have E₄ : REnv R c₄ := ⟨g₀₄ _ (by omega) (by decide), g₀₄ _ (by omega) (by decide),
    g₀₄ _ (by omega) (by decide), g₀₄ _ (by omega) (by decide), g₀₄ _ (by omega) (by decide),
    b230, b231, b223, hT₄, mg₄, b100, b101, b103, by rw [b104, g₀₃ _ (by omega) (by decide)],
    b107, fun a _ => rfl, le_refl _⟩
  have hgap : GapsLe 64 ((R.leaves P).drop 0) 0 (R.NP - 1) := by
    rw [List.drop_zero]
    have := hostLeaves_gaps (n := (Qof P).n) (C := 2 ^ μ) Nat.one_le_two_pow (by omega) hwf hHl
      (degCount_le_one hsimp) (by omega)
    show GapsLe 64 (hostLeaves (Qof P).n (2 ^ μ) 0 H) 0 (c.nreg 219201 - 1)
    rw [hNP]; exact this
  have hKL : K * lfB pc ≤ 60 * lfB pc := Nat.mul_le_mul_right _ hK60
  have I₄ : LInv P W R c.nreg (lfB (pcB κP (κ 130) κs (lemma41Nat R.μ)))
      (pcB κP (κ 130) κs (lemma41Nat R.μ) + 2) 0 c₄ := by
    refine ⟨hw₄, fun q hq hq' => g₀₄ q (by simp only [bandOf, bDownDrv] at hq; omega)
      (by simp only [bandOf, bDownDrv] at hq; omega), b220, by rw [hK₄, hRl], E₄,
      by rw [b224]; rfl, Nat.zero_le _, ?_, 0, R.γ₀, b221, hgap, Or.inl ⟨rfl, rfl, b222⟩⟩
    show c₄.nreg ALLOC + ((R.leaves P).length - 0) * lfB pc + (pc + 2) ≤ W
    rw [hRl, hA₄, Nat.sub_zero]
    rw [lfB_def] at hKL ⊢
    have := hrgK
    omega
  -- the leaf loop and the last connector
  have hL₄ : LogI P Step TabD R 0 [] c₄ := fun T _ => ⟨[], [], none, List.Forall₂.nil,
    Alg.AccSteps.nil _, by simp only [StAcc]; exact ⟨b222, b221⟩, by
      rw [b221, List.drop_zero, List.nil_append]
      show Alg.piecesFrom ((R.H.pts (Qof P).n).length) (R.leaves P) 0 = _
      rw [← hF.hNP]⟩
  obtain ⟨c₅, k₅, L₅, e₅, I₅, hk₅, fr₅, hL₅⟩ := lfLoop_execH hTL hsp hSt hM hF c₄ I₄ hL₄
  obtain ⟨c₆, k₆, L₆, γf, e₆, hk₆, hw₆, E₆, A₆, hγf, hγf', o₆, fr₆, hfin⟩ :=
    finCon_execH hTL hsp hSt hM hF c₅ I₅
  -- the outputs
  obtain ⟨c₇, k₇, e₇, hk₇, z10, z11, z12, m₇, f₇⟩ : ∃ c₇ k₇, Exec P W rgOut c₆ c₇ k₇ ∧ k₇ = 3 ∧
      c₇.nreg 219210 = c₆.nreg 219110 ∧ c₇.nreg 219211 = c₆.nreg 219111 ∧
      c₇.nreg 219212 = c₆.nreg 219113 ∧ c₇.nmem = c₆.nmem ∧
      FrameM (fun q => decide (219210 ≤ q ∧ q ≤ 219212)) c₆ c₇ := by
    obtain ⟨c₇, k₇, e₇, hk₇, z10, z11, z12, m₇⟩ : ∃ c₇ k₇, Exec P W rgOut c₆ c₇ k₇ ∧ k₇ = 3 ∧
        c₇.nreg 219210 = c₆.nreg 219110 ∧ c₇.nreg 219211 = c₆.nreg 219111 ∧
        c₇.nreg 219212 = c₆.nreg 219113 ∧ c₇.nmem = c₆.nmem := by
      have hw := hw₆
      unfold rgOut
      exec_block
      refine ⟨rfl, ?_, ?_, ?_, rfl⟩ <;> config_simp
    exact ⟨c₇, k₇, e₇, hk₇, z10, z11, z12, m₇, exec_frameM e₇ (by decide)⟩
  -- the frames
  have Fr₁ : Frame drvBands c c₁ k₁ := frame_band (fun q hq => by
    simp only [decide_eq_true_eq] at hq; simp only [bandOf, bDownDrv]; omega) f₁ m₁ k₁
  have Fr₂₃ : Frame drvBands c₁ c₃ (k₂ + (3 * (c₂.nreg 9999 - c₂.nreg 219003) + 4)) := by
    refine ⟨fun r hr hrA => ?_, fun r hr => by rw [rr₃, rr₂], fun a ha => ?_,
      fun a ha => by rw [rm₃, rm₂], by rw [ro₃, ro₂], ?_, ?_⟩
    · have hb : bandOf r ≠ bDownDrv := fun h => hr (h ▸ bDownDrv_mem_drvBands)
      simp only [bandOf, bDownDrv] at hb
      rw [g₃ r (by omega) (by omega), g₂ r (by omega) hrA]
    · rw [m₃, tlow a ha]
    · have hA1' : c₁.nreg 9999 = c.nreg 9999 := hA₁
      have t9' : c₃.nreg 9999 = c.nreg 9999 + 3 * K := t9₃
      show c₁.nreg 9999 ≤ c₃.nreg 9999; omega
    · have hA1' : c₁.nreg 9999 = c.nreg 9999 := hA₁
      have t9' : c₃.nreg 9999 = c.nreg 9999 + 3 * K := t9₃
      show c₃.nreg 9999 ≤ c₁.nreg 9999 + _; rw [hk₃]; omega
  have Fr₄ : Frame drvBands c₃ c₄ k₄ := by
    refine ⟨fun r hr hrA => g₄ r ?_, fun r hr => by rw [rr₄], fun a ha => by rw [hm₄],
      fun a ha => by rw [f₄.2.2.1], f₄.2.2.2, ?_, ?_⟩
    · have hb : bandOf r ≠ bDownDrv := fun h => hr (h ▸ bDownDrv_mem_drvBands)
      simp only [bandOf, bDownDrv] at hb
      simp only [Bi1, Bool.or_eq_false_iff, decide_eq_false_iff_not]
      refine ⟨⟨⟨by omega, by omega⟩, by omega⟩, ?_⟩
      intro h; exact hrA h
    · show c₃.nreg 9999 ≤ c₄.nreg 9999; rw [b9]; omega
    · show c₄.nreg 9999 ≤ c₃.nreg 9999 + k₄; rw [b9, hk₄]; omega
  have Fr₇ : Frame drvBands c₆ c₇ k₇ := frame_band (fun q hq => by
    simp only [decide_eq_true_eq] at hq; simp only [bandOf, bDownDrv]; omega) f₇ m₇ k₇
  have Fr := ((((Fr₁.trans Fr₂₃).trans Fr₄).trans fr₅).trans fr₆).trans Fr₇
  simp only [Finset.union_self] at Fr
  -- the cost
  have hk₅' : (lfB (pcB κP (κ 130) κs (lemma41Nat R.μ)) + 2) * (R.leaves P).length ≤
      (lfB pc + 2) * 60 := by rw [hRl]; exact Nat.mul_le_mul_left _ hK60
  have hcost : k₁ + (k₂ + ((3 * (c₂.nreg 9999 - c₂.nreg 219003) + 4) + (k₄ + (k₅ + (k₆ + k₇))))) ≤
      rgK κP (κ 130) κs * (L + 1) := by
    rw [hk₃]
    have e1 : pcB κP (κ 130) κs (lemma41Nat R.μ) = pc := rfl
    have e2 : lfB (pcB κP (κ 130) κs (lemma41Nat R.μ)) = 2 * pc + 30 := rfl
    rw [e2] at hk₅' hk₅
    rw [e1] at hk₆
    have := hrgK
    have := hHl
    omega
  have hA₇ : c₇.nreg ALLOC = c₆.nreg ALLOC := f₇.1 ALLOC (by decide)
  have hNPn : (H.poly (Qof P)).n = c.nreg 219201 := by rw [DownMath.host_poly_n, hNP]
  have x₁ : ExecH P W (callsOf sM P W) rgInit0 c c₁ k₁ [] := ExecH.ofExec_noHook noHook_rgInit0 e₁
  have x₂ : ExecH P W (callsOf sM P W) plS c₁ c₂ k₂ [] := ExecH.ofExec_noHook noHook_plS e₂
  have x₃ : ExecH P W (callsOf sM P W) rgPad c₂ c₃ _ [] := ExecH.ofExec_noHook noHook_rgPad e₃
  have x₄ : ExecH P W (callsOf sM P W) rgInit1 c₃ c₄ k₄ [] := ExecH.ofExec_noHook noHook_rgInit1 e₄
  have x₇ : ExecH P W (callsOf sM P W) rgOut c₆ c₇ k₇ [] := ExecH.ofExec_noHook noHook_rgOut e₇
  refine ⟨c₇, _, _, ExecH.seq x₁ (ExecH.seq x₂ (ExecH.seq x₃ (ExecH.seq x₄ (ExecH.seq e₅
      (ExecH.seq e₆ x₇))))), hcost,
    ⟨fun q hq hq' => ?_, ?_, ?_, ?_, ?_, ?_, fun H' C hH' hP hs hm => ?_⟩,
    Fr.mono (le_refl _) (by omega), fun T hT H' hH' => ?_⟩
  · rw [f₇.1 q (by simp only [bandOf, bDownDrv] at hq; simp only [decide_eq_false_iff_not]; omega),
      o₆ q hq hq']
    exact I₅.keep q hq hq'
  · rw [z10]; have := A₆.lo1; show c.nreg ALLOC ≤ _
    have : R.A₁ = c₄.nreg ALLOC := rfl
    omega
  · rw [z11]; have := A₆.lo2; show c.nreg ALLOC ≤ _
    have : R.A₁ = c₄.nreg ALLOC := rfl
    omega
  · rw [z12, A₆.r13]; exact hγf
  · rw [z12, A₆.r13]; have : (R.leaves P).length ≤ 60 := by rw [hRl]; exact hK60
    show γf ≤ R.γ₀ + 128; omega
  · -- the model descriptor
    have hC1 : 1 ≤ c.nreg 219201 - 1 := by omega
    let C : Chain := ⟨H.poly (Qof P), 0, c.nreg 219201 - 1, hC1, by rw [hNPn]; omega⟩
    obtain ⟨hdR, N, hN, hc⟩ := A₆.desc C rfl rfl rfl
    obtain ⟨d0, d1, d2⟩ := hdR.holds
    have hHA6 : HostAt c₆.nmem (c.nreg 219200) H := (E₆.hostAt hF).holds
    refine ⟨by rw [z10, hA₇]; exact A₆.dA, fun _ => ?_⟩
    rw [z10, hA₇, m₇]
    exact DrvR.chainWF_host hHA6 (by omega) hwfP
      (by have := E₆.alloc; have : R.A₁ = c₄.nreg ALLOC := rfl; omega) d2 d1
      (by have := A₆.dA; omega) (by show 0 < (H.poly (Qof P)).n; rw [hNPn]; omega)
  · -- the chain and its normal form
    have hHH : H' = H := NFLoc.hostAt_unique hH' hHA0'
    subst hHH
    have hmC : C.m = c.nreg 219201 - 1 := by rw [hP, hNPn] at hm; omega
    obtain ⟨hdR, N, hN, hc⟩ := A₆.desc C hP hs hmC
    rw [z10, z11, z12, hA₇, m₇, A₆.r13]
    exact ⟨Robust.imp hdR fun _ h => ⟨h.1, h.2.2, h.2.1⟩, N, hN, hc⟩
  · -- the log
    have hHH : H' = H := NFLoc.hostAt_unique hH' hHA0'
    subst hHH
    have hT₄ : TabD P R.m₁ R.g T :=
      hTL P c.nmem c₄.nmem (c.nreg 219205) (c.nreg ALLOC) T hX0 hm₄' hT
    obtain ⟨done, evs, st, hdec, hacc, hst, hpcs⟩ := hL₅ T hT₄
    obtain ⟨evf, st', hdecf, haccf, hstf⟩ := hfin T hT₄ st hst
    rw [List.drop_length] at hpcs
    rcases st' with _ | ⟨S, γS⟩
    · simp only [StAcc] at hstf; have := A₆.r22; omega
    simp only [StAcc] at hstf
    obtain ⟨-, -, hS⟩ := hstf
    refine ⟨evs ++ evf, S, ?_, ⟨γS, ?_⟩, fun N C hN hP hs hm => ?_⟩
    · have h := LogDec.append hdec hdecf
      simpa [Function.comp_def] using h
    · show Alg.AccSteps (Step P) (Qof P) T R.H R.γ₀ none (Alg.hostPieces (Qof P).n R.μ R.H) _ _
      rw [hpcs]
      exact Alg.AccSteps.append hacc haccf
    · have hmC : C.m = R.NP - 1 := by
        show C.m = c.nreg 219201 - 1
        rw [hP, hNPn] at hm; omega
      rw [z11, m₇] at hN
      exact hS N C hN hP hs hmC

end exec

end

end Chazelle.Refinement

namespace Chazelle.Refinement

open Chazelle Chazelle.Core Chazelle.Machine Chazelle.Core.DrvR Chazelle.Core.DrvG Chazelle.Core.DrvP

@[expose] public section

/-- **The region contract of the template `rgS (pieceS sL sB sBd sG) hook`** (`DrvG.regionSpec`
for the template): from the contracts of Lemma 4.1 (`L41MH`), brute force, build, granularity
enforcement (closed programs) and the merge `sM` (`MergeMeets`, its calls decoding into `Step`
events), the region procedure meets `RegMeetsH`. -/
theorem regMeetsH {O : OracleIface} {Step : Polygon → Alg.MergeEv → Prop} {TabD : TabDec}
    (hTL : TabLocal O TabD) {sL sB sBd sG sM : Stmt} {κL κB κBd κs : ℕ} {κG κ : ℕ → ℕ}
    (hLm : L41MH O (callsOf sM) Step TabD sL κL) (hBm : BruteM sB κB) (hBdm : BuildM sBd κBd)
    (hGm : GranMR sG κG) (hBh : NoHook sB) (hBdh : NoHook sBd) (hGh : NoHook sG)
    (hSt : StepOK sM (gradeCtx O) Step)
    (hM : L41.MergeMeets sM κ (L41.scF κs) (L41.scG κs) cutGran (gradeCtx O) OkModel) :
    RegMeetsH O (callsOf sM) Step TabD (rgS (pieceS sL sB sBd sG) hook)
      (rgK (DrvP.κP κL κB κBd κG) (κ 130) κs) := by
  intro P W c hw hPre hroom
  exact rgS_runH hTL (pieceS_meetsH hTL hLm hBm hBdm hGm hBh hBdh hGh) hSt hM c hw hPre hroom

end

end Chazelle.Refinement
