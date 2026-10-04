module

public import Chazelle.Refinement.DownPcMain
public import Chazelle.Core.DownPhaseDrvGStep

/-!
# Refinement of the down phase, part 4: one piece of a region chain and its merge

`pcS_execH`: the template `DrvG.pcS sp hook` (the piece procedure `sp` meeting `PcMeetsH`, then
`pcFirst` for the first piece or the merge step `mgStep hook`): the statement of
`DrvG.pcS_exec`, and its log decodes into one step of the accumulation of the model
(`Alg.PieceStep`) from the accumulated state decoded at entry (`StAcc`) to the one decoded at
exit.

`StAcc P R d pos st`: the accumulated chain `⟨H.poly Q, 0, pos⟩` of the configuration `d`
decodes to the model state `st` (`none`: no piece yet; `some (S, γ)`: its normal form at
`r219111` has the submap `S`, and `r219113 = γ`).
-/

namespace Chazelle.Refinement

open Chazelle Chazelle.Core Chazelle.Machine
open Chazelle.Machine.Stmt Chazelle.Programs Chazelle.Core.BuildRam Chazelle.Core.DrvR
open Chazelle.Core.DrvG

@[expose] public section

/-- **The accumulated state of the region procedure, decoded**: `none` when no piece has been
computed (`r219222 = 0`, `pos = 0`); `some (S, γ)` when the accumulated chain
`⟨H.poly Q, 0, pos⟩` has granularity register `γ` and its normal form decodes to `S`. -/
def StAcc (P : Polygon) (R : RData) (d : Config) (pos : ℕ) :
    Option (Set (Set Point) × ℕ) → Prop
  | none => d.nreg 219222 = 0 ∧ pos = 0
  | some (S, γ) => d.nreg 219222 = 1 ∧ d.nreg 219113 = γ ∧
      ∀ (N : NF) (C : Chain), NFAt d.nmem (d.nreg 219111) N → C.P = R.H.poly (Qof P) →
        C.s = 0 → C.m = pos → N.F (chainModel C) (Qof P) = S

theorem pieceOf_s (kind s m a : ℕ) : (pieceOf kind s m a).s = s := by
  unfold pieceOf; split_ifs <;> rfl

theorem pieceOf_len (kind s m a : ℕ) : (pieceOf kind s m a).len = m := by
  unfold pieceOf; split_ifs <;> rfl

theorem noHook_pcArgs : NoHook pcArgs := NoHook.of_hookFreeB (by decide)
theorem noHook_pcFirst : NoHook pcFirst := NoHook.of_hookFreeB (by decide)

section exec

variable {O : OracleIface} {P : Polygon} {W : ℕ}

/-- **One call of the piece procedure, observed** (`DrvG.pcCall_exec`). -/
theorem pcCall_execH {R : Polygon → ℕ → Config → Config → ℕ → Prop}
    {Step : Polygon → Alg.MergeEv → Prop} {TabD : TabDec} {sp : Stmt} {κP : ℕ}
    (hsp : PcMeetsH O R Step TabD sp κP)
    (hG : GoodEnv P) (hWn : hostWords P.n ≤ W) (d : Config) (hw : WordsBounded W d)
    {H : Host} {HB s m kind a μ γ g : ℕ}
    (h00 : d.nreg 219200 = HB) (h40 : d.nreg 219240 = s) (h41 : d.nreg 219241 = m)
    (h42 : d.nreg 219242 = kind) (h43 : d.nreg 219243 = a) (h02 : d.nreg 219202 = μ)
    (h04 : d.nreg 219204 = γ) (h05 : d.nreg 219205 = g)
    (hX : (gradeCtx O).holds P d.nmem g (d.nreg ALLOC))
    (hH : Robust (d.nreg ALLOC) d.nmem (fun mm => HostAt mm HB H))
    (hHB : HB + 3 * H.length + 4 ≤ d.nreg ALLOC) (hHl : H.length ≤ 64)
    (hwf : HostWF (Qof P).n H) (hreg : HostRegular (Qof P).n H) (hsimp : (H.poly (Qof P)).Simple)
    (hsm : s + m + 1 ≤ (H.pts (Qof P).n).length) (hm1 : 1 ≤ m) (hk : kind ≤ 1)
    (hleaf : kind = 1 → m ≤ 2 ^ μ ∧ μ ≤ d.nmem g ∧ a + m + 1 ≤ (Qof P).n ∧
      2 * gradeGran μ ≤ γ ∧
      ∀ k, k ≤ m → (H.pts (Qof P).n).getD (s + k) (.vtx 0) = .vtx (a + k))
    (hcon : kind = 0 → m ≤ 64 ∧ 2 * m ≤ γ)
    (hroom : d.nreg ALLOC + κP * (lemma41Nat μ + 1) ≤ W) :
    ∃ d' k L, ExecH P W (R P W) (.seq pcArgs sp) d d' k L ∧ k ≤ 9 + κP * (lemma41Nat μ + 1) ∧
      (∀ q, bandOf q = bDownDrv → (q < 218000 ∨ 219000 ≤ q) → d'.nreg q = d.nreg q) ∧
      d.nreg ALLOC ≤ d'.nreg 218010 ∧ d.nreg ALLOC ≤ d'.nreg 218011 ∧
      ModelDescWF P (d'.nreg ALLOC) d'.nmem (d'.nreg 218010) ∧
      (∀ C : Chain, C.P = H.poly (Qof P) → C.s = s → C.m = m →
        Robust (d'.nreg ALLOC) d'.nmem
          (fun mm => mm (d'.nreg 218010) = 0 ∧
            ChainDescAt mm (d'.nreg 218010 + 1) (Qof P) H C ∧ mm (d'.nreg 218010 + 1) = HB) ∧
        ∃ N, NFWithin d'.nmem (d'.nreg 218011) (d'.nreg ALLOC) N ∧
          IsCanonicalNF (chainModel C) (Qof P) N γ 130) ∧
      Frame drvBands d d' k ∧
      ∀ T, TabD P d.nmem g T → ∃ evs Sp, LogDec P (L.map Call.io) evs ∧
        Alg.PieceRun (Step P) (Qof P) T H γ (pieceOf kind s m a) evs Sp ∧
        ∀ (N : NF) (C : Chain), NFAt d'.nmem (d'.nreg 218011) N → C.P = H.poly (Qof P) →
          C.s = s → C.m = m → N.F (chainModel C) (Qof P) = Sp := by
  have hW130 : 130 ≤ W := by have : hostWords P.n = 256 * P.n + 16 := rfl; have := hG.1.1; omega
  obtain ⟨d₁, k₁, e₁, hk₁, a0, a1, a2, a3, a4, a5, a6, a7, a8, m₁, f₁⟩ :=
    pcArgs_exec (P := P) d hw hW130
  have hA₁ : d₁.nreg ALLOC = d.nreg ALLOC := f₁.1 ALLOC (by decide)
  have fr₁ : Frame drvBands d d₁ k₁ := frame_band (fun q hq => by
    simp only [decide_eq_true_eq] at hq; simp only [bandOf, bDownDrv]; omega) f₁ m₁ k₁
  have hHA : HostAt d.nmem HB H := hH.holds
  obtain ⟨d', k₂, L₂, e₂, hk₂, ⟨q1, q2, q3, q4, q5⟩, fr₂, hgood⟩ :=
    hsp P W d₁ e₁.wb_right ⟨hG, hWn, by rw [a8, h05, m₁, hA₁]; exact hX,
    by rw [a6]; omega, by rw [a2, h41]; exact hm1, by rw [a3, h42]; exact hk, H,
    by rw [a0, h00, m₁, hA₁]; exact hH, by rw [a0, h00, hA₁]; exact hHB, hHl, hwf, hreg, hsimp,
    by rw [a1, a2, h40, h41]; exact hsm,
    fun h1 => by
      rw [a3, h42] at h1
      obtain ⟨b1, b2, b3, b4, b5⟩ := hleaf h1
      rw [a2, a5, a8, a4, a7, a1, h41, h02, h05, h43, h04, h40, m₁]
      exact ⟨b1, b2, b3, b4, b5⟩,
    fun h0 => by
      rw [a3, h42] at h0
      rw [a2, a7, h41, h04]; exact hcon h0⟩ (by beta_reduce; rw [a5, h02, hA₁]; exact hroom)
  beta_reduce at hk₂
  rw [a5, h02] at hk₂
  have x₁ : ExecH P W (R P W) pcArgs d d₁ k₁ [] := ExecH.ofExec_noHook noHook_pcArgs e₁
  refine ⟨d', k₁ + k₂, _, ExecH.seq x₁ e₂, by omega, fun q hq hq' => ?_, by rw [← hA₁]; exact q2,
    by rw [← hA₁]; exact q3, q4, fun C hP hs hm => ?_, by
      have := fr₁.trans fr₂; rwa [Finset.union_self] at this, fun T hT => ?_⟩
  · rw [q1 q hq hq', f₁.1 q (by simp only [decide_eq_false_iff_not]; omega)]
  · obtain ⟨r1, N, r2, r3⟩ := q5 H C (by rw [a0, h00, m₁]; exact hHA) hP (by rw [a1, h40]; exact hs)
      (by rw [a2, h41]; exact hm)
    rw [a7, a6, h04] at r3
    refine ⟨?_, N, r2, r3⟩
    rw [a0, h00] at r1; exact r1
  · obtain ⟨evs, Sp, hdec, hrun, hout⟩ := hgood T (by rw [a8, m₁, h05]; exact hT) H
      (by rw [a0, h00, m₁]; exact hHA)
    rw [a7, a3, a1, a2, a4, h04, h42, h40, h41, h43] at hrun
    rw [a1, a2, h40, h41] at hout
    exact ⟨evs, Sp, by simpa [Function.comp_def] using hdec, hrun, hout⟩

set_option maxHeartbeats 8000000 in
/-- **One piece, observed** (`DrvG.pcS_exec` for the template `pcS sp hook`): computed, then
merged into the accumulated chain (or becoming it); the log decodes into one step of the model's
accumulation (`Alg.PieceStep`). -/
theorem pcS_execH {sp sM : Stmt} {κP κs : ℕ} {κ : ℕ → ℕ}
    {Step : Polygon → Alg.MergeEv → Prop} {TabD : TabDec} (hTL : TabLocal O TabD)
    (hsp : PcMeetsH O (callsOf sM) Step TabD sp κP)
    (hSt : StepOK sM (gradeCtx O) Step)
    (hM : L41.MergeMeets sM κ (L41.scF κs) (L41.scG κs) cutGran (gradeCtx O) OkModel)
    {R : RData} (hF : RFacts O P W R) (d : Config) (hw : WordsBounded W d) (hE : REnv R d)
    {s m kind a γ : ℕ}
    (h40 : d.nreg 219240 = s) (h41 : d.nreg 219241 = m) (h42 : d.nreg 219242 = kind)
    (h43 : d.nreg 219243 = a)
    (hacc : (d.nreg 219222 = 0 ∧ s = 0 ∧ γ = R.γ₀) ∨ (0 < s ∧ AccOK P R d s γ))
    (hγ : R.γ₀ ≤ γ) (hγ' : γ ≤ R.γ₀ + 127)
    (hm1 : 1 ≤ m) (hsm : s + m + 1 ≤ R.NP) (hk : kind ≤ 1)
    (hleaf : kind = 1 → m ≤ 2 ^ R.μ ∧ a + m + 1 ≤ (Qof P).n ∧
      ∀ k, k ≤ m → (R.H.pts (Qof P).n).getD (s + k) (.vtx 0) = .vtx (a + k))
    (hcon : kind = 0 → m ≤ 64)
    (hjun : 0 < s → ∃ H₁ a' ℓ H₂ k, R.H = H₁ ++ HostItem.run a' ℓ :: H₂ ∧ 1 ≤ k ∧ k < ℓ ∧
      s = (H₁.pts (Qof P).n).length + k)
    (hroom : d.nreg ALLOC + pcB κP (κ 130) κs (lemma41Nat R.μ) ≤ W) :
    ∃ d' k L, ExecH P W (callsOf sM P W) (pcS sp hook) d d' k L ∧
      k ≤ pcB κP (κ 130) κs (lemma41Nat R.μ) ∧
      REnv R d' ∧ AccOK P R d' (s + m) (if s = 0 then R.γ₀ else γ + 1) ∧
      (∀ q, bandOf q = bDownDrv →
        (q < 218000 ∨ (219000 ≤ q ∧ q < 219110) ∨ (219139 < q ∧ q ≠ 219222)) →
        d'.nreg q = d.nreg q) ∧
      Frame drvBands d d' k ∧
      ∀ T, TabD P R.m₁ R.g T → ∀ st, StAcc P R d s st →
        ∃ evs st', LogDec P (L.map Call.io) evs ∧
          Alg.PieceStep (Step P) (Qof P) T R.H R.γ₀ st (pieceOf kind s m a) evs st' ∧
          StAcc P R d' (s + m) st' := by
  have hQn : (Qof P).n = P.n := shear_n _ _
  have hn3 : 3 ≤ P.n := hF.hG.1.1
  have hNPn : (R.H.poly (Qof P)).n = R.NP := by rw [DownMath.host_poly_n, hF.hNP]
  have hW1 : 1579 ≤ W := by unfold pcB at hroom; omega
  -- the piece
  obtain ⟨d₁, k₁, L₁, e₁, hk₁, q1, q2, q3, q4, q5, fr₁, hpc⟩ := pcCall_execH (P := P) hsp hF.hG
    hF.hWn d hw (H := R.H) hE.r200 h40 h41 h42 h43 hE.r202 hE.r204 hE.r205 (hE.holds hF)
    (hE.hostAt hF)
    (by have := hF.hHB; have := hE.alloc; omega) (by have := hF.hHl; omega) hF.hwf hF.hreg
    hF.hsimp (by rw [← hF.hNP]; exact hsm) hm1 hk
    (fun h1 => by
      obtain ⟨b1, b2, b3⟩ := hleaf h1
      exact ⟨b1, by rw [hE.grades hF]; exact hF.hμg, b2, hF.hg0, b3⟩)
    (fun h0 => ⟨hcon h0, by have := hcon h0; have := hF.h128; omega⟩)
    (by unfold pcB at hroom; omega)
  obtain ⟨d₀, k₀, k₀', L₀, L₀', e₀, e₀', rfl, rfl⟩ : ∃ d₀ k₀ k₀' L₀ L₀',
      ExecH P W (callsOf sM P W) pcArgs d d₀ k₀ L₀ ∧ ExecH P W (callsOf sM P W) sp d₀ d₁ k₀' L₀' ∧
      k₁ = k₀ + k₀' ∧ L₁ = L₀ ++ L₀'.map (Call.shift k₀) := by
    cases e₁ with
    | seq a b => exact ⟨_, _, _, _, _, a, b, rfl, rfl⟩
  have keep1 : ∀ q ∈ envRegs, d₁.nreg q = d.nreg q := by
    intro q hq
    obtain ⟨b1, b2, -, -⟩ := envRegs_band q hq
    exact q1 q b1 (by omega)
  have E₁ : REnv R d₁ := hE.keep keep1
    (fun a ha => fr₁.2.2.1 a (by have := hE.alloc; omega)) fr₁.2.2.2.2.2.1
  have hw₁ := e₀'.wb_right
  have r22 : d₁.nreg 219222 = d.nreg 219222 := q1 _ (by simp [bandOf, bDownDrv]) (by omega)
  have r41 : d₁.nreg 219241 = m := by rw [q1 _ (by simp [bandOf, bDownDrv]) (by omega), h41]
  -- the table, at the entry
  have hTd : ∀ T, TabD P R.m₁ R.g T → TabD P d.nmem R.g T := fun T hT =>
    hTL P R.m₁ d.nmem R.g R.A₁ T hF.hX hE.low hT
  rcases hacc with ⟨f0, hs0, hγ0⟩ | ⟨hs, A⟩
  · -- the first piece
    subst hs0 hγ0
    obtain ⟨d₂, k₂, e₂, hk₂, v10, v11, v12, v13, v22, m₂, g₂⟩ : ∃ d₂ k₂, Exec P W pcFirst d₁ d₂ k₂ ∧
        k₂ = 5 ∧ d₂.nreg 219110 = d₁.nreg 218010 ∧ d₂.nreg 219111 = d₁.nreg 218011 ∧
        d₂.nreg 219112 = m ∧ d₂.nreg 219113 = R.γ₀ ∧ d₂.nreg 219222 = 1 ∧ d₂.nmem = d₁.nmem ∧
        FrameM (fun q => decide (219110 ≤ q ∧ q ≤ 219113) || decide (q = 219222)) d₁ d₂ := by
      obtain ⟨d₂, k₂, e₂, hk₂, v10, v11, v12, v13, v22, m₂⟩ : ∃ d₂ k₂,
          Exec P W pcFirst d₁ d₂ k₂ ∧ k₂ = 5 ∧ d₂.nreg 219110 = d₁.nreg 218010 ∧
          d₂.nreg 219111 = d₁.nreg 218011 ∧ d₂.nreg 219112 = m ∧ d₂.nreg 219113 = R.γ₀ ∧
          d₂.nreg 219222 = 1 ∧ d₂.nmem = d₁.nmem := by
        unfold pcFirst
        exec_block
        · omega
        refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, rfl⟩ <;> config_simp
        · exact r41
        · exact E₁.r204
      exact ⟨d₂, k₂, e₂, hk₂, v10, v11, v12, v13, v22, m₂, exec_frameM e₂ (by decide)⟩
    have fr₂ : Frame drvBands d₁ d₂ k₂ := frame_band (fun q hq => by
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hq; simp only [bandOf, bDownDrv]; omega)
      g₂ m₂ k₂
    have hA₂ : d₂.nreg ALLOC = d₁.nreg ALLOC := fr₂.2.2.2.2.2.1.antisymm' (by
      have := fr₂.2.2.2.2.2.2; have := g₂.1 ALLOC (by decide); omega)
    have x₂ : ExecH P W (callsOf sM P W) pcFirst d₁ d₂ k₂ [] := ExecH.ofExec_noHook noHook_pcFirst e₂
    refine ⟨d₂, k₀ + (k₀' + (k₂ + 1)), _, ExecH.seq e₀ (ExecH.seq e₀' (ExecH.ifLtN_true (by
      rw [r22, f0, E₁.r230]; omega) x₂)), by unfold pcB; omega, E₁.keep (fun q hq => g₂.1 q (by
      obtain ⟨-, -, b3, b4⟩ := envRegs_band q hq
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega))
      (fun a ha => by rw [m₂]) (by omega), ?_, fun q hq hq' => ?_, ?_, fun T hT st hst => ?_⟩
    · simp only [↓reduceIte, Nat.zero_add]
      refine ⟨v22, v12, v13, by rw [v10, hA₂]; exact q4.1, by rw [v10]; have := hE.alloc; omega,
        by rw [v11]; have := hE.alloc; omega, fun C hP hs hm => ?_⟩
      obtain ⟨r1, N, r2, r3⟩ := q5 C hP hs hm
      rw [v10, v11, hA₂, m₂]
      exact ⟨Robust.imp r1 fun _ h => ⟨h.1, h.2.2, h.2.1⟩, N, r2, r3⟩
    · rw [g₂.1 q (by simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega)]
      exact q1 q hq (by omega)
    · have := fr₁.trans fr₂
      rw [Finset.union_self] at this
      exact this.mono (le_refl _) (by omega)
    · obtain ⟨evs, Sp, hdec, hrun, hout⟩ := hpc T (hTd T hT)
      have hst0 : st = none := by
        rcases st with _ | ⟨S, γ'⟩
        · rfl
        · simp only [StAcc] at hst; omega
      subst hst0
      refine ⟨evs, some (Sp, R.γ₀), by simpa [Function.comp_def] using hdec, Alg.PieceStep.first hrun, ?_⟩
      simp only [StAcc]
      refine ⟨v22, v13, fun N C hN hP hs hm => ?_⟩
      rw [v11, m₂] at hN
      exact hout N C hN hP hs (by rw [hm]; simp)
  · -- a later piece: the merge
    have r22' : d₁.nreg 219222 = 1 := by rw [r22, A.r22]
    obtain ⟨d₂, k₂, e₂, hk₂, v14, v15, v16, m₂, g₂⟩ : ∃ d₂ k₂, Exec P W
        (block [.copyN 219114 218010, .copyN 219115 218011, .copyN 219116 219241]) d₁ d₂ k₂ ∧
        k₂ = 3 ∧ d₂.nreg 219114 = d₁.nreg 218010 ∧ d₂.nreg 219115 = d₁.nreg 218011 ∧
        d₂.nreg 219116 = m ∧ d₂.nmem = d₁.nmem ∧
        FrameM (fun q => decide (219114 ≤ q ∧ q ≤ 219116)) d₁ d₂ := by
      obtain ⟨d₂, k₂, e₂, hk₂, v14, v15, v16, m₂⟩ : ∃ d₂ k₂, Exec P W
          (block [.copyN 219114 218010, .copyN 219115 218011, .copyN 219116 219241]) d₁ d₂ k₂ ∧
          k₂ = 3 ∧ d₂.nreg 219114 = d₁.nreg 218010 ∧ d₂.nreg 219115 = d₁.nreg 218011 ∧
          d₂.nreg 219116 = m ∧ d₂.nmem = d₁.nmem := by
        exec_block
        refine ⟨rfl, ?_, ?_, ?_, rfl⟩ <;> config_simp
        exact r41
      exact ⟨d₂, k₂, e₂, hk₂, v14, v15, v16, m₂, exec_frameM e₂ (by decide)⟩
    have fr₂ : Frame drvBands d₁ d₂ k₂ := frame_band (fun q hq => by
      simp only [decide_eq_true_eq] at hq; simp only [bandOf, bDownDrv]; omega) g₂ m₂ k₂
    have hA₂ : d₂.nreg ALLOC = d₁.nreg ALLOC := g₂.1 ALLOC (by decide)
    have E₂ : REnv R d₂ := E₁.keep (fun q hq => g₂.1 q (by
      obtain ⟨-, -, b3, -⟩ := envRegs_band q hq
      simp only [decide_eq_false_iff_not]; omega)) (fun a ha => by rw [m₂]) (by omega)
    have A₂ : AccOK P R d₂ s γ := (A.keep fr₁ fun q hq => q1 q (by
      rcases hq with h | h | h | h | h <;> subst h <;> simp [bandOf, bDownDrv])
      (by omega)).keep fr₂ fun q hq => g₂.1 q (by
        simp only [decide_eq_false_iff_not]; omega)
    have r111 : d₂.nreg 219111 = d.nreg 219111 := by
      rw [g₂.1 _ (by decide), q1 _ (by simp [bandOf, bDownDrv]) (by omega)]
    -- the two chains
    let C1 : Chain := ⟨R.H.poly (Qof P), 0, s, hs, by rw [hNPn]; omega⟩
    let C2 : Chain := ⟨R.H.poly (Qof P), s, m, hm1, by rw [hNPn]; omega⟩
    have hlen : C1.m + C2.m + 1 ≤ C1.P.n := by
      show s + m + 1 ≤ (R.H.poly (Qof P)).n; rw [hNPn]; exact hsm
    obtain ⟨hd1R, N1, hN1, hc1⟩ := A₂.desc C1 rfl rfl rfl
    obtain ⟨hd2R, N2, hN2, hc2⟩ := q5 C2 rfl rfl rfl
    -- the accumulated normal form at the entry
    obtain ⟨-, N1', hN1', -⟩ := A.desc C1 rfl rfl rfl
    have hN1d₂ : NFAt d₂.nmem (d₂.nreg 219111) N1' := by
      rw [r111]; exact ((hN1'.frame fr₁).frame fr₂).holds
    have hF11 : N1.F (chainModel C1) (Qof P) = N1'.F (chainModel C1) (Qof P) :=
      hN1.holds.F_eq hN1d₂ _ _
    -- the junction and the degree
    have hDH : DistinctHeights (Qof P) := (goodShear_epsOf hF.hG.2).2.1
    have hgen : SharedGeneric (L41.jOf C1 C2 hlen) := by
      obtain ⟨H₁, a', ℓ, H₂, k, eH, hk1, hkl, hsk⟩ := hjun hs
      refine DownMath.sharedGeneric_run (by rw [hQn]; omega) hDH (H₁ := H₁) (H₂ := H₂) (a := a')
        (ℓ := ℓ) (k := k) ?_ hk1 hkl ?_
      · show R.H.poly (Qof P) = _; rw [eH]
      · show (0 + s) % (R.H.poly (Qof P)).n = _
        rw [hNPn, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]; omega
    have hfd : (chainModel (L41.jOf C1 C2 hlen).whole).FullDegLe (Qof P) 130 := by
      have h1 := fullDegLe_host (C := (L41.jOf C1 C2 hlen).whole) (t := R.H.length) hF.hsimp
        (fun y => host_ncard_le (Qof P) hDH R.H y) (Qof P)
      exact fullDegLe_mono h1 (by have := hF.hHl; omega)
    -- the cost of the merge
    have hx := chords_le hF.hsimp hc1
    have hy := chords_le hF.hsimp hc2
    have hMb : s + m ≤ 20 * (2 * 2 ^ R.μ + 1) := by
      have h1 := pts_length_le_runs (Qof P).n (2 ^ R.μ) R.H hF.hruns
      have h2 : R.H.length * (2 * 2 ^ R.μ + 1) ≤ 20 * (2 * 2 ^ R.μ + 1) :=
        Nat.mul_le_mul_right _ hF.hHl
      have := hF.hNP
      omega
    have hmc := mcost_le (κ 130) κs (x := N1.chords.length) (y := N2.chords.length) hF.hμ7 hF.hg0
      hF.hg1 (show γ ≤ R.γ₀ + 128 by omega) hMb
      (by
        have h1 : N1.chords.length * (R.γ₀ + 1) ≤ N1.chords.length * (γ + 1) :=
          Nat.mul_le_mul_left _ (by omega)
        have h2 : 18480 * (2 * s + 1) ≤ 18480 * (2 * (s + m) + 1) := by omega
        exact h1.trans (hx.trans h2))
      (by
        have h2 : 18480 * (2 * m + 1) ≤ 18480 * (2 * (s + m) + 1) := by omega
        exact hy.trans h2)
    have hmc' : mgCostV κ (L41.scF κs) (L41.scG κs) cutGran 130 N1.chords.length
        N2.chords.length γ (s + m) ≤ mcK (κ 130) κs * lemma41Nat R.μ := hmc
    have hγW : R.γ₀ ≤ W := by have := hw.1 219204; rw [hE.r204] at this; exact this
    -- the merge step
    obtain ⟨d₃, k₃, L₃, e₃, hk₃, w10, w11, w12, w13, wA, wR, -, ⟨N, wN, wc⟩, wq, fr₃, ev, hevd,
        hevs, hevJ, hev1, hev2, hev0, hevγ, hevD, hevS⟩ :=
      mgStep_execH (P := P) (W := W) hSt hM (gradeCtx_capLocal O) hF.hG hF.hWn d₂ e₂.wb_right E₂.mg
        (H := R.H) (D := 130) (g := R.g) (γ := γ) (ma := s) (mp := m) (C1 := C1) (C2 := C2)
        (N1 := N1) (N2 := N2) (γ1 := γ) (γ2 := R.γ₀)
        E₂.r100 E₂.r101 E₂.r103 E₂.r104 E₂.r107 A₂.r12 A₂.r13 v16 (E₂.hostAt hF)
        (by have := hF.hHl; omega) (hQn ▸ hF.hwf) hF.hreg hF.hsimp
        (by have := hF.hHB; have := E₂.alloc; omega) (by rw [← hQn]; exact hF.hNP)
        (Robust.imp hd1R fun _ h => ⟨h.2.1, h.2.2⟩)
        (by rw [v14, hA₂, m₂]; exact Robust.imp hd2R fun _ h => ⟨h.2.2, h.2.1⟩)
        A₂.dA (by rw [v14, hA₂]; exact q4.1) rfl rfl rfl rfl hlen hN1
        (by rw [v15, hA₂, m₂]; exact hN2) hc1 hc2 (le_refl _) hγ hgen hfd (by norm_num)
        (E₂.holds hF) (by rw [E₂.cap hF]; have := hF.hcap; unfold fuseLoss; omega)
        (by have := hF.hγW; omega)
        (by
          have := fr₁.2.2.2.2.2.2
          rw [hA₂]; unfold pcB at hroom; omega)
    have x₂ : ExecH P W (callsOf sM P W)
        (block [.copyN 219114 218010, .copyN 219115 218011, .copyN 219116 219241]) d₁ d₂ k₂ [] :=
      ExecH.ofExec_noHook (NoHook.of_hookFreeB (by decide)) e₂
    refine ⟨d₃, k₀ + (k₀' + ((k₂ + k₃) + 2)), _, ExecH.seq e₀ (ExecH.seq e₀' (ExecH.ifLtN_false (by
      rw [r22', E₁.r230]; omega) (ExecH.seq x₂ e₃))), by have := hF.hHl; unfold pcB; omega,
      E₂.keep (fun q hq => wq q (envRegs_band q hq).1 (by
        obtain ⟨-, -, b3, -⟩ := envRegs_band q hq; omega)) (fun a ha => fr₃.2.2.1 a (by
          have := E₂.alloc; omega)) fr₃.2.2.2.2.2.1, ?_, fun q hq hq' => ?_, ?_,
      fun T hT st hst => ?_⟩
    · rw [ite_eq_right (by omega)]
      refine ⟨by rw [wq _ (by simp [bandOf, bDownDrv]) (by omega), A₂.r22], w12, w13,
        by rw [w10]; exact wA, by rw [w10]; have := E₂.alloc; omega,
        by have := E₂.alloc; omega, fun C hP hs' hm' => ?_⟩
      have hC : C = (L41.jOf C1 C2 hlen).whole := L41.chain_eq hP hs' hm'
      subst hC
      rw [w10]
      exact ⟨wR, N, wN, wc⟩
    · rw [wq q hq (by omega), g₂.1 q (by simp only [decide_eq_false_iff_not]; omega)]
      exact q1 q hq (by omega)
    · have := (fr₁.trans fr₂).trans (fr₃.mono mgBands_subset (le_refl _))
      rw [Finset.union_self, Finset.union_self] at this
      exact this.mono (le_refl _) (by omega)
    · -- the log: the piece, then the merge
      obtain ⟨evp, Sp, hdec, hrun, hout⟩ := hpc T (hTd T hT)
      rcases st with _ | ⟨S, γs⟩
      · simp only [StAcc] at hst; have := A.r22; omega
      simp only [StAcc] at hst
      obtain ⟨-, hγs, hS⟩ := hst
      have hγs' : γ = γs := by rw [← hγs, A.r13]
      subst hγs'
      have hS1 : ev.S₁ = S := by
        rw [hev1, hF11]
        exact hS N1' C1 hN1'.holds rfl rfl rfl
      have hS2 : ev.S₂ = Sp := by
        rw [hev2]
        refine hout N2 C2 hN2.holds rfl rfl rfl
      have hacc : Alg.IsAccMerge (Qof P) R.H S Sp (pieceOf kind s m a) ev.γ₀ ev := by
        refine ⟨by rw [hevJ]; rfl, by rw [hevJ]; rfl, by rw [hevJ, pieceOf_s]; rfl,
          by rw [hevJ, pieceOf_len]; rfl, hS1, hS2, rfl, by rw [hevγ, hev0], hevD⟩
      rw [hev0] at hacc
      refine ⟨evp ++ [ev], some (ev.S', γ + 1), ?_, Alg.PieceStep.merge ev hrun hacc hevs, ?_⟩
      · have h := LogDec.append hdec hevd
        simpa [Function.comp_def] using h
      simp only [StAcc]
      refine ⟨by rw [wq _ (by simp [bandOf, bDownDrv]) (by omega), A₂.r22], w13,
        fun N' C hN' hP hs' hm' => ?_⟩
      · have hC : C = (L41.jOf C1 C2 hlen).whole := L41.chain_eq hP hs' hm'
        subst hC
        exact hevS N' hN'

end exec

end

end Chazelle.Refinement
