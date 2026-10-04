module

public import Chazelle.Refinement.DownMg
public import Chazelle.Refinement.Alg.DownPiece
public import Chazelle.Core.DownPhaseDrvPMain

/-!
# Refinement of the down phase, part 2: the normal form of a leaf (pieces, 1)

The procedure of a piece (`DrvP.pieceS sL sB sBd sG`) calls Lemma 4.1 (`sL`, the template
`L41.l41S hook`, `L41Main`) on a long leaf.  This file ports the leaf part of the piece:

* `L41MH`: the contract of the Lemma 4.1 template: `L41M` (`DrvP`) with the log property of
  `L41Main` (for every grade table `T` decoded at the handle, the log decodes into the merges of
  `Alg.L41Run` whose root is the output normal form); `TabD` is the decoding of the table,
  `TabLocal` its locality;
* `l41Call_execH`, `nf0_execH`: `DrvP.l41Call_exec`, `DrvP.nf0_exec` for the templates, with the
  log: the leaf's source submap (`Alg.LeafSrc`: brute force or Lemma 4.1) is the submap of the
  leaf's normal form `N₀`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace Chazelle.Refinement

open Chazelle Chazelle.Core Chazelle.Machine
open Chazelle.Machine.Stmt Chazelle.Programs Chazelle.Core.NFLoc Chazelle.Core.SignK
open Chazelle.Core.WalkKey Chazelle.Core.DrvP
open BuildRegions (famOf)

@[expose] public section

/-- The decoding of a grade table at a handle (`TableDec`, `L41Leaves`). -/
abbrev TabDec : Type := Polygon → (ℕ → ℕ) → ℕ → (ℕ → ℕ → Set (Set Point)) → Prop

/-- The table decoding only reads the memory below the allocator of the up-phase data. -/
def TabLocal (O : OracleIface) (TabD : TabDec) : Prop :=
  ∀ P m m' g A T, (gradeCtx O).holds P m g A → (∀ a, a < A → m' a = m a) → TabD P m g T →
    TabD P m' g T

/-- **The contract of the Lemma 4.1 template** (`L41M` with the log property of `L41Main`). -/
def L41MH (O : OracleIface) (R : Polygon → ℕ → Config → Config → ℕ → Prop)
    (Step : Polygon → Alg.MergeEv → Prop) (TabD : TabDec) (s : Stmt) (κ : ℕ) : Prop :=
  MeetsH R s l41Bands
    (fun P W c => GoodEnv P ∧ hostWords P.n ≤ W ∧
      (gradeCtx O).holds P c.nmem (rd c bL41 0) (c.nreg ALLOC) ∧
      rd c bL41 3 ≤ c.nmem (rd c bL41 0) ∧ lemma41Start ≤ rd c bL41 3 ∧
      rd c bL41 1 + rd c bL41 2 + 1 ≤ P.n ∧
      2 ^ (rd c bL41 3 - 1) < rd c bL41 2 ∧ rd c bL41 2 ≤ 2 ^ rd c bL41 3)
    (fun P c c' => ∃ C N, C.P = Qof P ∧ C.s = rd c bL41 1 ∧ C.m = rd c bL41 2 ∧
      Robust (c'.nreg ALLOC) c'.nmem (fun m => NFAt m (rd c' bL41 4) N) ∧
      IsCanonicalNF (chainModel C) (Qof P) N (gradeGran (rd c bL41 3)) 4)
    (fun _ c => κ * (lemma41Nat (rd c bL41 3) + 1))
    (fun P _ c c' L => ∀ T, TabD P c.nmem (rd c bL41 0) T →
      ∃ evs S, Alg.L41Run (Step P) (Qof P) T (rd c bL41 3) (rd c bL41 1) (rd c bL41 2) evs S ∧
        LogDec P (L.map Call.io) evs ∧
        NodeD P c'.nmem (rd c' bL41 4) (rd c bL41 1) (rd c bL41 2) S)

theorem noHook_clogS : NoHook clogS := NoHook.of_hookFreeB (by decide)

theorem noHook_bruteCall {sB : Stmt} (h : NoHook sB) : NoHook (bruteCall sB) :=
  .seq (NoHook.of_hookFreeB (by decide))
    (.seq (NoHook.of_hookFreeB (by decide)) (.seq h (NoHook.of_hookFreeB (by decide))))

theorem noHook_dropS : NoHook dropS := NoHook.of_hookFreeB (by decide)

theorem noHook_connS : NoHook connS := NoHook.of_hookFreeB (by decide)

section exec

variable {P : Polygon} {W : ℕ}

set_option maxHeartbeats 4000000 in
/-- **Lemma 4.1 on a long leaf, observed** (`DrvP.l41Call_exec`). -/
theorem l41Call_execH {O : OracleIface} {R : Polygon → ℕ → Config → Config → ℕ → Prop}
    {Step : Polygon → Alg.MergeEv → Prop} {TabD : TabDec} {sL : Stmt} {κL : ℕ}
    (hLm : L41MH O R Step TabD sL κL) (c : Config)
    (hw : WordsBounded W c) (hG : GoodEnv P) (hW : hostWords P.n ≤ W)
    (hgr : (gradeCtx O).holds P c.nmem (c.nreg 218008) (c.nreg ALLOC))
    (h21 : c.nreg 218021 = 1) (hm65 : 65 ≤ c.nreg 218002) {μ : ℕ}
    (hμm : c.nreg 218002 ≤ 2 ^ μ) (hμΛ : μ ≤ c.nmem (c.nreg 218008))
    (ham : c.nreg 218004 + c.nreg 218002 + 1 ≤ P.n)
    (hroom : c.nreg ALLOC + 4 * μ + 9 + κL * (lemma41Nat μ + 1) ≤ W) :
    ∃ c' k L, ExecH P W (R P W) (l41Call sL) c c' k L ∧ k ≤ 4 * μ + 9 + κL * (lemma41Nat μ + 1) ∧
      Frame DrvR.drvBands c c' k ∧
      (∀ r, bandOf r = 21 → r ≠ 218015 → r ≠ 218019 → r ≠ 218023 → c'.nreg r = c.nreg r) ∧
      ∃ CQ N₀ g, CQ.P = Qof P ∧ CQ.s = c.nreg 218004 ∧ CQ.m = c.nreg 218002 ∧
        Robust (c'.nreg ALLOC) c'.nmem (fun m => NFAt m (c'.nreg 218015) N₀) ∧
        IsCanonicalNF (chainModel CQ) (Qof P) N₀ (gradeGran g) 4 ∧ 1 ≤ g ∧ g ≤ μ ∧
        c.nreg 218002 ≤ 2 ^ g ∧ g = Nat.clog 2 (c.nreg 218002) ∧
        ∀ T, TabD P c.nmem (c.nreg 218008) T → ∃ evs,
          Alg.L41Run (Step P) (Qof P) T g (c.nreg 218004) (c.nreg 218002) evs
            (N₀.F (chainModel CQ) (Qof P)) ∧ LogDec P (L.map Call.io) evs := by
  have hWh := hW
  unfold hostWords at hWh
  obtain ⟨m, hm⟩ : ∃ m, c.nreg 218002 = m := ⟨_, rfl⟩
  rw [hm] at hm65 hμm ham ⊢
  set g := Nat.clog 2 m with hg
  have hg7 := seven_le_clog hm65
  have hgμ : g ≤ μ := Nat.clog_le_of_le_pow hμm
  have hmg : m ≤ 2 ^ g := Nat.le_pow_clog (by norm_num) m
  have hgm : 2 ^ (g - 1) < m := by
    have := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) (x := m) (by omega)
    rw [← hg] at this
    simpa [Nat.pred_eq_sub_one] using this
  -- the grade
  obtain ⟨c₁, k₁, e₁, hk₁, v19, r₁, m₁, rr₁, rm₁, o₁⟩ := clogS_exec (P := P) c hw hm (by omega)
    h21 (by omega)
  rw [← hg] at v19 hk₁
  have w₁ := e₁.wb_right
  -- the inputs
  obtain ⟨c₂, k₂, e₂, hk₂, v0, v1, v2, v3, r₂, m₂, rr₂, rm₂, o₂⟩ : ∃ c₂ k₂, Exec P W
      (block [.copyN 160000 218008, .copyN 160001 218004, .copyN 160002 218002,
        .copyN 160003 218019]) c₁ c₂ k₂ ∧ k₂ = 4 ∧
      c₂.nreg 160000 = c.nreg 218008 ∧ c₂.nreg 160001 = c.nreg 218004 ∧
      c₂.nreg 160002 = m ∧ c₂.nreg 160003 = g ∧
      (∀ r, (r < 160000 ∨ 160004 ≤ r) → c₂.nreg r = c₁.nreg r) ∧ c₂.nmem = c₁.nmem ∧
      c₂.rreg = c₁.rreg ∧ c₂.rmem = c₁.rmem ∧ c₂.output = c₁.output := by
    exec_block
    refine ⟨rfl, ?_, ?_, ?_, ?_, fun r hr => ?_, rfl, rfl, rfl, rfl⟩
    · config_simp; exact r₁ _ (by norm_num) (by norm_num)
    · config_simp; exact r₁ _ (by norm_num) (by norm_num)
    · config_simp; rw [r₁ _ (by norm_num) (by norm_num), hm]
    · config_simp; exact v19
    · simp only [Config.nreg_mk, upd]; split_ifs <;> first | rfl | omega
  have w₂ := e₂.wb_right
  have hA₂ : c₂.nreg ALLOC = c.nreg ALLOC := by
    rw [r₂ _ (by unfold ALLOC; omega), r₁ _ (by decide) (by decide)]
  have hm₂ : c₂.nmem = c.nmem := by rw [m₂, m₁]
  have hcost : κL * (lemma41Nat g + 1) ≤ κL * (lemma41Nat μ + 1) :=
    Nat.mul_le_mul_left _ (Nat.add_le_add_right (lemma41Nat_mono hgμ) 1)
  -- the call
  obtain ⟨c₃, k₃, L₃, e₃, hk₃, ⟨CQ, N₀, hCQ, hCs, hCm, hN₀, hcan⟩, F₃, hgood⟩ := hLm P W c₂ w₂
    ⟨hG, hW, by rw [rdL0, v0, hm₂, hA₂]; exact hgr, by rw [rdL0, rdL3, v0, v3, hm₂]; omega,
      by rw [rdL3, v3]; exact hg7, by rw [rdL1, rdL2, v1, v2]; exact ham,
      by rw [rdL2, rdL3, v2, v3]; exact hgm, by rw [rdL2, rdL3, v2, v3]; exact hmg⟩
    (by show c₂.nreg ALLOC + κL * (lemma41Nat (rd c₂ bL41 3) + 1) ≤ W
        rw [rdL3, v3, hA₂]; omega)
  replace hk₃ : k₃ ≤ κL * (lemma41Nat μ + 1) := hk₃.trans (by
    show κL * (lemma41Nat (rd c₂ bL41 3) + 1) ≤ _
    rw [rdL3, v3]; exact hcost)
  rw [rdL1, v1] at hCs
  rw [rdL2, v2] at hCm
  rw [rdL3, v3] at hcan
  rw [rdL4] at hN₀
  have w₃ := e₃.wb_right
  -- the output
  obtain ⟨c₄, k₄, e₄, hk₄, v15, r₄⟩ : ∃ c₄ k₄, Exec P W (block [.copyN 218015 160004]) c₃ c₄ k₄ ∧
      k₄ = 1 ∧ c₄.nreg 218015 = c₃.nreg 160004 ∧
      c₄ = { c₃ with nreg := upd c₃.nreg 218015 (c₃.nreg 160004) } := by
    exec_block
    exact ⟨rfl, by config_simp, rfl⟩
  have x₁ : ExecH P W (R P W) clogS c c₁ k₁ [] := ExecH.ofExec_noHook noHook_clogS e₁
  have x₂ : ExecH P W (R P W) (block [.copyN 160000 218008, .copyN 160001 218004,
      .copyN 160002 218002, .copyN 160003 218019]) c₁ c₂ k₂ [] :=
    ExecH.ofExec_noHook (NoHook.of_hookFreeB (by decide)) e₂
  have x₄ : ExecH P W (R P W) (block [.copyN 218015 160004]) c₃ c₄ k₄ [] :=
    ExecH.ofExec_noHook (NoHook.of_hookFreeB (by decide)) e₄
  have ex := ExecH.seq x₁ (ExecH.seq x₂ (ExecH.seq e₃ x₄))
  have G₁ : Frame DrvR.drvBands c c₂ (k₁ + k₂) := by
    refine ⟨fun r hr hra => ?_, fun r _ => by rw [rr₂, rr₁], fun a _ => by rw [hm₂],
      fun a _ => by rw [rm₂, rm₁], by rw [o₂, o₁], by rw [hA₂], by rw [hA₂]; omega⟩
    have h1 : r < 160000 ∨ 160004 ≤ r := by
      by_contra h; exact hr (by rw [DrvT.mem_drvBands]; unfold bandOf; omega)
    rw [r₂ r h1, r₁ r (fun h => hr (by rw [h]; decide)) (fun h => hr (by rw [h]; decide))]
  have G₂ : Frame DrvR.drvBands c₂ c₃ k₃ := F₃.mono l41_sub le_rfl
  have G₃ : Frame DrvR.drvBands c₃ c₄ k₄ := frame_of_wr e₄ (B := fun r => r == 218015)
    (by decide) (fun r hr => by simp only [beq_iff_eq] at hr; subst hr; decide) (by decide)
  refine ⟨c₄, _, _, ex, by omega, (G₁.trans (G₂.trans G₃)).mono (by simp) (by omega), ?_,
    CQ, N₀, g, hCQ, hCs, hCm, ?_, hcan, by omega, hgμ, hmg, rfl, fun T hT => ?_⟩
  · intro r hr h15 h19 h23
    rw [r₄]; simp only [upd, ite_eq_right h15]
    rw [F₃.1 r (by rw [hr]; exact band21_not_l41) (by unfold ALLOC bandOf at *; omega),
      r₂ r (by unfold bandOf at hr; omega), r₁ r h19 h23]
  · rw [r₄]; simp only [upd_same]
    have hA₄ : upd c₃.nreg 218015 (c₃.nreg 160004) ALLOC = c₃.nreg ALLOC := by simp [upd, ALLOC]
    rw [hA₄]
    exact hN₀
  · obtain ⟨evs, S, hrun, hdec, hnode⟩ := hgood T (by rw [rdL0, v0, hm₂]; exact hT)
    rw [rdL3, rdL1, rdL2, v3, v1, v2] at hrun
    rw [rdL1, rdL2, rdL4, v1, v2] at hnode
    have hS : N₀.F (chainModel CQ) (Qof P) = S := hnode N₀ hN₀.holds CQ hCQ hCs hCm
    refine ⟨evs, by rw [hS]; exact hrun, ?_⟩
    simpa [Function.comp_def] using hdec

set_option maxHeartbeats 4000000 in
/-- **The normal form of a leaf, observed** (`DrvP.nf0_exec`): brute force or Lemma 4.1; the
log decodes into the merges of the leaf's source (`Alg.LeafSrc`), whose submap is that of the
leaf's normal form `N₀`. -/
theorem nf0_execH {O : OracleIface} {R : Polygon → ℕ → Config → Config → ℕ → Prop}
    {Step : Polygon → Alg.MergeEv → Prop} {TabD : TabDec} {sL sB : Stmt} {κL κB : ℕ}
    (hLm : L41MH O R Step TabD sL κL) (hBm : BruteM sB κB) (hBh : NoHook sB) (c : Config)
    (hw : WordsBounded W c) (hG : GoodEnv P)
    (hW : hostWords P.n ≤ W)
    (hgr : (gradeCtx O).holds P c.nmem (c.nreg 218008) (c.nreg ALLOC))
    (h21 : c.nreg 218021 = 1) (h22 : c.nreg 218022 = 65) (hm1 : 1 ≤ c.nreg 218002)
    (hμm : c.nreg 218002 ≤ 2 ^ c.nreg 218005) (hμΛ : c.nreg 218005 ≤ c.nmem (c.nreg 218008))
    (ham : c.nreg 218004 + c.nreg 218002 + 1 ≤ P.n)
    (hγ : 2 * gradeGran (c.nreg 218005) ≤ c.nreg 218007)
    (CH : Chain) (hCHs : CH.P.Simple)
    (htwin : ∀ CQ : Chain, CQ.P = Qof P → CQ.s = c.nreg 218004 → CQ.m = c.nreg 218002 →
      BoxT.Twin CQ CH)
    (hroom : c.nreg ALLOC + κB * 274625 + 12 + 4 * c.nreg 218005 +
      κL * (lemma41Nat (c.nreg 218005) + 1) ≤ W) :
    ∃ c' k L, ExecH P W (R P W) (.ifLtN 218002 218022 (bruteCall sB) (l41Call sL)) c c' k L ∧
      k ≤ κB * 274625 + 12 + 4 * c.nreg 218005 + κL * (lemma41Nat (c.nreg 218005) + 1) ∧
      Frame DrvR.drvBands c c' k ∧
      (∀ r, bandOf r = 21 → r ≠ 218015 → r ≠ 218019 → r ≠ 218023 → c'.nreg r = c.nreg r) ∧
      ∃ N₀ : NF, Robust (c'.nreg ALLOC) c'.nmem (fun m => NFAt m (c'.nreg 218015) N₀) ∧
        ChordTriplesOK (chainModel CH) (Qof P) (BoxT.dropWalls (DrvT.triplesOf N₀)) ∧
        (chainModel CH).DegLe
          (famOf (chainModel CH) (Qof P) (BoxT.dropWalls (DrvT.triplesOf N₀))) 4 ∧
        (chainModel CH).Semigranular
          (famOf (chainModel CH) (Qof P) (BoxT.dropWalls (DrvT.triplesOf N₀))) (c.nreg 218007) ∧
        N₀.chords.length * (Nat.clog 2 N₀.chords.length + 1) ≤
          1950480 * (lemma41Nat (c.nreg 218005) + 1) ∧
        N₀.chords.length ≤ 108360 * (lemma41Nat (c.nreg 218005) + 1) ∧
        ∃ CQ : Chain, CQ.P = Qof P ∧ CQ.s = c.nreg 218004 ∧ CQ.m = c.nreg 218002 ∧
          IsNF (chainModel CQ) (Qof P) N₀ ∧
          ∀ T, TabD P c.nmem (c.nreg 218008) T → ∃ evs,
            Alg.LeafSrc (Step P) (Qof P) T (c.nreg 218004) (c.nreg 218002) evs
              (N₀.F (chainModel CQ) (Qof P)) ∧ LogDec P (L.map Call.io) evs := by
  obtain ⟨μ, hμ⟩ : ∃ μ, c.nreg 218005 = μ := ⟨_, rfl⟩
  rw [hμ] at hμm hμΛ hγ hroom ⊢
  have hQs : (Qof P).Simple := (shearInvariance (epsOf P) P).1 hG.1
  by_cases h64 : c.nreg 218002 < c.nreg 218022
  · rw [h22] at h64
    obtain ⟨c₁, k₁, e₁, hk₁, F₁, r₁, CQ, N₀, γ', hCQ, hCs, hCm, hN₀, hcan, hγ'⟩ :=
      bruteCall_exec hBm c hw hG hW h21 hm1 (by omega) ham (by omega)
    have hT := htwin CQ hCQ hCs hCm
    obtain ⟨hok, hdeg, hwt⟩ := leaf_list hG hCQ hT hCHs hcan
    have hK := k0_count (by rw [hCQ]; exact hQs) hcan
    rw [hCm] at hK
    have hK₀ : N₀.chords.length ≤ 108360 := by
      have : N₀.chords.length ≤ N₀.chords.length * (γ' + 1) := Nat.le_mul_of_pos_right _ (by omega)
      omega
    have hKc : N₀.chords.length * (Nat.clog 2 N₀.chords.length + 1) ≤ 1950480 := by
      have h1 := kcost_mono hK₀
      have h2 : Nat.clog 2 108360 ≤ 17 := Nat.clog_le_of_le_pow (by norm_num)
      have : 108360 * (Nat.clog 2 108360 + 1) ≤ 1950480 := by
        calc 108360 * (Nat.clog 2 108360 + 1) ≤ 108360 * 18 := Nat.mul_le_mul_left _ (by omega)
          _ = 1950480 := by norm_num
      omega
    have hγle : 2 * γ' ≤ c.nreg 218007 := by
      rcases hγ' with ⟨h1, rfl⟩ | ⟨h2, rfl⟩
      · have := gradeGran_ge_one μ; omega
      · have hμ1 : 1 ≤ μ := by
          by_contra h0
          have : μ = 0 := by omega
          rw [this] at hμm; simp at hμm; omega
        have := gradeGran_ge_two hμ1; omega
    have hγ'' : γ' = if c.nreg 218002 = 1 then 1 else 2 := by
      rcases hγ' with ⟨h1, rfl⟩ | ⟨h2, rfl⟩
      · rw [ite_eq_left h1]
      · rw [ite_eq_right (by omega)]
    have x₁ : ExecH P W (R P W) (bruteCall sB) c c₁ k₁ [] :=
      ExecH.ofExec_noHook (noHook_bruteCall hBh) e₁
    refine ⟨c₁, _, _, ExecH.ifLtN_true (by rw [h22]; exact h64) x₁, by omega,
      Frame.mono F₁ le_rfl (by omega), fun r hr a b d => r₁ r hr a, N₀, hN₀, hok, hdeg,
      semigranular_mono hwt hγle, ?_, ?_, CQ, hCQ, hCs, hCm, hcan.1, fun T _ => ⟨[], ?_, ?_⟩⟩
    · have : 1950480 ≤ 1950480 * (lemma41Nat μ + 1) := Nat.le_mul_of_pos_right _ (by omega)
      omega
    · have : 108360 ≤ 108360 * (lemma41Nat μ + 1) := Nat.le_mul_of_pos_right _ (by omega)
      omega
    · unfold Alg.LeafSrc
      rw [ite_eq_left h64]
      refine ⟨rfl, CQ, hCQ, hCs, hCm, ?_⟩
      rw [← hγ'']; exact ⟨hcan.1.1, hcan.2.1, hcan.2.2.1⟩
    · exact List.Forall₂.nil
  · rw [h22] at h64
    obtain ⟨c₁, k₁, L₁, e₁, hk₁, F₁, r₁, CQ, N₀, g, hCQ, hCs, hCm, hN₀, hcan, hg1, hgμ, hmg, hgc,
      hlog⟩ := l41Call_execH hLm c hw hG hW hgr h21 (by omega) hμm hμΛ ham (by omega)
    have hT := htwin CQ hCQ hCs hCm
    obtain ⟨hok, hdeg, hwt⟩ := leaf_list hG hCQ hT hCHs hcan
    have hK := k0_count (by rw [hCQ]; exact hQs) hcan
    rw [hCm] at hK
    have hK2 : N₀.chords.length * 2 ^ Cost.ceilBeta g ≤ 2520 * 2 ^ g := by
      have h1 : N₀.chords.length * 2 ^ Cost.ceilBeta g ≤ N₀.chords.length * (gradeGran g + 1) :=
        Nat.mul_le_mul_left _ (by have := gradeGran_ge g; omega)
      have h2 : 1 ≤ 2 ^ g := Nat.one_le_two_pow
      omega
    have hKc := kcost_le hg1 hK2
    have hmono := lemma41Nat_mono hgμ
    have hγle : 2 * gradeGran g ≤ c.nreg 218007 := (Nat.mul_le_mul_left 2 (gradeGran_mono hgμ)).trans hγ
    refine ⟨c₁, _, _, ExecH.ifLtN_false (by rw [h22]; exact h64) e₁, by omega,
      Frame.mono F₁ le_rfl (by omega), r₁, N₀, hN₀, hok, hdeg, semigranular_mono hwt hγle, ?_, ?_,
      CQ, hCQ, hCs, hCm, hcan.1, fun T hT => ?_⟩
    · have : 35280 * lemma41Nat g ≤ 1950480 * (lemma41Nat μ + 1) := by nlinarith
      omega
    · have h0 : N₀.chords.length ≤ N₀.chords.length * (Nat.clog 2 N₀.chords.length + 1) :=
        Nat.le_mul_of_pos_right _ (by omega)
      have : 35280 * lemma41Nat g ≤ 108360 * (lemma41Nat μ + 1) := by nlinarith
      omega
    · obtain ⟨evs, hrun, hdec⟩ := hlog T hT
      refine ⟨evs, ?_, by simpa [Function.comp_def] using hdec⟩
      unfold Alg.LeafSrc
      rw [ite_eq_right h64, ← hgc]
      exact hrun

/-- **The leaf part of a piece** (`DrvP.listS_exec`'s leaf branch facts): the chord list of a
leaf is the wall-filtered list of the leaf's normal form `N₀`. -/
def LeafLog (P : Polygon) (Step : Polygon → Alg.MergeEv → Prop) (TabD : TabDec) (c : Config)
    (L : List Call) (Lc : List (ℕ × ℕ × ℕ)) : Prop :=
  ∃ (N₀ : NF) (CQ : Chain), CQ.P = Qof P ∧ CQ.s = c.nreg 218004 ∧ CQ.m = c.nreg 218002 ∧
    IsNF (chainModel CQ) (Qof P) N₀ ∧ Lc = BoxT.dropWalls (DrvT.triplesOf N₀) ∧
    ∀ T, TabD P c.nmem (c.nreg 218008) T → ∃ evs,
      Alg.LeafSrc (Step P) (Qof P) T (c.nreg 218004) (c.nreg 218002) evs
        (N₀.F (chainModel CQ) (Qof P)) ∧ LogDec P (L.map Call.io) evs

set_option maxHeartbeats 4000000 in
/-- **The chord list of a piece, observed** (`DrvP.listS_exec`): a connector logs nothing and
has the empty list; a leaf logs the merges of its source (`LeafLog`). -/
theorem listS_execH {O : OracleIface} {R : Polygon → ℕ → Config → Config → ℕ → Prop}
    {Step : Polygon → Alg.MergeEv → Prop} {TabD : TabDec} {sL sB : Stmt} {κL κB : ℕ}
    (hLm : L41MH O R Step TabD sL κL) (hBm : BruteM sB κB) (hBh : NoHook sB)
    (c : Config) (hw : WordsBounded W c) (hG : GoodEnv P)
    (hW : hostWords P.n ≤ W)
    (hgr : (gradeCtx O).holds P c.nmem (c.nreg 218008) (c.nreg ALLOC))
    (h21 : c.nreg 218021 = 1) (h22 : c.nreg 218022 = 65)
    (hm1 : 1 ≤ c.nreg 218002) (hkind : c.nreg 218003 ≤ 1)
    (hleaf : c.nreg 218003 = 1 → c.nreg 218002 ≤ 2 ^ c.nreg 218005 ∧
      c.nreg 218005 ≤ c.nmem (c.nreg 218008) ∧ c.nreg 218004 + c.nreg 218002 + 1 ≤ P.n ∧
      2 * gradeGran (c.nreg 218005) ≤ c.nreg 218007)
    (hconn : c.nreg 218003 = 0 → c.nreg 218002 ≤ 64 ∧ 2 * c.nreg 218002 ≤ c.nreg 218007)
    (CH : Chain) (hCHs : CH.P.Simple) (hCm : CH.m = c.nreg 218002)
    (htwin : c.nreg 218003 = 1 → ∀ CQ : Chain, CQ.P = Qof P → CQ.s = c.nreg 218004 →
      CQ.m = c.nreg 218002 → BoxT.Twin CQ CH)
    (hroom : c.nreg ALLOC + κLst κL κB * (lemma41Nat (c.nreg 218005) + 1) ≤ W) :
    ∃ c' k Lg, ExecH P W (R P W) (listS sL sB) c c' k Lg ∧
      k ≤ κLst κL κB * (lemma41Nat (c.nreg 218005) + 1) ∧ Frame DrvR.drvBands c c' k ∧
      (∀ r, bandOf r = 21 → (r < 218015 ∨ 218024 ≤ r) → (r < 218070 ∨ 218081 ≤ r) →
        c'.nreg r = c.nreg r) ∧
      ∃ L : List (ℕ × ℕ × ℕ), ChordListAt c'.nmem (c'.nreg 218016) L ∧
        c'.nreg 218017 = L.length ∧ c'.nreg 218016 + 3 * L.length ≤ c'.nreg ALLOC ∧
        ChordTriplesOK (chainModel CH) (Qof P) L ∧
        (chainModel CH).DegLe (famOf (chainModel CH) (Qof P) L) 4 ∧
        (chainModel CH).Semigranular (famOf (chainModel CH) (Qof P) L) (c.nreg 218007) ∧
        L.length * (Nat.clog 2 L.length + 1) ≤ 1950480 * (lemma41Nat (c.nreg 218005) + 1) ∧
        (c.nreg 218003 = 0 → L = [] ∧ Lg = []) ∧
        (c.nreg 218003 = 1 → LeafLog P Step TabD c Lg L) := by
  obtain ⟨μ, hμ⟩ : ∃ μ, c.nreg 218005 = μ := ⟨_, rfl⟩
  rw [hμ] at hleaf hroom ⊢
  have hμl := le_lemma41Nat μ
  unfold listS
  by_cases hk : c.nreg 218003 < c.nreg 218021
  · -- a connector
    have hk0 : c.nreg 218003 = 0 := by omega
    obtain ⟨h64, h2m⟩ := hconn hk0
    obtain ⟨c₁, k₁, e₁, hk₁, v16, v17, r₁⟩ : ∃ c₁ k₁, Exec P W connS c c₁ k₁ ∧ k₁ = 2 ∧
        c₁.nreg 218016 = 0 ∧ c₁.nreg 218017 = 0 ∧
        (∀ r, r ≠ 218016 → r ≠ 218017 → c₁.nreg r = c.nreg r) := by
      unfold connS
      exec_block
      all_goals first | omega | skip
      refine ⟨rfl, by config_simp, by config_simp, fun r h1 h2 => ?_⟩
      simp only [Config.nreg_mk, upd, ite_eq_right h1, ite_eq_right h2]
    have x₁ : ExecH P W (R P W) connS c c₁ k₁ [] := ExecH.ofExec_noHook noHook_connS e₁
    have ex := ExecH.ifLtN_true (e := leafS sL sB) hk x₁
    obtain ⟨hok, hdeg, hwt⟩ := conn_list (P := P) hCHs (γ := c.nreg 218007) (by rw [hCm]; exact h2m)
    have G₁ : Frame DrvR.drvBands c c₁ k₁ := frame_of_wr e₁
      (B := fun r => decide (218016 ≤ r ∧ r < 218018))
      (by simp only [connS, wr, block, wrOK]; decide) (fun r hr => by
        simp only [decide_eq_true_eq] at hr; rw [DrvT.mem_drvBands]; unfold bandOf; omega)
      (by decide)
    refine ⟨c₁, _, _, ex, ?_, G₁.mono le_rfl (by omega), fun r _ h1 _ => r₁ r (by omega) (by omega),
      [], fun i hi => by simp at hi, by rw [v17]; rfl, by rw [v16]; simp, hok, hdeg, hwt,
      by simp, fun _ => ⟨rfl, rfl⟩, fun h => by omega⟩
    have := lst_cost κL κB μ (lemma41Nat μ + 1) (by omega)
    omega
  · -- a leaf
    have hk1 : c.nreg 218003 = 1 := by omega
    obtain ⟨hμm, hμΛ, ham, hγ⟩ := hleaf hk1
    have hroom' : c.nreg ALLOC + κB * 274625 + 12 + 4 * c.nreg 218005 +
        κL * (lemma41Nat (c.nreg 218005) + 1) ≤ W := by
      rw [hμ]
      have := lst_cost κL κB μ (lemma41Nat μ + 1) (by omega)
      omega
    obtain ⟨c₁, k₁, L₁, e₁, hk₁, F₁, r₁, N₀, hN₀, hok, hdeg, hwt, hKc, hK₀, CQ, hCQ, hCs, hCm',
      hNF, hlog⟩ := nf0_execH hLm hBm hBh c hw
      hG hW hgr h21 h22 hm1 (by rw [hμ]; exact hμm) (by rw [hμ]; exact hμΛ) ham
      (by rw [hμ]; exact hγ) CH hCHs (htwin hk1) hroom'
    rw [hμ] at hk₁ hKc hK₀
    have w₁ := e₁.wb_right
    have h21₁ : c₁.nreg 218021 = 1 := by
      rw [r₁ _ (by decide) (by decide) (by decide) (by decide)]; exact h21
    have hA₁ := F₁.2.2.2.2.2.2
    obtain ⟨c₂, k₂, e₂, hk₂, hk₂', v16, v17, v99, hCL, hlow, r₂, rr₂, rm₂, o₂⟩ :=
      dropS_exec (P := P) c₁ w₁ hN₀ h21₁ (by
        have := lst_cost κL κB μ (lemma41Nat μ + 1) (by omega)
        omega)
    set L := BoxT.dropWalls (DrvT.triplesOf N₀) with hL
    have hLK : L.length ≤ N₀.chords.length := by
      have := List.length_filter_le keepW (DrvT.triplesOf N₀)
      unfold DrvT.triplesOf at this; rw [List.length_map] at this
      rw [hL, dropWalls_eq]; exact this
    have G₂ : Frame DrvR.drvBands c₁ c₂ k₂ := by
      refine ⟨fun r hr hra => ?_, fun r _ => by rw [rr₂], hlow, fun a _ => by rw [rm₂], o₂,
        by rw [v99]; omega, by rw [v99]; omega⟩
      have hb : bandOf r ≠ 21 := fun h => hr (by rw [h]; decide)
      exact r₂ r (by unfold bandOf at hb; omega) (by unfold bandOf at hb; omega)
        (by unfold bandOf at hb; omega) hra
    have x₂ : ExecH P W (R P W) dropS c₁ c₂ k₂ [] := ExecH.ofExec_noHook noHook_dropS e₂
    have ex := ExecH.ifLtN_false (t := connS) hk (ExecH.seq e₁ x₂)
    refine ⟨c₂, _, _, ex, ?_, (F₁.trans G₂).mono (by simp) (by omega), ?_, L, ?_, ?_, ?_,
      hok, hdeg, hwt, (kcost_mono hLK).trans hKc, fun h => by omega,
      fun _ => ⟨N₀, CQ, hCQ, hCs, hCm', hNF, rfl, fun T hT => ?_⟩⟩
    · have := lst_cost κL κB μ (lemma41Nat μ + 1) (by omega)
      omega
    · intro r hr h1 h2
      rw [r₂ r (by omega) (by omega) h2 (by unfold ALLOC bandOf at *; omega),
        r₁ r hr (by omega) (by omega) (by omega)]
    · rw [v16]; exact hCL
    · rw [v17]
    · rw [v16, v99]
    · obtain ⟨evs, hsrc, hdec⟩ := hlog T hT
      exact ⟨evs, hsrc, by simpa [Function.comp_def] using hdec⟩

end exec

end

end Chazelle.Refinement
