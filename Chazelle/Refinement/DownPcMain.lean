module

public import Chazelle.Refinement.DownPcLeaf
public import Chazelle.Refinement.DownBox
public import Chazelle.Refinement.Alg.DownRegion
public import Chazelle.Refinement.GranR

/-!
# Refinement of the down phase, part 3: the procedure of a piece

`pieceS_meetsH`: the template `DrvP.pieceS sL sB sBd sG` (`sL` the Lemma 4.1 template meeting
`L41MH`, `sB`, `sBd`, `sG` closed programs meeting `BruteM`, `BuildM`, `GranMR`) meets `PcMeetsH`:
the contract `PcMeets` of a piece (`DrvG`) with the log property: for every grade table `T`
decoded at the handle and the host `H` at its handle, the log decodes into the merges of
`Alg.PieceRun` of the piece (`pieceOf`), whose submap is that of the output normal form
(register `218011`).  The proof is that of `DrvP.pieceSpec_of`, with `granS_exec'` (the
granularity enforcement contracts the box-transported family, `GranMR`, `Alg.Contracts`; the
granularity enforcement keeps a subfamily) and the box transport `famOf_dropWalls_sub_boxT`.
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

/-- The piece of the arguments `kind, s, m, a` (registers `218003, 218001, 218002, 218004`). -/
def pieceOf (kind s m a : ℕ) : Alg.Piece := if kind = 0 then .conn s m else .leaf s m a

/-- **The contract of a piece template**: `DrvG.PcMeets` with the log property. -/
def PcMeetsH (O : OracleIface) (R : Polygon → ℕ → Config → Config → ℕ → Prop)
    (Step : Polygon → Alg.MergeEv → Prop) (TabD : TabDec) (sp : Stmt) (κ : ℕ) : Prop :=
  MeetsH R sp DrvR.drvBands
    (fun P W c => GoodEnv P ∧ hostWords P.n ≤ W ∧
      (gradeCtx O).holds P c.nmem (c.nreg 218008) (c.nreg ALLOC) ∧
      4 ≤ c.nreg 218006 ∧ 1 ≤ c.nreg 218002 ∧ c.nreg 218003 ≤ 1 ∧
      ∃ H : Host, Robust (c.nreg ALLOC) c.nmem (fun m => HostAt m (c.nreg 218000) H) ∧
        c.nreg 218000 + 3 * H.length + 4 ≤ c.nreg ALLOC ∧
        H.length ≤ 64 ∧ HostWF (Qof P).n H ∧ HostRegular (Qof P).n H ∧
        (H.poly (Qof P)).Simple ∧
        c.nreg 218001 + c.nreg 218002 + 1 ≤ (H.pts (Qof P).n).length ∧
        (c.nreg 218003 = 1 →
          c.nreg 218002 ≤ 2 ^ c.nreg 218005 ∧ c.nreg 218005 ≤ c.nmem (c.nreg 218008) ∧
          c.nreg 218004 + c.nreg 218002 + 1 ≤ (Qof P).n ∧
          2 * gradeGran (c.nreg 218005) ≤ c.nreg 218007 ∧
          ∀ k, k ≤ c.nreg 218002 →
            (H.pts (Qof P).n).getD (c.nreg 218001 + k) (.vtx 0) = .vtx (c.nreg 218004 + k)) ∧
        (c.nreg 218003 = 0 → c.nreg 218002 ≤ 64 ∧ 2 * c.nreg 218002 ≤ c.nreg 218007))
    (fun P c c' =>
      (∀ q, bandOf q = bDownDrv → (q < 218000 ∨ 219000 ≤ q) → c'.nreg q = c.nreg q) ∧
      c.nreg ALLOC ≤ c'.nreg 218010 ∧ c.nreg ALLOC ≤ c'.nreg 218011 ∧
      ModelDescWF P (c'.nreg ALLOC) c'.nmem (c'.nreg 218010) ∧
      ∀ (H : Host) (C : Chain), HostAt c.nmem (c.nreg 218000) H → C.P = H.poly (Qof P) →
        C.s = c.nreg 218001 → C.m = c.nreg 218002 →
        Robust (c'.nreg ALLOC) c'.nmem
          (fun m => m (c'.nreg 218010) = 0 ∧
            ChainDescAt m (c'.nreg 218010 + 1) (Qof P) H C ∧
            m (c'.nreg 218010 + 1) = c.nreg 218000) ∧
        ∃ N, NFWithin c'.nmem (c'.nreg 218011) (c'.nreg ALLOC) N ∧
          IsCanonicalNF (chainModel C) (Qof P) N (c.nreg 218007) (c.nreg 218006))
    (fun _ c => κ * (lemma41Nat (c.nreg 218005) + 1))
    (fun P _ c c' L => ∀ T, TabD P c.nmem (c.nreg 218008) T →
      ∀ H, HostAt c.nmem (c.nreg 218000) H →
        ∃ evs Sp, LogDec P (L.map Call.io) evs ∧
          Alg.PieceRun (Step P) (Qof P) T H (c.nreg 218007)
            (pieceOf (c.nreg 218003) (c.nreg 218001) (c.nreg 218002) (c.nreg 218004)) evs Sp ∧
          ∀ (N : NF) (C : Chain), NFAt c'.nmem (c'.nreg 218011) N → C.P = H.poly (Qof P) →
            C.s = c.nreg 218001 → C.m = c.nreg 218002 → N.F (chainModel C) (Qof P) = Sp)

/-- **The strengthened contract of the granularity enforcement** (`GranularizeSpecR`'s body for
the program `s` and the constants `κ`): `GranM` whose postcondition also says that the output is
obtained from the input by contraction (`Alg.Contracts`, §3.3). -/
def GranMR (s : Stmt) (κ : ℕ → ℕ) : Prop :=
  Meets s granBands
    (fun P W c => GoodEnv P ∧ hostWords P.n ≤ W ∧ 1 ≤ rd c bGran 2 ∧
      ModelDescWF P (c.nreg ALLOC) c.nmem (rd c bGran 0) ∧
      ∃ M N, ModelDescAt c.nmem (rd c bGran 0) (Qof P) M ∧ GoodModel M ∧
        NFWithin c.nmem (rd c bGran 1) (c.nreg ALLOC) N ∧ IsNF M (Qof P) N ∧
        M.DegLe (N.F M (Qof P)) (rd c bGran 2) ∧
        M.Semigranular (N.F M (Qof P)) (rd c bGran 3))
    (fun P c c' => ∀ M N, ModelDescAt c.nmem (rd c bGran 0) (Qof P) M → NFAt c.nmem (rd c bGran 1) N →
      ∃ N', c.nreg ALLOC ≤ rd c' bGran 4 ∧ NFWithin c'.nmem (rd c' bGran 4) (c'.nreg ALLOC) N' ∧
        N'.F M (Qof P) ⊆ N.F M (Qof P) ∧
        IsCanonicalNF M (Qof P) N' (rd c bGran 3) (rd c bGran 2) ∧
        Alg.Contracts M (rd c bGran 3) (N.F M (Qof P)) (N'.F M (Qof P)))
    (fun _ c => κ (rd c bGran 2) *
      (c.nmem (rd c bGran 1) * (Nat.clog 2 (c.nmem (rd c bGran 1)) + 1) + 1))

theorem granularizeSpecR_iff : GranularizeSpecR ↔ ∃ s κ, GranMR s κ := Iff.rfl

section exec

variable {P : Polygon} {W : ℕ}

set_option maxHeartbeats 4000000 in
/-- **The granularity enforcement** (`DrvP.granS_exec`), keeping a subfamily. -/
theorem granS_exec' {sG : Stmt} {κG : ℕ → ℕ} (hGm : GranMR sG κG) (c : Config)
    (hw : WordsBounded W c) (hG : GoodEnv P) (hW : hostWords P.n ≤ W)
    (hD : ModelDescWF P (c.nreg ALLOC) c.nmem (c.nreg 218010)) {M : Model} {N : NF}
    (hM : ModelDescAt c.nmem (c.nreg 218010) (Qof P) M) (hGM : GoodModel M)
    (hN : NFWithin c.nmem (c.nreg 218018) (c.nreg ALLOC) N) (hNF : IsNF M (Qof P) N)
    (hdeg : M.DegLe (N.F M (Qof P)) 4) (hwt : M.Semigranular (N.F M (Qof P)) (c.nreg 218007))
    (hroom : c.nreg ALLOC + κG 4 * (N.chords.length * (Nat.clog 2 N.chords.length + 1) + 1) + 5
      ≤ W) :
    ∃ c' k, Exec P W (granS sG) c c' k ∧
      k ≤ κG 4 * (N.chords.length * (Nat.clog 2 N.chords.length + 1) + 1) + 5 ∧
      Frame DrvR.drvBands c c' k ∧
      (∀ r, bandOf r = 21 → r ≠ 218011 → c'.nreg r = c.nreg r) ∧
      ∃ N', c.nreg ALLOC ≤ c'.nreg 218011 ∧
        NFWithin c'.nmem (c'.nreg 218011) (c'.nreg ALLOC) N' ∧
        N'.F M (Qof P) ⊆ N.F M (Qof P) ∧
        IsCanonicalNF M (Qof P) N' (c.nreg 218007) 4 ∧
        Alg.Contracts M (c.nreg 218007) (N.F M (Qof P)) (N'.F M (Qof P)) := by
  have hW1 : 4 ≤ W := by unfold hostWords at hW; omega
  obtain ⟨c₁, k₁, e₁, hk₁, v0, v1, v2, v3, r₁⟩ : ∃ c₁ k₁, Exec P W
      (block [.copyN 90000 218010, .copyN 90001 218018, .constN 90002 4, .copyN 90003 218007])
      c c₁ k₁ ∧ k₁ = 4 ∧
      c₁.nreg 90000 = c.nreg 218010 ∧ c₁.nreg 90001 = c.nreg 218018 ∧ c₁.nreg 90002 = 4 ∧
      c₁.nreg 90003 = c.nreg 218007 ∧ (∀ r, (r < 90000 ∨ 90004 ≤ r) → c₁.nreg r = c.nreg r) := by
    exec_block
    all_goals first | omega | skip
    refine ⟨rfl, by config_simp, by config_simp, by config_simp, by config_simp, fun r hr => ?_⟩
    simp only [Config.nreg_mk, upd]; split_ifs <;> first | rfl | omega
  have w₁ := e₁.wb_right
  have G₁ : Frame DrvR.drvBands c c₁ k₁ := frame_copies e₁ (lo := 90000) (hi := 90004)
    (by decide) (fun r h1 h2 => by rw [DrvT.mem_drvBands]; unfold bandOf; omega)
    (by unfold ALLOC; omega)
  have hm₁ : c₁.nmem = c.nmem := (exec_frameB e₁ (B := fun r => decide (90000 ≤ r ∧ r < 90004))
    (by decide)).2.2.1
  have hA₁ : c₁.nreg ALLOC = c.nreg ALLOC := r₁ _ (by unfold ALLOC; omega)
  have hK : c₁.nmem (c₁.nreg 90001) = N.chords.length := by
    rw [hm₁, v1]; exact hN.nfAt.1
  obtain ⟨c₂, k₂, e₂, hk₂, hpost, F₂⟩ := hGm P W c₁ w₁
    ⟨hG, hW, by rw [rdG2, v2]; omega, by rw [rdG0, v0, hm₁, hA₁]; exact hD, M, N,
      by rw [rdG0, v0, hm₁]; exact hM, hGM, by rw [rdG1, v1, hm₁, hA₁]; exact hN, hNF,
      by rw [rdG2, v2]; exact hdeg, by rw [rdG3, v3]; exact hwt⟩
    (by show c₁.nreg ALLOC + κG (rd c₁ bGran 2) * (c₁.nmem (rd c₁ bGran 1) *
          (Nat.clog 2 (c₁.nmem (rd c₁ bGran 1)) + 1) + 1) ≤ W
        rw [rdG2, rdG1, v2, hK, hA₁]; omega)
  replace hk₂ : k₂ ≤ κG 4 * (N.chords.length * (Nat.clog 2 N.chords.length + 1) + 1) := by
    have : k₂ ≤ κG (rd c₁ bGran 2) * (c₁.nmem (rd c₁ bGran 1) *
        (Nat.clog 2 (c₁.nmem (rd c₁ bGran 1)) + 1) + 1) := hk₂
    rw [rdG2, rdG1, v2, hK] at this; exact this
  obtain ⟨N', hN1, hN2, hsub, hN3, hcon⟩ := hpost M N (by rw [rdG0, v0, hm₁]; exact hM)
    (by rw [rdG1, v1, hm₁]; exact hN.nfAt)
  rw [rdG4] at hN1 hN2
  rw [rdG3, rdG2, v3, v2] at hN3
  rw [rdG3, v3] at hcon
  have w₂ := e₂.wb_right
  obtain ⟨c₃, k₃, e₃, hk₃, v11, r₃⟩ : ∃ c₃ k₃, Exec P W (block [.copyN 218011 90004]) c₂ c₃ k₃ ∧
      k₃ = 1 ∧ c₃.nreg 218011 = c₂.nreg 90004 ∧
      c₃ = { c₂ with nreg := upd c₂.nreg 218011 (c₂.nreg 90004) } := by
    exec_block
    exact ⟨rfl, by config_simp, rfl⟩
  have G₂ : Frame DrvR.drvBands c₁ c₂ k₂ := F₂.mono gran_sub le_rfl
  have G₃ : Frame DrvR.drvBands c₂ c₃ k₃ := frame_of_wr e₃ (B := fun r => r == 218011)
    (by decide) (fun r hr => by simp only [beq_iff_eq] at hr; subst hr; decide) (by decide)
  have hA₃ : c₃.nreg ALLOC = c₂.nreg ALLOC := by rw [r₃]; simp [upd, ALLOC]
  refine ⟨c₃, _, .seq e₁ (.seq e₂ e₃), by omega,
    (G₁.trans (G₂.trans G₃)).mono (by simp) (by omega), fun r hr h11 => ?_, N', ?_, ?_, hsub, hN3, hcon⟩
  · rw [r₃]; simp only [upd, ite_eq_right h11]
    rw [F₂.1 r (by rw [hr]; exact band21_not_gran) (by unfold ALLOC bandOf at *; omega),
      r₁ r (by unfold bandOf at hr; omega)]
  · rw [v11, ← hA₁]; exact hN1
  · rw [v11, hA₃, r₃]; exact hN2

theorem noHook_frontS : NoHook frontS := NoHook.of_hookFreeB (by decide)

theorem noHook_buildS {sBd : Stmt} (h : NoHook sBd) : NoHook (buildS sBd) :=
  .seq (NoHook.of_hookFreeB (by decide)) (.seq h (NoHook.of_hookFreeB (by decide)))

theorem noHook_granS {sG : Stmt} (h : NoHook sG) : NoHook (granS sG) :=
  .seq (NoHook.of_hookFreeB (by decide)) (.seq h (NoHook.of_hookFreeB (by decide)))

end exec

set_option maxHeartbeats 16000000 in
/-- **The pieces of a region chain, observed** (`DrvP.pieceSpec_of` for the template). -/
theorem pieceS_meetsH {O : OracleIface} {R : Polygon → ℕ → Config → Config → ℕ → Prop}
    {Step : Polygon → Alg.MergeEv → Prop} {TabD : TabDec} (hTL : TabLocal O TabD)
    {sL sB sBd sG : Stmt} {κL κB κBd : ℕ} {κG : ℕ → ℕ}
    (hLm : L41MH O R Step TabD sL κL) (hBm : BruteM sB κB) (hBdm : BuildM sBd κBd)
    (hGm : GranMR sG κG) (hBh : NoHook sB) (hBdh : NoHook sBd) (hGh : NoHook sG) :
    PcMeetsH O R Step TabD (pieceS sL sB sBd sG) (κP κL κB κBd κG) := by
  classical
  intro P W c hw hpre hroom
  obtain ⟨hG, hW, hgr, hD4, hm1, hkind, H, hH, hHA, hl, hwf, hreg, hsimp, hsm, hleaf, hconn⟩ :=
    hpre
  obtain ⟨A, hA⟩ : ∃ A, c.nreg ALLOC = A := ⟨_, rfl⟩
  obtain ⟨μ, hμ⟩ : ∃ μ, c.nreg 218005 = μ := ⟨_, rfl⟩
  have hμX : μ + 1 ≤ lemma41Nat μ + 1 := by have := le_lemma41Nat μ; omega
  replace hroom : A + κP κL κB κBd κG * (lemma41Nat μ + 1) ≤ W := by
    rw [← hA, ← hμ]; exact hroom
  have hn : (Qof P).n = P.n := qof_n P
  have hNpts : (H.poly (Qof P)).n = (H.pts (Qof P).n).length := DownMath.host_poly_n _ _
  let CH : Chain := ⟨H.poly (Qof P), c.nreg 218001, c.nreg 218002, hm1, by rw [hNpts]; omega⟩
  have hCHP : CH.P = H.poly (Qof P) := rfl
  have hCHs : CH.s = c.nreg 218001 := rfl
  have hCHm : CH.m = c.nreg 218002 := rfl
  have hgh : c.nreg 218008 + 3 < A := by rw [← hA]; exact (ShootCut.grade_low hgr).1
  -- the leaf facts
  have hleaf' : ¬ c.nreg 218002 < 65 → c.nreg 218002 ≤ 2 ^ c.nreg 218005 ∧
      c.nreg 218005 ≤ c.nmem (c.nreg 218008) ∧ c.nreg 218004 + c.nreg 218002 + 1 ≤ (Qof P).n ∧
      ∀ k, k ≤ c.nreg 218002 →
        (H.pts (Qof P).n).getD (c.nreg 218001 + k) (.vtx 0) = .vtx (c.nreg 218004 + k) := by
    intro h65
    have hk1 : c.nreg 218003 = 1 := by
      by_contra hne
      have h0 : c.nreg 218003 = 0 := by omega
      have := (hconn h0).1; omega
    obtain ⟨a1, a2, a3, -, a5⟩ := hleaf hk1
    exact ⟨a1, a2, a3, a5⟩
  have hcost0 := piece_cost κL κB κBd (κG 4) μ (lemma41Nat μ + 1) 0 hμX (Nat.zero_le _)
  have hκP : κP κL κB κBd κG = 141204 + κLst κL κB + 1950481 * κBd + 1950481 * κG 4 + 9 := rfl
  rw [← hκP] at hcost0
  -- 1. the descriptor part
  obtain ⟨c₁, k₁, e₁, hk₁, F₁, d10, d99, gin₁, gout₁, v20, v21, v22, ml₁, d0, d1, d2, d3, d4,
    d5⟩ := frontS_exec c hw hG hW hgr hm1 hH hHA hl hwf hsm hleaf'
      (by rw [hA, hμ]; generalize κLst κL κB * (lemma41Nat μ + 1) = d at hcost0
          generalize κP κL κB κBd κG * (lemma41Nat μ + 1) = e at hcost0 hroom
          omega) CH hCHP hCHs hCHm
  rw [hA] at d10 d99 ml₁ d0 d1 d2 d3 d4 d5
  rw [hμ] at hk₁
  have w₁ := e₁.wb_right
  have i₁ : ∀ r, 218000 ≤ r → r < 218010 → c₁.nreg r = c.nreg r := gin₁
  -- 2. the chord list
  have hmem₁gh : c₁.nmem (c.nreg 218008) = c.nmem (c.nreg 218008) := ml₁ _ (by omega)
  have htw : c₁.nreg 218003 = 1 → ∀ CQ : Chain, CQ.P = Qof P → CQ.s = c₁.nreg 218004 →
      CQ.m = c₁.nreg 218002 → BoxT.Twin CQ CH := fun hk CQ hQ hs hm => by
    rw [i₁ _ (by norm_num) (by norm_num)] at hk hs hm
    obtain ⟨-, -, a3, -, a5⟩ := hleaf hk
    rw [hn] at a3
    refine twin_leaf hQ hs (by rw [hm, hCHm]) hCHP (by rw [hCHs, hCHm, ← hn]; omega)
      (by rw [hCHm]; omega) (fun k hk' => ?_)
    rw [hCHs]; unfold pt; rw [← hn]; exact a5 k (by rw [hCHm] at hk'; exact hk')
  obtain ⟨c₂, k₂, Lg, e₂, hk₂, F₂, gin₂, L, hCL, hK, hB, hok, hdeg, hwt, hKc, hlc, hll⟩ :=
    listS_execH hLm hBm hBh c₁ w₁ hG hW
      (by rw [i₁ _ (by norm_num) (by norm_num), d99]
          exact gradeCtx_frame (by rw [← hA]; exact hgr) (fun a ha => ml₁ a ha) (by omega))
      v21 v22 (by rw [i₁ _ (by norm_num) (by norm_num)]; exact hm1)
      (by rw [i₁ _ (by norm_num) (by norm_num)]; exact hkind)
      (fun hk => by
        simp only [i₁ _ (by norm_num : 218000 ≤ 218003) (by norm_num : 218003 < 218010),
          i₁ _ (by norm_num : 218000 ≤ 218002) (by norm_num : 218002 < 218010),
          i₁ _ (by norm_num : 218000 ≤ 218004) (by norm_num : 218004 < 218010),
          i₁ _ (by norm_num : 218000 ≤ 218005) (by norm_num : 218005 < 218010),
          i₁ _ (by norm_num : 218000 ≤ 218007) (by norm_num : 218007 < 218010),
          i₁ _ (by norm_num : 218000 ≤ 218008) (by norm_num : 218008 < 218010), hmem₁gh] at hk ⊢
        obtain ⟨a1, a2, a3, a4, -⟩ := hleaf hk
        exact ⟨a1, a2, by rw [hn] at a3; exact a3, a4⟩)
      (fun hk => by
        rw [i₁ _ (by norm_num) (by norm_num)] at hk
        rw [i₁ _ (by norm_num) (by norm_num), i₁ _ (by norm_num) (by norm_num)]
        exact hconn hk)
      CH hsimp (by rw [hCHm, i₁ _ (by norm_num) (by norm_num)]) htw
      (by rw [d99, i₁ _ (by norm_num) (by norm_num), hμ]
          generalize κLst κL κB * (lemma41Nat μ + 1) = d at hcost0 ⊢
          generalize κP κL κB κBd κG * (lemma41Nat μ + 1) = e at hcost0 hroom
          omega)
  rw [i₁ _ (by norm_num) (by norm_num), hμ] at hk₂ hKc
  rw [i₁ _ (by norm_num) (by norm_num)] at hwt
  have w₂ := e₂.wb_right
  -- the descriptor, robustly
  have hwf' : HostWF P.n H := by rw [← hn]; exact hwf
  have hR₁ : Robust (c₁.nreg ALLOC) c₁.nmem (fun m => m A = 0 ∧
      ChainDescAt m (A + 1) (Qof P) H CH ∧ m (A + 1) = c.nreg 218000) := by
    rw [d99]
    exact desc_robust (by rw [← hA]; exact hH) (fun a ha => ml₁ a ha) le_rfl hCHP d0 d1 d2 d3 d4 d5
  have hs_lt : CH.s < CH.P.n := by rw [hCHs, hCHP, hNpts]; omega
  have hA₂ : A + 6 ≤ c₂.nreg ALLOC := by rw [← d99]; exact F₂.2.2.2.2.2.1
  have hR₂ := hR₁.frame F₂
  have r10₂ : c₂.nreg 218010 = A := by
    rw [gin₂ _ (by decide) (by omega) (by omega), d10]
  have hcost := piece_cost κL κB κBd (κG 4) μ (lemma41Nat μ + 1)
    (L.length * (Nat.clog 2 L.length + 1)) hμX hKc
  rw [← hκP] at hcost
  have hk₂A : c₂.nreg ALLOC ≤ A + 6 + k₂ := by rw [← d99]; exact F₂.2.2.2.2.2.2
  -- 3. the build
  obtain ⟨c₃, k₃, e₃, hk₃, F₃, gin₃, N₁, hN1, hN2, hN3, hN4⟩ := buildS_exec hBdm c₂ w₂ hG hW
    (by rw [r10₂]; exact desc_wf hR₂.holds hA₂ (by omega) hl hwf' hs_lt)
    (by rw [r10₂]; exact modelDescAt_of hR₂.holds) (Or.inl ⟨CH, hsimp, rfl⟩) hK hB hCL hok
    (by generalize κLst κL κB * (lemma41Nat μ + 1) = d at hcost hk₂
        generalize κP κL κB κBd κG * (lemma41Nat μ + 1) = e at hcost hroom
        generalize κBd * (L.length * (Nat.clog 2 L.length + 1) + 1) = f at hcost ⊢
        generalize κG 4 * (L.length * (Nat.clog 2 L.length + 1) + 1) = g at hcost
        omega)
  have w₃ := e₃.wb_right
  -- 4. the granularity enforcement
  have r10₃ : c₃.nreg 218010 = A := by rw [gin₃ _ (by decide) (by decide), r10₂]
  have r07₃ : c₃.nreg 218007 = c.nreg 218007 := by
    rw [gin₃ _ (by decide) (by decide), gin₂ _ (by decide) (by omega) (by omega),
      i₁ _ (by norm_num) (by norm_num)]
  have hR₃ := hR₂.frame F₃
  have hA₃ : A + 6 ≤ c₃.nreg ALLOC := hA₂.trans F₃.2.2.2.2.2.1
  have hk₃A : c₃.nreg ALLOC ≤ c₂.nreg ALLOC + k₃ := F₃.2.2.2.2.2.2
  have hlenN : N₁.chords.length = L.length := by rw [← hN4, List.length_map]
  have hFN : N₁.F (chainModel CH) (Qof P) = famOf (chainModel CH) (Qof P) L := BoxT.F_eq_famOf hN4
  obtain ⟨c₄, k₄, e₄, hk₄, F₄, gin₄, N₂, hM1, hM2, hsub, hcan, hcon⟩ := granS_exec' hGm c₃ w₃ hG hW
    (by rw [r10₃]; exact desc_wf hR₃.holds hA₃ (by omega) hl hwf' hs_lt)
    (by rw [r10₃]; exact modelDescAt_of hR₃.holds) (Or.inl ⟨CH, hsimp, rfl⟩) hN2 hN3
    (by rw [hFN]; exact hdeg) (by rw [hFN, r07₃]; exact hwt)
    (by rw [hlenN]
        generalize κLst κL κB * (lemma41Nat μ + 1) = d at hcost hk₂
        generalize κP κL κB κBd κG * (lemma41Nat μ + 1) = e at hcost hroom
        generalize κBd * (L.length * (Nat.clog 2 L.length + 1) + 1) = f at hcost hk₃
        generalize κG 4 * (L.length * (Nat.clog 2 L.length + 1) + 1) = g at hcost ⊢
        omega)
  rw [hlenN] at hk₄
  rw [r07₃] at hcan hcon
  have hR₄ := hR₃.frame F₄
  have hA₄ : A + 6 ≤ c₄.nreg ALLOC := hA₃.trans F₄.2.2.2.2.2.1
  have r10₄ : c₄.nreg 218010 = A := by rw [gin₄ _ (by decide) (by decide), r10₃]
  have x₁ : ExecH P W (R P W) frontS c c₁ k₁ [] := ExecH.ofExec_noHook noHook_frontS e₁
  have x₃ : ExecH P W (R P W) (buildS sBd) c₂ c₃ k₃ [] :=
    ExecH.ofExec_noHook (noHook_buildS hBdh) e₃
  have x₄ : ExecH P W (R P W) (granS sG) c₃ c₄ k₄ [] := ExecH.ofExec_noHook (noHook_granS hGh) e₄
  have ex := ExecH.seq x₁ (ExecH.seq e₂ (ExecH.seq x₃ x₄))
  have F := F₁.trans (F₂.trans (F₃.trans F₄))
  -- the log of the piece
  have hlog : (([] : List Call) ++ (Lg ++ (([] : List Call) ++ ([] : List Call).map
      (Call.shift k₃)).map (Call.shift k₂)).map (Call.shift k₁)).map Call.io = Lg.map Call.io := by
    simp [Function.comp_def]
  refine ⟨c₄, _, _, ex, ?_, ⟨fun q hq hq' => ?_, ?_, ?_, ?_, fun H' C' hH' hP' hs' hm' => ?_⟩,
    F.mono (by simp) le_rfl, fun T hT H' hH' => ?_⟩
  · -- the cost
    show _ ≤ κP κL κB κBd κG * (lemma41Nat (c.nreg 218005) + 1)
    rw [hμ]
    generalize κLst κL κB * (lemma41Nat μ + 1) = d at hcost hk₂
    generalize κP κL κB κBd κG * (lemma41Nat μ + 1) = e at hcost hroom ⊢
    generalize κBd * (L.length * (Nat.clog 2 L.length + 1) + 1) = f at hcost hk₃
    generalize κG 4 * (L.length * (Nat.clog 2 L.length + 1) + 1) = g at hcost hk₄
    omega
  · -- the registers of the driver
    have hq21 : bandOf q = 21 := hq
    unfold bandOf at hq21
    rw [gin₄ q hq21 (by omega), gin₃ q hq21 (by omega), gin₂ q hq21 (by omega) (by omega),
      gout₁ q hq' (by omega) (by omega) (by omega) (by unfold ALLOC; omega)]
  · rw [r10₄, ← hA]
  · rw [hA]; exact le_trans (by omega) (le_trans hA₃ hM1)
  · rw [r10₄]; exact desc_wf hR₄.holds hA₄ (by omega) hl hwf' hs_lt
  · -- the descriptor and the normal form of the chain
    have hHH : H' = H := hostAt_unique hH' hH.holds
    subst hHH
    have hCC : C' = CH := DrvP.chain_eq (by rw [hP', hCHP]) (by rw [hs', hCHs]) (by rw [hm', hCHm])
    subst hCC
    refine ⟨by rw [r10₄]; exact hR₄, N₂, hM2, canonical_cap hcan hD4⟩
  · -- the log
    have hHH : H' = H := hostAt_unique hH' hH.holds
    subst hHH
    have hout : ∀ (N : NF) (C : Chain), NFAt c₄.nmem (c₄.nreg 218011) N →
        C.P = H'.poly (Qof P) → C.s = c.nreg 218001 → C.m = c.nreg 218002 →
        N.F (chainModel C) (Qof P) = N₂.F (chainModel CH) (Qof P) := by
      intro N C hN hP' hs' hm'
      have hCC : C = CH := DrvP.chain_eq (by rw [hP', hCHP]) (by rw [hs', hCHs]) (by rw [hm', hCHm])
      subst hCC
      exact hN.F_eq hM2.nfAt _ _
    have hsubL : N₂.F (chainModel CH) (Qof P) ⊆ famOf (chainModel CH) (Qof P) L := by
      rw [← hFN]; exact hsub
    rcases Nat.eq_zero_or_pos (c.nreg 218003) with hk0 | hk1
    · -- a connector
      obtain ⟨hL0, hLg⟩ := hlc (by rw [i₁ _ (by norm_num) (by norm_num)]; exact hk0)
      refine ⟨[], N₂.F (chainModel CH) (Qof P), ?_, ?_, hout⟩
      · rw [hlog, hLg]; exact List.Forall₂.nil
      · rw [pieceOf, ite_eq_left hk0]
        show ([] : List Alg.MergeEv) = [] ∧ N₂.F (chainModel CH) (Qof P) = ∅
        refine ⟨rfl, Set.eq_empty_of_subset_empty ?_⟩
        rw [hL0] at hsubL
        intro d hd
        obtain ⟨x, hx, -⟩ := hsubL hd
        simp at hx
    · -- a leaf
      have hk1' : c.nreg 218003 = 1 := by omega
      obtain ⟨N₀, CQ, hCQ, hCs, hCm, hNF0, hLeq, hsrc⟩ :=
        hll (by rw [i₁ _ (by norm_num) (by norm_num)]; exact hk1')
      rw [i₁ _ (by norm_num) (by norm_num)] at hCs hCm
      have hT₁ : TabD P c₁.nmem (c₁.nreg 218008) T := by
        rw [i₁ _ (by norm_num) (by norm_num)]
        exact hTL P c.nmem c₁.nmem _ A T (by rw [← hA]; exact hgr) (fun a ha => ml₁ a ha) hT
      obtain ⟨evs, hleafsrc, hdec⟩ := hsrc T hT₁
      rw [i₁ _ (by norm_num) (by norm_num), i₁ _ (by norm_num) (by norm_num)] at hleafsrc
      have htwin := htw (by rw [i₁ _ (by norm_num) (by norm_num)]; exact hk1') CQ hCQ
        (by rw [i₁ _ (by norm_num) (by norm_num)]; exact hCs)
        (by rw [i₁ _ (by norm_num) (by norm_num)]; exact hCm)
      refine ⟨evs, N₂.F (chainModel CH) (Qof P), by rw [hlog]; exact hdec, ?_, hout⟩
      rw [pieceOf, ite_eq_right (by omega)]
      simp only [Alg.PieceRun]
      refine ⟨N₀.F (chainModel CQ) (Qof P), hleafsrc, CQ, CH, hCQ, hCs, hCm, hCHP, hCHs, hCHm,
        ?_, hcan.1.1, hcan.2.1, hcan.2.2.1⟩
      rw [← famOf_dropWalls_eq_boxT htwin hNF0, ← hLeq, ← hFN]
      exact hcon

end

end Chazelle.Refinement
