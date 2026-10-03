module

public import Chazelle.Refinement.MergeRChz
public import Chazelle.Refinement.L41Base
public import Chazelle.Core.ShootCutMain
public import Chazelle.Refinement.HookLoop

/-!
# Refinement, part 8: decoding a merge call

`MergeObs P e ev` (design §5): the call `e` of the merge procedure decodes into the merge event
`ev` of the abstract model: the junction descriptors (registers `0, 1, 2` of band `bMerge` at the
entry), the input normal forms (registers `3, 4`) decoded for the left and right chains of the
junction, the parameters `γ₀, γ, D` (registers `5, 6, 7`), and the output normal form
(register `8` at the exit) decoded for the whole chain.  It is `ObsIO P e.io ev`
(`L41Base.lean`): one decoding for the whole development.

**The one-call lemmas.**  Every execution of `chzMerge` from a configuration satisfying the merge
precondition `L41.MergePre X Ok P W c` decodes into a valid merge event (`Alg.MergeEv.Valid`:
Lemma 3.5 as fusion with glue chords, restoration, granularity enforcement):

* `chzMerge_postR`: such an execution satisfies the strengthened postcondition `MergePostR`
  (for any word bound: no room hypothesis; the execution is compared by `Exec.det` with the one
  given by `chzMerge_specR` for a larger word bound);
* `mergeObs_of_postR`: precondition and `MergePostR` give the decoded event;
* `chzMerge_call_obs`: for any oracle context meeting the hypotheses of `MergeSpec` with the
  shooter of the Lemma 3.6 oracle and the arc cutter;
* `chzMerge_call_obs_grade`: the instance of the main proof, `X = gradeCtx O`, `Ok = OkModel`, for
  a valid oracle interface `O` whose query program is `OracleR.qry` (the oracle of the main proof,
  `OracleR.lemma36Oracle`, by `lemma36Oracle_query`).
* `chzMerge_meetsR`, `chzMerge_callH`: the strengthened contract of `chzMerge` as `Meets` and as
  the `MeetsH` judgement of the marker (one call, logged with `MergePre ∧ MergePostR`).
-/

namespace Chazelle.Refinement

open Chazelle Chazelle.Core Chazelle.Machine Chazelle.Hardening.Program

@[expose] public section

/-! ## Canonical normal forms decode to canonical submaps -/

/-- A γ-canonical normal form with cap `D` decodes to a γ-canonical submap with cap `D`. -/
theorem isCanonicalNF_canonical {M : Model} {Q : Polygon} {N : NF} {γ D : ℕ}
    (h : IsCanonicalNF M Q N γ D) : Alg.Canonical M Q (N.F M Q) γ D :=
  ⟨h.1.1, h.2.1, h.2.2.1⟩

/-! ## The decoding -/

/-- **The decoding of a merge call** into a merge event (design §5). -/
def MergeObs (P : Polygon) (e : Call) (ev : Alg.MergeEv) : Prop := ObsIO P e.io ev

@[simp] theorem mergeObs_shift (P : Polygon) (e : Call) (d : ℕ) (ev : Alg.MergeEv) :
    MergeObs P (e.shift d) ev ↔ MergeObs P e ev := Iff.rfl

/-- A log decodes into a list of events, call by call; shifts do not matter. -/
theorem forall₂_mergeObs_shift (P : Polygon) (L : List Call) (d : ℕ) (l : List Alg.MergeEv) :
    List.Forall₂ (MergeObs P) (L.map (Call.shift d)) l ↔ List.Forall₂ (MergeObs P) L l :=
  forall₂_map_shift (fun _ _ _ => Iff.rfl) L d l

/-- The decoding of a log as `LogDec` (`L41Base.lean`). -/
theorem forall₂_mergeObs_iff_logDec (P : Polygon) (L : List Call) (l : List Alg.MergeEv) :
    List.Forall₂ (MergeObs P) L l ↔ LogDec P (L.map Call.io) l := by
  unfold LogDec MergeObs
  rw [List.forall₂_map_left_iff]

/-! ## The decoding is functional -/

/-- **The decoded event of a call is unique.** -/
theorem obsIO_unique {P : Polygon} {x : Config × Config} {ev ev' : Alg.MergeEv}
    (h : ObsIO P x ev) (h' : ObsIO P x ev') : ev = ev' := by
  obtain ⟨⟨Hs, hJ⟩, ⟨N₁, h1, e1⟩, ⟨N₂, h2, e2⟩, g0, g, gD, ⟨N, hN, eN⟩⟩ := h
  obtain ⟨⟨Hs', hJ'⟩, ⟨N₁', h1', e1'⟩, ⟨N₂', h2', e2'⟩, g0', g', gD', ⟨N', hN', eN'⟩⟩ := h'
  have hJJ := junctionAt_unique hJ hJ'
  cases ev; cases ev'
  simp only at *
  subst hJJ
  rw [← e1, ← e1', ← e2, ← e2', ← eN, ← eN', ← g0, ← g0', ← g, ← g', ← gD, ← gD',
    NFAt.F_eq h1 h1', NFAt.F_eq h2 h2', NFAt.F_eq hN hN']

theorem mergeObs_unique {P : Polygon} {e : Call} {ev ev' : Alg.MergeEv} (h : MergeObs P e ev)
    (h' : MergeObs P e ev') : ev = ev' := obsIO_unique h h'

/-! ## The strengthened postcondition of every execution of `chzMerge` -/

/-- **Every execution of `chzMerge`** from the merge precondition satisfies the strengthened
postcondition (any oracle context meeting the hypotheses of `MergeSpec` with the shooter of the
Lemma 3.6 oracle and the arc cutter). -/
theorem chzMerge_postR {Bs Bc : Finset ℕ} {F G H : ℕ → ℕ} {X : MemCtx}
    {Ok : Polygon → Model → Prop} (hloc : X.CapLocal) (hhalf : X.Halves)
    (hOk : ∀ P M, Ok P M → OkModel P M) (hFm : Monotone F) (hGm : Monotone G) (hHm : Monotone H)
    (hBs : Bs ⊆ oracleBands) (hBc : Bc ⊆ oracleBands)
    (hsh : ShooterOK (ShootCut.shooter OracleR.qry) Bs F X Ok)
    (hcu : CutterOK ShootCut.cutter Bc G H X Ok)
    {P : Polygon} {W : ℕ} {c c' : Config} {k : ℕ} (hpre : L41.MergePre X Ok P W c)
    (e : Exec P W chzMerge c c' k) : MergePostR P c c' := by
  obtain ⟨κ, hκ⟩ := chzMerge_specR
  have hm := hκ _ _ Bs Bc F G H X Ok hloc hhalf hOk hFm hGm hHm hBs hBc hsh hcu
  rw [chzMergeMk_eq] at hm
  obtain ⟨K, hK⟩ : ∃ K, K = L41.mergeCost κ F G H c := ⟨_, rfl⟩
  have hW : W ≤ W + c.nreg ALLOC + K := by omega
  obtain ⟨hGE, hWh, rest⟩ := hpre
  obtain ⟨c'', k'', e'', -, hpost, -⟩ := hm P (W + c.nreg ALLOC + K) c
    (Machine.WordsBounded.mono e.wb_left hW) ⟨hGE, hWh.trans hW, rest⟩
    (by show c.nreg ALLOC + L41.mergeCost κ F G H c ≤ _; omega)
  obtain ⟨rfl, -⟩ := (e.mono_W hW).det e''
  exact hpost

/-- **The decoded event of a merge call**: the precondition at the entry and the strengthened
postcondition give a valid merge event (Lemma 3.5) to which the call decodes. -/
theorem mergeObs_of_postR {X : MemCtx} {Ok : Polygon → Model → Prop} {P : Polygon} {W : ℕ}
    (e : Call) (hpre : L41.MergePre X Ok P W e.c) (hpost : MergePostR P e.c e.c') :
    ∃ ev, MergeObs P e ev ∧ ev.Valid (Qof P) := by
  obtain ⟨-, -, -, -, hD4, hγ, -, Hs, J, N₁, N₂, hJ, -, -, -, -, -, hFull, hN1, hN2,
    ⟨γ₁, hγ₁, hc1⟩, ⟨γ₂, hγ₂, hc2⟩⟩ := hpre
  obtain ⟨N, -, hNW, hcan, T, hT, hsub, hctr⟩ := hpost Hs J N₁ N₂ hJ hN1.holds hN2.holds
  refine ⟨⟨J, N₁.F (chainModel J.left) (Qof P), N₂.F (chainModel J.right) (Qof P),
    rd e.c bMerge 5, rd e.c bMerge 6, rd e.c bMerge 7, N.F (chainModel J.whole) (Qof P)⟩,
    ⟨⟨Hs, hJ⟩, ⟨N₁, hN1.holds, rfl⟩, ⟨N₂, hN2.holds, rfl⟩, rfl, rfl, rfl, ⟨N, hNW.holds, rfl⟩⟩,
    ⟨hD4, hFull, hγ, ⟨γ₁, hγ₁, isCanonicalNF_canonical hc1⟩,
      ⟨γ₂, hγ₂, isCanonicalNF_canonical hc2⟩⟩, T, hT, hsub, isCanonicalNF_canonical hcan, hctr⟩

/-- **One merge call decodes into a valid merge event** (general oracle context). -/
theorem chzMerge_call_obs {Bs Bc : Finset ℕ} {F G H : ℕ → ℕ} {X : MemCtx}
    {Ok : Polygon → Model → Prop} (hloc : X.CapLocal) (hhalf : X.Halves)
    (hOk : ∀ P M, Ok P M → OkModel P M) (hFm : Monotone F) (hGm : Monotone G) (hHm : Monotone H)
    (hBs : Bs ⊆ oracleBands) (hBc : Bc ⊆ oracleBands)
    (hsh : ShooterOK (ShootCut.shooter OracleR.qry) Bs F X Ok)
    (hcu : CutterOK ShootCut.cutter Bc G H X Ok)
    {P : Polygon} {W : ℕ} {c c' : Config} {k : ℕ} (hpre : L41.MergePre X Ok P W c)
    (e : Exec P W chzMerge c c' k) (t : ℕ) :
    ∃ ev, MergeObs P ⟨t, c, c', k⟩ ev ∧ ev.Valid (Qof P) :=
  mergeObs_of_postR ⟨t, c, c', k⟩ hpre
    (chzMerge_postR hloc hhalf hOk hFm hGm hHm hBs hBc hsh hcu hpre e)

/-- The hypotheses of the merge contract hold for the grade context of a valid oracle interface
whose query program is `OracleR.qry` (as in `L41.lemma41_of`, `DrvG.regionSpec`). -/
theorem chzMerge_postR_grade {O : OracleIface} (hV : O.Valid) (hq : O.query = OracleR.qry)
    {P : Polygon} {W : ℕ} {c c' : Config} {k : ℕ} (hpre : L41.MergePre (gradeCtx O) OkModel P W c)
    (e : Exec P W chzMerge c c' k) : MergePostR P c c' := by
  have hsh := ShootCut.shooter_ok hV
  rw [hq] at hsh
  exact chzMerge_postR (gradeCtx_capLocal O) (ShootCut.gradeCtx_halves O) (fun _ _ h => h)
    (L41.scF_mono (ShootCut.κs O)) (L41.scG_mono ShootCut.κc) L41.cutGran_mono subset_rfl
    subset_rfl hsh (ShootCut.cutter_ok O) hpre e

/-- **One merge call decodes into a valid merge event**: the instance of the main proof (grade
context of a valid oracle interface with query program `OracleR.qry`). -/
theorem chzMerge_call_obs_grade {O : OracleIface} (hV : O.Valid) (hq : O.query = OracleR.qry)
    {P : Polygon} {W : ℕ} {c c' : Config} {k : ℕ} (hpre : L41.MergePre (gradeCtx O) OkModel P W c)
    (e : Exec P W chzMerge c c' k) (t : ℕ) :
    ∃ ev, MergeObs P ⟨t, c, c', k⟩ ev ∧ ev.Valid (Qof P) :=
  mergeObs_of_postR ⟨t, c, c', k⟩ hpre (chzMerge_postR_grade hV hq hpre e)

/-- **Every decoding of a merge call is a valid merge event** (general oracle context). -/
theorem chzMerge_call_valid {Bs Bc : Finset ℕ} {F G H : ℕ → ℕ} {X : MemCtx}
    {Ok : Polygon → Model → Prop} (hloc : X.CapLocal) (hhalf : X.Halves)
    (hOk : ∀ P M, Ok P M → OkModel P M) (hFm : Monotone F) (hGm : Monotone G) (hHm : Monotone H)
    (hBs : Bs ⊆ oracleBands) (hBc : Bc ⊆ oracleBands)
    (hsh : ShooterOK (ShootCut.shooter OracleR.qry) Bs F X Ok)
    (hcu : CutterOK ShootCut.cutter Bc G H X Ok)
    {P : Polygon} {W : ℕ} {c c' : Config} {k : ℕ} (hpre : L41.MergePre X Ok P W c)
    (e : Exec P W chzMerge c c' k) (ev : Alg.MergeEv) (hev : ObsIO P (c, c') ev) :
    ev.Valid (Qof P) := by
  obtain ⟨ev₀, h₀, hv⟩ := chzMerge_call_obs hloc hhalf hOk hFm hGm hHm hBs hBc hsh hcu hpre e 0
  rw [obsIO_unique hev h₀]
  exact hv

/-- **Every decoding of a merge call is a valid merge event**: the instance of the main proof. -/
theorem chzMerge_call_valid_grade {O : OracleIface} (hV : O.Valid) (hq : O.query = OracleR.qry)
    {P : Polygon} {W : ℕ} {c c' : Config} {k : ℕ} (hpre : L41.MergePre (gradeCtx O) OkModel P W c)
    (e : Exec P W chzMerge c c' k) (ev : Alg.MergeEv) (hev : ObsIO P (c, c') ev) :
    ev.Valid (Qof P) := by
  obtain ⟨ev₀, h₀, hv⟩ := chzMerge_call_obs_grade hV hq hpre e 0
  rw [obsIO_unique hev h₀]
  exact hv

/-! ## The strengthened contract as `Meets` and `MeetsH` -/

/-- **The strengthened contract of `chzMerge`** (`MergeSpec`'s, with `MergePostR`). -/
theorem chzMerge_meetsR : ∃ κ : ℕ → ℕ, ∀ (Bs Bc : Finset ℕ) (F G H : ℕ → ℕ) (X : MemCtx)
    (Ok : Polygon → Model → Prop), X.CapLocal → X.Halves → (∀ P M, Ok P M → OkModel P M) →
    Monotone F → Monotone G → Monotone H → Bs ⊆ oracleBands → Bc ⊆ oracleBands →
    ShooterOK (ShootCut.shooter OracleR.qry) Bs F X Ok → CutterOK ShootCut.cutter Bc G H X Ok →
    Meets chzMerge (mergeBands ∪ oracleBands) (fun P W c => L41.MergePre X Ok P W c)
      (fun P c c' => MergePostR P c c') (fun _ c => L41.mergeCost κ F G H c) := by
  obtain ⟨κ, hκ⟩ := chzMerge_specR
  refine ⟨κ, fun Bs Bc F G H X Ok h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 => ?_⟩
  have hm := hκ _ _ Bs Bc F G H X Ok h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  rw [chzMergeMk_eq] at hm
  exact hm

/-- **The calls of `chzMerge`**, as the `MeetsH` judgement of the marker: one call, logged, with
the precondition and the strengthened postcondition (the interface `MergeCallH` of
`L41Base.lean`, with `Post = MergePostR`). -/
theorem chzMerge_callH : ∃ κ : ℕ → ℕ, ∀ (Bs Bc : Finset ℕ) (F G H : ℕ → ℕ) (X : MemCtx)
    (Ok : Polygon → Model → Prop), X.CapLocal → X.Halves → (∀ P M, Ok P M → OkModel P M) →
    Monotone F → Monotone G → Monotone H → Bs ⊆ oracleBands → Bc ⊆ oracleBands →
    ShooterOK (ShootCut.shooter OracleR.qry) Bs F X Ok → CutterOK ShootCut.cutter Bc G H X Ok →
    MergeCallH (callsOf chzMerge) κ F G H X Ok MergePostR := by
  obtain ⟨κ, hκ⟩ := chzMerge_meetsR
  exact ⟨κ, fun Bs Bc F G H X Ok h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 =>
    MeetsH.call (hκ Bs Bc F G H X Ok h1 h2 h3 h4 h5 h6 h7 h8 h9 h10)⟩

/-! ## The concrete merge contract of the main proof -/

/-- **The merge contract of `chzMerge` for the grade context of a valid oracle interface** with
query program `OracleR.qry`, with the bounds of `L41.lemma41_of` (`scF κs`, `scG κs`, `cutGran`,
`κs = ShootCut.κs O`), strengthened postcondition. -/
theorem chzMerge_meetsR_grade {O : OracleIface} (hV : O.Valid) (hq : O.query = OracleR.qry) :
    ∃ κ : ℕ → ℕ, Meets chzMerge (mergeBands ∪ oracleBands)
      (fun P W c => L41.MergePre (gradeCtx O) OkModel P W c) (fun P c c' => MergePostR P c c')
      (fun _ c => L41.mergeCost κ (L41.scF (ShootCut.κs O)) (L41.scG (ShootCut.κs O))
        cutGran c) := by
  obtain ⟨κ, hκ⟩ := chzMerge_meetsR
  have hsh := ShootCut.shooter_ok hV
  rw [hq] at hsh
  have hcu : CutterOK ShootCut.cutter oracleBands (L41.scG (ShootCut.κs O)) cutGran
      (gradeCtx O) OkModel :=
    ShootCut.cutterOK_mono (ShootCut.cutter_ok O) fun γ => by
      show ShootCut.κc * (Nat.clog 2 γ + 1) ≤ ShootCut.κs O * (Nat.clog 2 γ + 1)
      exact Nat.mul_le_mul_right _ (by unfold ShootCut.κc ShootCut.κs; omega)
  exact ⟨κ, hκ oracleBands oracleBands _ _ _ (gradeCtx O) OkModel (gradeCtx_capLocal O)
    (ShootCut.gradeCtx_halves O) (fun _ _ h => h) (L41.scF_mono _) (L41.scG_mono _)
    L41.cutGran_mono subset_rfl subset_rfl hsh hcu⟩

/-- **The merge contract `MergeMeets` of `chzMerge`** for the grade context of a valid oracle
interface with query program `OracleR.qry` (the instance `L41.lemma41_of` and `DrvG.regionSpec`
use: `F = scF κs`, `G = scG κs`, `H = cutGran`). -/
theorem chzMerge_mergeMeets_grade {O : OracleIface} (hV : O.Valid) (hq : O.query = OracleR.qry) :
    ∃ κ : ℕ → ℕ, L41.MergeMeets chzMerge κ (L41.scF (ShootCut.κs O)) (L41.scG (ShootCut.κs O))
      cutGran (gradeCtx O) OkModel := by
  obtain ⟨κ, h⟩ := chzMerge_meetsR_grade hV hq
  refine ⟨κ, fun P W c hw hpre hb => ?_⟩
  obtain ⟨c', k, e, hk, hpost, hf⟩ := h P W c hw hpre hb
  exact ⟨c', k, e, hk, MergePostR.toPost hpost, hf⟩

/-- `chzMerge_meetsR_grade` for the oracle of the main proof, `OracleR.lemma36Oracle`. -/
theorem chzMerge_meetsR_main : ∃ κ : ℕ → ℕ, Meets chzMerge (mergeBands ∪ oracleBands)
    (fun P W c => L41.MergePre (gradeCtx OracleR.lemma36Oracle) OkModel P W c)
    (fun P c c' => MergePostR P c c')
    (fun _ c => L41.mergeCost κ (L41.scF (ShootCut.κs OracleR.lemma36Oracle))
      (L41.scG (ShootCut.κs OracleR.lemma36Oracle)) cutGran c) :=
  chzMerge_meetsR_grade OracleR.lemma36Oracle_valid rfl

/-- `chzMerge_mergeMeets_grade` for the oracle of the main proof, `OracleR.lemma36Oracle`. -/
theorem chzMerge_mergeMeets_main : ∃ κ : ℕ → ℕ, L41.MergeMeets chzMerge κ
    (L41.scF (ShootCut.κs OracleR.lemma36Oracle)) (L41.scG (ShootCut.κs OracleR.lemma36Oracle))
    cutGran (gradeCtx OracleR.lemma36Oracle) OkModel :=
  chzMerge_mergeMeets_grade OracleR.lemma36Oracle_valid rfl

end

end Chazelle.Refinement
