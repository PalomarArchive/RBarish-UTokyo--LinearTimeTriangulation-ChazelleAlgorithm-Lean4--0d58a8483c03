module

public import Chazelle.Refinement.Obs
public import Chazelle.Refinement.Template
public import Chazelle.Refinement.Alg.Run
public import Chazelle.Refinement.L41Leaves
public import Chazelle.Core.Output

/-!
# Refinement, part 9: the refinement theorem (assembly from the phases)

**The run of the program is, at the granularity of merges, a run of the abstract model `Alg`**
(a model of Chazelle's algorithm with the departures of the implementation built in; design
`docs/hardening/refinement-design.md` §6, §7).  For every simple polygon `P`:

* the template `chazelleStmtH` (the program with the marker at the merge calls,
  `chazelleStmtH_fill : chazelleStmtH.fill chzMerge = chazelleStmt`) runs from the initial
  configuration, every marker being a call of `chzMerge`, with the log `L` of the calls;
* `L` is *the* log: every observed run, for any word bound, has the same log, final configuration
  and count (`ExecH.det`, `ExecH.mono_W`);
* the calls decode one to one, in order, into the merge sequence of a valid run `A` of the
  abstract model on `Q = Qof P` (`Alg.Run.Valid`: up phase, then down phase from its table);
* every merge of `A` is a merge of Lemma 3.5 (`MergeEv.Valid`);
* the output triangulates `P`.

**Scope of the down phase (important).**  The named program caps the down phase with the
threshold `n₀ = 2^30 + 2` (`chzN₀`, `chzDown = downS … (2^30 + 2)`): its level loop runs only when
`n ≥ 2^30 + 2`.  So for every polygon with **`n < 2^30 + 2` vertices the down phase performs no
merge at all** (it goes straight to the base case, `Alg.Levels.stop`), and the refinement's
down-phase content concerns only polygons with `n ≥ 2^30 + 2`.  For smaller inputs the merge
sequence is the up phase's (Lemma 4.1 merges).

This file proves it as `refines_of_parts` from the contracts of the phases: the closed phases
(setup, output, final stage) as `Meets`/`FinalStageSpec` bodies of the concrete statements, the
up and down phases as `MeetsH` judgements of their templates (`chzUpH`, `chzDownH`) with the log
properties `UpGood` (up phase) and `DownGood` (down phase), and two facts of the model (every event
of an up or down run satisfies the step predicate).  The assembly mirrors `core_of_phasesH` and
`linear_of_core`.
-/

namespace Chazelle.Refinement

open Chazelle Chazelle.Core Chazelle.Machine Chazelle.Hardening.Program

@[expose] public section

/-! ## Observed runs and the word bound -/

/-- An observed run stays one for a larger word bound (and a larger call relation). -/
theorem ExecH.mono_W {P : Polygon} {W W' : ℕ} {R R' : Config → Config → ℕ → Prop}
    (hR : ∀ c c' k, R c c' k → R' c c' k) (hW : W ≤ W') {s : Stmt} {c c' : Config} {k : ℕ}
    {L : List Call} (e : ExecH P W R s c c' k L) : ExecH P W' R' s c c' k L := by
  induction e with
  | skip hw => exact .skip (Machine.WordsBounded.mono hw hW)
  | instr hi hs he hw hw' =>
    exact .instr hi hs he (Machine.WordsBounded.mono hw hW) (Machine.WordsBounded.mono hw' hW)
  | call hc hw hw' =>
    exact .call (hR _ _ _ hc) (Machine.WordsBounded.mono hw hW) (Machine.WordsBounded.mono hw' hW)
  | seq _ _ ih₁ ih₂ => exact .seq ih₁ ih₂
  | ifLtN_true ht _ ih => exact .ifLtN_true ht ih
  | ifLtN_false ht _ ih => exact .ifLtN_false ht ih
  | ifLtR_true ht _ ih => exact .ifLtR_true ht ih
  | ifLtR_false ht _ ih => exact .ifLtR_false ht ih
  | whileLtN_false ht hw => exact .whileLtN_false ht (Machine.WordsBounded.mono hw hW)
  | whileLtN_true ht _ _ ih₁ ih₂ => exact .whileLtN_true ht ih₁ ih₂
  | whileLtR_false ht hw => exact .whileLtR_false ht (Machine.WordsBounded.mono hw hW)
  | whileLtR_true ht _ _ ih₁ ih₂ => exact .whileLtR_true ht ih₁ ih₂

/-- **The log of a filled template does not depend on the word bound**: two observed runs from the
same configuration, with calls of `h`, for any word bounds, agree. -/
theorem ExecH.det_fill_W {P : Polygon} {W W' : ℕ} {h s : Stmt} {c c₁ c₂ : Config} {k₁ k₂ : ℕ}
    {L₁ L₂ : List Call} (e₁ : ExecH P W (Exec P W h) s c c₁ k₁ L₁)
    (e₂ : ExecH P W' (Exec P W' h) s c c₂ k₂ L₂) : c₁ = c₂ ∧ k₁ = k₂ ∧ L₁ = L₂ :=
  ExecH.det_fill (e₁.mono_W (fun _ _ _ e => e.mono_W (le_max_left W W')) (le_max_left W W'))
    (e₂.mono_W (fun _ _ _ e => e.mono_W (le_max_right W W')) (le_max_right W W'))

/-! ## The phase contracts -/

/-- The postcondition of the setup (`SetupSpec`). -/
def SetupPost (P : Polygon) (_ c' : Config) : Prop :=
  Robust (c'.nreg ALLOC) c'.nmem fun m => SetupAt m (c'.nreg (coreReg 0)) P.n (c'.nreg ALLOC)

/-- The precondition of the up phase (`UpPhaseSpec`). -/
def UpPre (P : Polygon) (W : ℕ) (c : Config) : Prop :=
  GoodEnv P ∧ P.n + 3 ≤ W ∧ Robust (c.nreg ALLOC) c.nmem
    fun m => SetupAt m (c.nreg (coreReg 0)) P.n (c.nreg ALLOC)

/-- The postcondition of the up phase (`UpPhaseSpec`) with up-phase data `X`. -/
def UpPost (X : MemCtx) (P : Polygon) (c c' : Config) : Prop :=
  KeepsCore {0} c c' ∧ X.holds P c'.nmem (c'.nreg (coreReg 1)) (c'.nreg ALLOC) ∧
    P.n - 1 ≤ X.cap P c'.nmem (c'.nreg (coreReg 1)) ∧
    ∃ C N, TopChain P C ∧ Robust (c'.nreg ALLOC) c'.nmem (fun m => NFAt m (c'.nreg (coreReg 2)) N) ∧
      IsCanonicalNF (chainModel C) (Qof P) N (topGran P.n) 4

/-- The precondition of the down phase (`DownPhaseSpecH`). -/
def DownPre (X : MemCtx) (P : Polygon) (W : ℕ) (c : Config) : Prop :=
  GoodEnv P ∧ P.n + 3 ≤ W ∧
    Robust (c.nreg ALLOC) c.nmem (fun m => SetupAt m (c.nreg (coreReg 0)) P.n (c.nreg ALLOC)) ∧
    X.holds P c.nmem (c.nreg (coreReg 1)) (c.nreg ALLOC) ∧
    P.n - 1 ≤ X.cap P c.nmem (c.nreg (coreReg 1)) ∧
    ∃ C N, TopChain P C ∧ Robust (c.nreg ALLOC) c.nmem (fun m => NFAt m (c.nreg (coreReg 2)) N) ∧
      IsCanonicalNF (chainModel C) (Qof P) N (topGran P.n) 4

/-- The postcondition of the down phase (`DownPhaseSpecH`). -/
def DownPost (P : Polygon) (_ c' : Config) : Prop :=
  ∃ N, Robust (c'.nreg ALLOC) c'.nmem (fun m => NFAt m (c'.nreg (coreReg 3)) N) ∧
    IsNF (interiorModel (Qof P)) (Qof P) N ∧
    N.F (interiorModel (Qof P)) (Qof P) = (interiorModel (Qof P)).Full ∧
    ∀ k, k < N.nChords → (N.chord k).h < P.n

/-- The precondition of the output phase (`OutputSpecH`). -/
def OutPre (P : Polygon) (W : ℕ) (c : Config) : Prop :=
  GoodEnv P ∧ P.n + 3 ≤ W ∧ c.output = [] ∧
    ∃ N, Robust (c.nreg ALLOC) c.nmem (fun m => NFAt m (c.nreg (coreReg 3)) N) ∧
      IsNF (interiorModel (Qof P)) (Qof P) N ∧
      N.F (interiorModel (Qof P)) (Qof P) = (interiorModel (Qof P)).Full ∧
      ∀ k, k < N.nChords → (N.chord k).h < P.n

/-- The contract of the final stage (`FinalStageSpec`) for the statement `s`. -/
def FinalBody (s : Stmt) (C K : ℕ) : Prop :=
  ∀ P Q : Polygon, P.Simple → Q.Simple → ShearRel P Q →
    ∀ (W : ℕ) (c : Config), WordsBounded W c → TablesReady Q c →
      c.nreg ALLOC + K * (P.n + 1) ≤ W →
        ∃ c' k, Exec P W s c c' k ∧ k ≤ C * (P.n + 1) ∧ Q.Triangulates c'.output

/-! ## The log properties of the phases -/

/-- **The log of the up phase**: the calls decode into the merges `evs` of an up run
with table `T`; at the exit the grade table (handle in `coreReg 1`) holds `T` and the normal form
of the top chain (handle in `coreReg 2`) decodes to `T (topGrade n) 0`. -/
def UpGood (Step : Polygon → Alg.MergeEv → Prop) :
    Polygon → ℕ → Config → Config → List Call → Prop := fun P _ _ c' L =>
  ∃ T evs, Alg.UpRun (Step P) (Qof P) T evs ∧ LogDec P (L.map Call.io) evs ∧
    TableDec P c'.nmem (c'.nreg (coreReg 1)) T ∧
    NodeD P c'.nmem (c'.nreg (coreReg 2)) 0 (P.n - 1) (T (topGrade P.n) 0)

/-- **The log of the down phase**: for the grade table `T` held at the entry and the
submap `Stop` of the top chain, the calls decode into the merges of a down run (threshold
`n₀`). -/
def DownGood (Step : Polygon → Alg.MergeEv → Prop) (n₀ : ℕ) :
    Polygon → ℕ → Config → Config → List Call → Prop := fun P _ c _ L =>
  ∀ T, TableDec P c.nmem (c.nreg (coreReg 1)) T → ∀ Stop,
    NodeD P c.nmem (c.nreg (coreReg 2)) 0 (P.n - 1) Stop →
      ∃ evs, Alg.DownRun (Step P) (Qof P) T n₀ Stop evs ∧ LogDec P (L.map Call.io) evs

/-- The merge step of the model on the sheared polygon. -/
def validStep : Polygon → Alg.MergeEv → Prop := fun P ev => ev.Valid (Qof P)

/-- The down-phase threshold and level cap of the program (`chzDown`). -/
def chzN₀ : ℕ := 2 ^ 30 + 2

/-! ## The theorem from the parts -/

set_option maxHeartbeats 4000000 in
/-- **The refinement theorem, from the phase contracts.**  (With `chzN₀ = 2^30 + 2`, the down run
of `A` has no merge when `P.n < 2^30 + 2`: see the module docstring.) -/
theorem refines_of_parts (X : MemCtx)
    (hS : ∃ κ, Meets Setup.prog phaseBands (fun P W _ => GoodEnv P ∧ P.n + 3 ≤ W) SetupPost
      (fun P _ => κ * (P.n + 1)))
    (hU : ∃ κ, MeetsH (callsOf chzMerge) chzUpH phaseBands UpPre (UpPost X)
      (fun P _ => κ * (P.n + 1)) (UpGood validStep))
    (hD : ∃ κ, MeetsH (callsOf chzMerge) chzDownH phaseBands (DownPre X) DownPost
      (fun P _ => κ * (P.n + 1)) (DownGood validStep chzN₀))
    (hO : ∃ κ, Meets Output.prog outBands OutPre (fun P _ c' => TablesReady (Qof P) c')
      (fun P _ => κ * (P.n + 1)))
    (hF : ∃ C K, FinalBody Final.finalStmt C K)
    (hgood : GoodShearExistsSpec) (hsh : ShearInvarianceSpec)
    (hUstep : ∀ (Step : Alg.MergeEv → Prop) Q T evs, Alg.UpRun Step Q T evs → ∀ e ∈ evs, Step e)
    (hDstep : ∀ (Step : Alg.MergeEv → Prop) Q T n₀ Stop evs, Alg.DownRun Step Q T n₀ Stop evs →
      ∀ e ∈ evs, Step e)
    (P : Polygon) (hP : P.Simple) :
    ∃ (W k : ℕ) (cf : Config) (L : List Call) (A : Alg.Run (Qof P)), P.n + 3 ≤ W ∧
      ExecH P W (Exec P W chzMerge) chazelleStmtH initConfig cf k L ∧
      (∀ W' k' cf' L', ExecH P W' (Exec P W' chzMerge) chazelleStmtH initConfig cf' k' L' →
        cf' = cf ∧ k' = k ∧ L' = L) ∧
      A.Valid (Qof P) chzN₀ ∧ List.Forall₂ (MergeObs P) L A.merges ∧
      (∀ ev ∈ A.merges, ev.Valid (Qof P)) ∧ P.Triangulates cf.output := by
  obtain ⟨κS, hS⟩ := hS
  obtain ⟨κU, hU⟩ := hU
  obtain ⟨κD, hD⟩ := hD
  obtain ⟨κO, hO⟩ := hO
  obtain ⟨CF, KF, hF⟩ := hF
  have hge : GoodEnv P := ⟨hP, hgood P hP⟩
  obtain ⟨bS, hbS⟩ : ∃ b, b = κS * (P.n + 1) := ⟨_, rfl⟩
  obtain ⟨bU, hbU⟩ : ∃ b, b = κU * (P.n + 1) := ⟨_, rfl⟩
  obtain ⟨bD, hbD⟩ : ∃ b, b = κD * (P.n + 1) := ⟨_, rfl⟩
  obtain ⟨bO, hbO⟩ : ∃ b, b = κO * (P.n + 1) := ⟨_, rfl⟩
  obtain ⟨bF, hbF⟩ : ∃ b, b = KF * (P.n + 1) := ⟨_, rfl⟩
  obtain ⟨W, hWdef⟩ : ∃ W, W = bS + bU + bD + bO + bF + 3 * (P.n + 1) := ⟨_, rfl⟩
  have hn3 : P.n + 3 ≤ W := by omega
  have hw0 : WordsBounded W initConfig := ⟨fun _ => Nat.zero_le _, fun _ => Nat.zero_le _⟩
  have ha0 : initConfig.nreg ALLOC = 0 := rfl
  -- setup
  obtain ⟨c₁, k₁, e₁, hk₁, hq₁, hf₁⟩ := hS P W initConfig hw0 ⟨hge, hn3⟩
    (show initConfig.nreg ALLOC + κS * (P.n + 1) ≤ W by rw [ha0, ← hbS]; omega)
  replace hk₁ : k₁ ≤ bS := by rw [hbS]; exact hk₁
  have ha₁ : c₁.nreg ALLOC ≤ k₁ := by have := hf₁.2.2.2.2.2.2; rw [ha0] at this; omega
  -- up phase
  obtain ⟨c₂, k₂, L₂, e₂, hk₂, hq₂, hf₂, hg₂⟩ := hU P W c₁ e₁.wb_right ⟨hge, hn3, hq₁⟩
    (show c₁.nreg ALLOC + κU * (P.n + 1) ≤ W by rw [← hbU]; omega)
  obtain ⟨hkeep₂, hX₂, hcap₂, C, N, hC₂, hN₂, hcan₂⟩ := hq₂
  replace hk₂ : k₂ ≤ bU := by rw [hbU]; exact hk₂
  have ha₂ : c₂.nreg ALLOC ≤ c₁.nreg ALLOC + k₂ := hf₂.2.2.2.2.2.2
  have hset₂ : Robust (c₂.nreg ALLOC) c₂.nmem
      (fun m => SetupAt m (c₂.nreg (coreReg 0)) P.n (c₂.nreg ALLOC)) := by
    have h0 : c₂.nreg (coreReg 0) = c₁.nreg (coreReg 0) := hkeep₂ 0 (by simp)
    rw [h0]
    intro m hm
    have hq := (hq₁.frame hf₂) m hm
    exact ⟨hq.1, hq.2.1, hq.2.2.1, le_trans hq.2.2.2 hf₂.2.2.2.2.2.1⟩
  -- down phase
  obtain ⟨c₃, k₃, L₃, e₃, hk₃, hq₃, hf₃, hg₃⟩ := hD P W c₂ e₂.wb_right
    ⟨hge, hn3, hset₂, hX₂, hcap₂, C, N, hC₂, hN₂, hcan₂⟩
    (show c₂.nreg ALLOC + κD * (P.n + 1) ≤ W by rw [← hbD]; omega)
  obtain ⟨N', hN₃, hnf₃, hfull₃, hh₃⟩ := hq₃
  replace hk₃ : k₃ ≤ bD := by rw [hbD]; exact hk₃
  have ha₃ : c₃.nreg ALLOC ≤ c₂.nreg ALLOC + k₃ := hf₃.2.2.2.2.2.2
  have hout₃ : c₃.output = [] := by
    rw [hf₃.2.2.2.2.1, hf₂.2.2.2.2.1, hf₁.2.2.2.2.1]; rfl
  -- output
  obtain ⟨c₄, k₄, e₄, hk₄, hq₄, hf₄⟩ :=
    hO P W c₃ e₃.wb_right ⟨hge, hn3, hout₃, N', hN₃, hnf₃, hfull₃, hh₃⟩
      (show c₃.nreg ALLOC + κO * (P.n + 1) ≤ W by rw [← hbO]; omega)
  replace hk₄ : k₄ ≤ bO := by rw [hbO]; exact hk₄
  have ha₄ : c₄.nreg ALLOC ≤ c₃.nreg ALLOC + k₄ := hf₄.2.2.2.2.2.2
  -- final stage
  have hPQ : ShearRel P (Qof P) := shearRel_Qof (hgood P hP)
  obtain ⟨c₅, k₅, e₅, -, htri⟩ := hF P (Qof P) hP ((hsh (epsOf P) P).1 hP) hPQ W c₄
    e₄.wb_right hq₄ (by rw [← hbF]; omega)
  -- the observed run
  have eH : ExecH P W (Exec P W chzMerge) chazelleStmtH initConfig c₅
      (k₁ + (k₂ + (k₃ + k₄)) + k₅)
      (([] ++ (L₂ ++ (L₃ ++ ([] : List Call).map (Call.shift k₃)).map (Call.shift k₂)).map
        (Call.shift k₁)) ++ ([] : List Call).map (Call.shift (k₁ + (k₂ + (k₃ + k₄))))) :=
    ExecH.seq (ExecH.seq (ExecH.ofExec_noHook noHook_setup e₁)
      (ExecH.seq e₂ (ExecH.seq e₃ (ExecH.ofExec_noHook noHook_output e₄))))
      (ExecH.ofExec_noHook noHook_final e₅)
  -- the decoded runs
  obtain ⟨T, evsU, hUR, hUL, hTD, hTop⟩ := hg₂
  obtain ⟨evsD, hDR, hDL⟩ := hg₃ T hTD _ hTop
  have hn : (Qof P).n = P.n := shear_n _ _
  refine ⟨W, _, c₅, _, ⟨T, evsU, evsD⟩, hn3, eH, fun W' k' cf' L' e' => ?_, ⟨hUR, ?_⟩, ?_, ?_, ?_⟩
  · obtain ⟨h1, h2, h3⟩ := ExecH.det_fill_W e' eH
    exact ⟨h1, h2, h3⟩
  · show Alg.DownRun _ _ T chzN₀ (T (topGrade (Qof P).n) 0) evsD
    rw [hn]; exact hDR
  · show List.Forall₂ (MergeObs P) _ (evsU ++ evsD)
    rw [forall₂_mergeObs_iff_logDec]
    have hL : (([] ++ (L₂ ++ (L₃ ++ ([] : List Call).map (Call.shift k₃)).map
        (Call.shift k₂)).map (Call.shift k₁)) ++
        ([] : List Call).map (Call.shift (k₁ + (k₂ + (k₃ + k₄))))).map Call.io =
        L₂.map Call.io ++ L₃.map Call.io := by
      simp [List.map_append]
    rw [hL]
    exact LogDec.append hUL hDL
  · intro ev hev
    rcases List.mem_append.1 hev with h | h
    · exact hUstep _ _ _ _ hUR ev h
    · exact hDstep _ _ _ _ _ _ hDR ev h
  · obtain ⟨ε, -, hQ, -⟩ := hPQ
    rw [hQ] at htri
    exact ((hsh ε P).2 _).1 htri

end

end Chazelle.Refinement
