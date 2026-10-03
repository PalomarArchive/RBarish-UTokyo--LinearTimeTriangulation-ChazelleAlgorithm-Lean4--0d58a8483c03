module

public import Chazelle.Hardening.Rational.Words
public import Chazelle.Hardening.Machine.Guarded

/-!
# The rational interpreter for explicit outcomes and guarded reads

The rational counterparts of `Chazelle/Hardening/Machine/Outcome.lean` (`StepResult`, `step₂`)
and `Chazelle/Hardening/Machine/Guarded.lean` (`stepG`, `SafeRun`):

* `QStepResult` (`cont c | halted c | fault r`, with the same `FaultReason`s) and its embedding
  `QStepResult.toStepResult`;
* computable `qstep₂` and `qstepG` (`readX`/`readY` of a vertex number `≥ n` is the fault
  `inputOutOfRange i`), parametrised versions `qstep₂With`, `qstepGWith` (program/input lookup
  supplied, so that the executor can use arrays);
* **simulation**: `qstep₂_toStepResult : (qstep₂ prog P c).toStepResult =
  step₂ prog P.toPolygon (toConfig c)` and `qstepG_toStepResult : (qstepG prog P c).toStepResult =
  stepG prog P.toPolygon (toConfig c)`; lifted to executions: `execWith_qstepG`;
* the fuel-bounded executor `qexecGOutcome prog P fuel : QOutcomeG` (`halted c t w`,
  `fault r c t`, `outOfFuel c t`; `t` counts transitions, the final `halt` included, as in
  `SucceedsExactlyWith`; `w` is the largest natural word written) and
  `qexecG prog P fuel : Option (ℕ × List Triangle × ℕ)`;
* **soundness and completeness against `SafeRun`**:
  `qexecG_sound`, `qexecG_complete`, `safeRun_iff_qexecG : SafeRun prog P.toPolygon W S out ↔
  ∃ t w, qexecG prog P S = some (t, out, w) ∧ w ≤ W`, and `checkSafeRun_iff`;
* faults are reported faithfully: `qexecGOutcome_fault` (a reported fault `r` after `t`
  transitions is the state `fault r` of the guarded real machine after `t + 1` transitions).
-/

namespace Chazelle

namespace Hardening

namespace Rational

open Std Exec

@[expose] public section

/-! ## Rational step results -/

/-- The rational analogue of `StepResult`. -/
inductive QStepResult : Type
  /-- Running; the next configuration is `c`. -/
  | cont (c : QConfig)
  /-- `halt` was executed in configuration `c`; terminal. -/
  | halted (c : QConfig)
  /-- A fault; terminal. -/
  | fault (r : FaultReason)

namespace QStepResult

/-- The embedding into real step results. -/
noncomputable def toStepResult : QStepResult → StepResult
  | cont c => .cont (toConfig c)
  | halted c => .halted (toConfig c)
  | fault r => .fault r

@[simp] theorem toStepResult_cont (c : QConfig) : (cont c).toStepResult = .cont (toConfig c) := rfl
@[simp] theorem toStepResult_halted (c : QConfig) :
    (halted c).toStepResult = .halted (toConfig c) := rfl
@[simp] theorem toStepResult_fault (r : FaultReason) : (fault r).toStepResult = .fault r := rfl

/-- Word bound of a rational state (faults are never bounded, as in `StepResult.Bounded`). -/
def QBounded (W : ℕ) : QStepResult → Prop
  | cont c => QWordsBounded W c
  | halted c => QWordsBounded W c
  | fault _ => False

theorem bounded_toStepResult (W : ℕ) (s : QStepResult) :
    s.toStepResult.Bounded W ↔ s.QBounded W := by
  cases s <;> rfl

end QStepResult

/-! ## The steps -/

/-- Turn the `Option` result of a non-`halt` instruction into a step result (`none` can only
be a division by zero there). -/
def ofStepOpt : Option QConfig → QStepResult
  | some c' => .cont c'
  | none => .fault .divByZero

/-- One explicit-outcome step, program and input lookups supplied. -/
def qstep₂With (fetch : ℕ → Option Instr) (size : ℕ) (vtx : ℕ → ℚ × ℚ) (c : QConfig) :
    QStepResult :=
  match fetch c.pc with
  | none => .fault .pcOutOfRange
  | some .halt => .halted c
  | some _ => ofStepOpt (stepWith fetch size vtx c)

/-- One guarded step, program and input lookups supplied: a `readX`/`readY` of vertex number
`i ≥ size` faults with `inputOutOfRange i`. -/
def qstepGWith (fetch : ℕ → Option Instr) (size : ℕ) (vtx : ℕ → ℚ × ℚ) (c : QConfig) :
    QStepResult :=
  match fetch c.pc with
  | some (.readX _ a) =>
      if c.nr a < size then qstep₂With fetch size vtx c else .fault (.inputOutOfRange (c.nr a))
  | some (.readY _ a) =>
      if c.nr a < size then qstep₂With fetch size vtx c else .fault (.inputOutOfRange (c.nr a))
  | _ => qstep₂With fetch size vtx c

/-- The explicit-outcome rational step of `prog` on `P`. -/
def qstep₂ (prog : Program) (P : QPolygon) (c : QConfig) : QStepResult :=
  qstep₂With (listFetch prog) P.vertices.length (listVtx P.vertices) c

/-- The guarded rational step of `prog` on `P`. -/
def qstepG (prog : Program) (P : QPolygon) (c : QConfig) : QStepResult :=
  qstepGWith (listFetch prog) P.vertices.length (listVtx P.vertices) c

/-! ## Step simulation -/

theorem ofStepOpt_toStepResult {prog : Program} {P : QPolygon} {c : QConfig} {ins : Instr}
    (hp : prog[c.pc]? = some ins) (hne : ins ≠ .halt) :
    (ofStepOpt (qstep prog P c)).toStepResult = step₂ prog P.toPolygon (toConfig c) := by
  rcases hs : qstep prog P c with _ | c'
  · have h1 : step prog P.toPolygon (toConfig c) = none := by rw [step_toConfig, hs]; rfl
    rw [step_eq_cont?] at h1
    rcases h2 : step₂ prog P.toPolygon (toConfig c) with d | d | r
    · rw [h2] at h1; cases h1
    · obtain ⟨hh, -⟩ := step₂_eq_halted_iff.mp h2
      simp only [AtHalt, toConfig_pc, hp, Option.some.injEq] at hh
      exact absurd hh hne
    · rcases step₂_eq_fault_iff.mp h2 with ⟨-, hn⟩ | ⟨rfl, -⟩
      · simp only [toConfig_pc, hp] at hn; cases hn
      · rfl
  · have h1 : step prog P.toPolygon (toConfig c) = some (toConfig c') := by
      rw [step_toConfig, hs]; rfl
    rw [step_eq_some_iff] at h1
    rw [h1]; rfl

/-- **Explicit-outcome simulation.** -/
theorem qstep₂_toStepResult (prog : Program) (P : QPolygon) (c : QConfig) :
    (qstep₂ prog P c).toStepResult = step₂ prog P.toPolygon (toConfig c) := by
  unfold qstep₂ qstep₂With
  have hpc : (toConfig c).pc = c.pc := rfl
  rcases hp : prog[c.pc]? with _ | ins
  · have : listFetch prog c.pc = none := hp
    rw [this]
    exact (step₂_of_none (by rw [hpc]; exact hp)).symm
  · have : listFetch prog c.pc = some ins := hp
    rw [this]
    cases ins
    case halt =>
      exact (step₂_of_halt (by simp only [AtHalt, hpc, hp])).symm
    all_goals exact ofStepOpt_toStepResult hp (by simp)

/-- **Guarded simulation.**  The guarded rational step is the guarded real step on embedded
data (with the same fault reasons). -/
theorem qstepG_toStepResult (prog : Program) (P : QPolygon) (c : QConfig) :
    (qstepG prog P c).toStepResult = stepG prog P.toPolygon (toConfig c) := by
  unfold qstepG qstepGWith stepG
  have hpc : (toConfig c).pc = c.pc := rfl
  have hn : P.toPolygon.n = P.vertices.length := QPolygon.toPolygon_n P
  rw [hpc, hn]
  have hf : listFetch prog c.pc = prog[c.pc]? := rfl
  rw [hf]
  rcases hp : prog[c.pc]? with _ | ins
  · exact qstep₂_toStepResult prog P c
  · cases ins
    case readX r a =>
      simp only [toConfig_nreg]
      by_cases h : c.nr a < P.vertices.length
      · simp only [h, ↓reduceIte]; exact qstep₂_toStepResult prog P c
      · simp only [h, ↓reduceIte]; rfl
    case readY r a =>
      simp only [toConfig_nreg]
      by_cases h : c.nr a < P.vertices.length
      · simp only [h, ↓reduceIte]; exact qstep₂_toStepResult prog P c
      · simp only [h, ↓reduceIte]; rfl
    all_goals exact qstep₂_toStepResult prog P c

/-- A continuing step is a step of the `Option`-valued interpreter. -/
theorem qstep₂With_cont {fetch : ℕ → Option Instr} {size : ℕ} {vtx : ℕ → ℚ × ℚ}
    {c c' : QConfig} (h : qstep₂With fetch size vtx c = .cont c') :
    stepWith fetch size vtx c = some c' := by
  unfold qstep₂With at h
  split at h
  · cases h
  · cases h
  · unfold ofStepOpt at h
    split at h
    · cases h; assumption
    · cases h

theorem qstepGWith_cont {fetch : ℕ → Option Instr} {size : ℕ} {vtx : ℕ → ℚ × ℚ}
    {c c' : QConfig} (h : qstepGWith fetch size vtx c = .cont c') :
    stepWith fetch size vtx c = some c' := by
  unfold qstepGWith at h
  split at h
  · split at h
    · exact qstep₂With_cont h
    · cases h
  · split at h
    · exact qstep₂With_cont h
    · cases h
  · exact qstep₂With_cont h

theorem qstep₂With_halted {fetch : ℕ → Option Instr} {size : ℕ} {vtx : ℕ → ℚ × ℚ}
    {c c' : QConfig} (h : qstep₂With fetch size vtx c = .halted c') : c' = c := by
  unfold qstep₂With at h
  split at h
  · cases h
  · cases h; rfl
  · unfold ofStepOpt at h
    split at h <;> cases h

theorem qstepGWith_halted {fetch : ℕ → Option Instr} {size : ℕ} {vtx : ℕ → ℚ × ℚ}
    {c c' : QConfig} (h : qstepGWith fetch size vtx c = .halted c') : c' = c := by
  unfold qstepGWith at h
  split at h
  · split at h
    · exact qstep₂With_halted h
    · cases h
  · split at h
    · exact qstep₂With_halted h
    · cases h
  · exact qstep₂With_halted h

/-! ## Small-step executions over rational states -/

/-- One transition (only running states have one). -/
def qnextWith (f : QConfig → QStepResult) : QStepResult → Option QStepResult
  | .cont c => some (f c)
  | .halted _ => none
  | .fault _ => none

/-- Exactly `t` transitions. -/
def qexecWith (f : QConfig → QStepResult) : ℕ → QStepResult → Option QStepResult
  | 0, s => some s
  | t + 1, s => (qnextWith f s).bind (qexecWith f t)

/-- Executions correspond under the embedding, for any pair of simulating step functions. -/
theorem execWith_toStepResult {f : QConfig → QStepResult} {F : Config → StepResult}
    (hsim : ∀ c, (f c).toStepResult = F (toConfig c)) :
    ∀ (t : ℕ) (s : QStepResult),
      execWith F t s.toStepResult = (qexecWith f t s).map QStepResult.toStepResult
  | 0, s => rfl
  | t + 1, s => by
    cases s with
    | cont c =>
      simp only [QStepResult.toStepResult_cont, execWith_succ_cont, qexecWith, qnextWith,
        Option.bind_some]
      rw [← hsim c]
      exact execWith_toStepResult hsim t (f c)
    | halted c => rfl
    | fault r => rfl

theorem qexecWith_add (f : QConfig → QStepResult) (a b : ℕ) (s : QStepResult) :
    qexecWith f (a + b) s = (qexecWith f a s).bind (qexecWith f b) := by
  induction a generalizing s with
  | zero => rw [Nat.zero_add]; rfl
  | succ a ih =>
    rw [Nat.succ_add]
    show (qnextWith f s).bind (qexecWith f (a + b)) =
      ((qnextWith f s).bind (qexecWith f a)).bind (qexecWith f b)
    rw [Option.bind_assoc]
    cases qnextWith f s with
    | none => rfl
    | some s₁ => simp [ih]

/-- Nothing follows a halted state. -/
theorem qexecWith_after_halted {f : QConfig → QStepResult} {t i : ℕ} {s : QStepResult}
    {c : QConfig} (h : qexecWith f t s = some (.halted c)) (hi : t < i) :
    qexecWith f i s = none := by
  obtain ⟨d, rfl⟩ : ∃ d, i = t + (d + 1) := ⟨i - t - 1, by omega⟩
  rw [qexecWith_add, h]; rfl

/-! ## The fuel-bounded executor -/

/-- The result of a fuel-bounded guarded run.  `t` counts transitions (the final `halt`
included, as in `SucceedsExactlyWith`); `w` is the largest natural word written. -/
inductive QOutcomeG : Type
  /-- `halt` was executed; `t` transitions in all, final configuration `c`. -/
  | halted (c : QConfig) (t w : ℕ)
  /-- The transition from the running configuration `c`, after `t` transitions, faulted. -/
  | fault (r : FaultReason) (c : QConfig) (t : ℕ)
  /-- The fuel ran out in the running configuration `c` after `t` transitions. -/
  | outOfFuel (c : QConfig) (t : ℕ)

/-- Run at most `fuel` transitions of `f` from the running configuration `c`, having already
made `t` transitions with largest natural write `w`; `wr c` is the natural value written by the
transition from `c`. -/
def loopG (f : QConfig → QStepResult) (wr : QConfig → ℕ) :
    ℕ → QConfig → ℕ → ℕ → QOutcomeG
  | 0, c, t, _ => .outOfFuel c t
  | fuel + 1, c, t, w =>
    match f c with
    | .cont c' => loopG f wr fuel c' (t + 1) (max w (wr c))
    | .halted c' => .halted c' (t + 1) w
    | .fault r => .fault r c t

section loop

variable {f : QConfig → QStepResult} {wr : QConfig → ℕ}

/-- Soundness of the loop. -/
theorem loopG_halted
    (hA : ∀ {c c' : QConfig} {W : ℕ}, f c = .cont c' → QWordsBounded W c → wr c ≤ W →
      QWordsBounded W c')
    (hC : ∀ {c c' : QConfig}, f c = .halted c' → c' = c) :
    ∀ (fuel : ℕ) (c : QConfig) (t w : ℕ) (c' : QConfig) (t' w' : ℕ),
      loopG f wr fuel c t w = .halted c' t' w' →
      ∃ j, t' = t + j ∧ j ≤ fuel ∧ qexecWith f j (.cont c) = some (.halted c') ∧ w ≤ w' ∧
        ∀ W, w' ≤ W → QWordsBounded W c →
          ∀ i, i ≤ j → ∃ s, qexecWith f i (.cont c) = some s ∧ s.QBounded W := by
  intro fuel
  induction fuel with
  | zero => intro c t w c' t' w' h; cases h
  | succ fu ih =>
    intro c t w c' t' w' h
    simp only [loopG] at h
    split at h
    · rename_i c₁ hs
      obtain ⟨j, hk, hj, hr, hww, hW⟩ := ih c₁ (t + 1) _ c' t' w' h
      refine ⟨j + 1, by omega, by omega, ?_, Nat.le_trans (Nat.le_max_left _ _) hww, ?_⟩
      · simp [qexecWith, qnextWith, hs, hr]
      · intro W hW' hc i hi
        cases i with
        | zero => exact ⟨.cont c, rfl, hc⟩
        | succ i =>
          have hmax : max w (wr c) ≤ W := Nat.le_trans hww hW'
          have hc₁ := hA hs hc (Nat.le_trans (Nat.le_max_right _ _) hmax)
          obtain ⟨s, h1, h2⟩ := hW W hW' hc₁ i (by omega)
          exact ⟨s, by simp [qexecWith, qnextWith, hs, h1], h2⟩
    · rename_i c₁ hs
      have e := hC hs
      subst e
      injection h with h1 h2 h3
      subst h1 h2 h3
      refine ⟨1, by omega, by omega, by simp [qexecWith, qnextWith, hs], le_rfl, ?_⟩
      intro W _ hc i hi
      rcases Nat.lt_or_ge i 1 with h0 | h0
      · obtain rfl : i = 0 := by omega
        exact ⟨.cont c₁, rfl, hc⟩
      · obtain rfl : i = 1 := by omega
        exact ⟨.halted c₁, by simp [qexecWith, qnextWith, hs], hc⟩
    · cases h

/-- Completeness of the loop. -/
theorem loopG_of_qexecWith :
    ∀ (j fuel : ℕ) (c c' : QConfig) (t w : ℕ), j ≤ fuel →
      qexecWith f j (.cont c) = some (.halted c') →
      ∃ w', loopG f wr fuel c t w = .halted c' (t + j) w' := by
  intro j
  induction j with
  | zero => intro fuel c c' t w _ h; cases h
  | succ j ih =>
    intro fuel c c' t w hj h
    obtain ⟨fu, rfl⟩ : ∃ fu, fuel = fu + 1 := ⟨fuel - 1, by omega⟩
    simp only [qexecWith, qnextWith, Option.bind_some] at h
    simp only [loopG]
    rcases hs : f c with c₁ | c₁ | r
    · rw [hs] at h
      obtain ⟨w', hw'⟩ := ih fu c₁ c' (t + 1) (max w (wr c)) (by omega) h
      refine ⟨w', ?_⟩
      dsimp only
      rw [hw']; congr 1; omega
    · rw [hs] at h
      cases j with
      | zero => cases h; exact ⟨w, rfl⟩
      | succ j => simp [qexecWith, qnextWith] at h
    · rw [hs] at h
      cases j with
      | zero => cases h
      | succ j => simp [qexecWith, qnextWith] at h

/-- Exactness of the reported word. -/
theorem loopG_word_le
    (hB : ∀ {c c' : QConfig} {W : ℕ}, f c = .cont c' → QWordsBounded W c' → wr c ≤ W) {W : ℕ} :
    ∀ (fuel : ℕ) (c : QConfig) (t w : ℕ) (c' : QConfig) (t' w' : ℕ),
      loopG f wr fuel c t w = .halted c' t' w' → w ≤ W →
      (∀ i c'', qexecWith f i (.cont c) = some (.cont c'') → QWordsBounded W c'') → w' ≤ W := by
  intro fuel
  induction fuel with
  | zero => intro c t w c' t' w' h; cases h
  | succ fu ih =>
    intro c t w c' t' w' h hw hall
    simp only [loopG] at h
    split at h
    · rename_i c₁ hs
      refine ih c₁ (t + 1) _ c' t' w' h ?_ ?_
      · exact max_le hw (hB hs (hall 1 c₁ (by simp [qexecWith, qnextWith, hs])))
      · intro i c'' hi
        exact hall (i + 1) c'' (by simp [qexecWith, qnextWith, hs, hi])
    · cases h; exact hw
    · cases h

/-- A reported fault is the state reached after one more transition. -/
theorem loopG_fault :
    ∀ (fuel : ℕ) (c : QConfig) (t w : ℕ) (r : FaultReason) (c' : QConfig) (t' : ℕ),
      loopG f wr fuel c t w = .fault r c' t' →
      ∃ j, t' = t + j ∧ qexecWith f j (.cont c) = some (.cont c') ∧
        qexecWith f (j + 1) (.cont c) = some (.fault r) := by
  intro fuel
  induction fuel with
  | zero => intro c t w r c' t' h; cases h
  | succ fu ih =>
    intro c t w r c' t' h
    simp only [loopG] at h
    split at h
    · rename_i c₁ hs
      obtain ⟨j, hk, h1, h2⟩ := ih c₁ (t + 1) _ r c' t' h
      exact ⟨j + 1, by omega, by simp [qexecWith, qnextWith, hs, h1],
        by simp [qexecWith, qnextWith, hs] at h2 ⊢; exact h2⟩
    · cases h
    · rename_i r' hs
      cases h
      exact ⟨0, rfl, rfl, by simp [qexecWith, qnextWith, hs]⟩

end loop

/-- The guarded fuel-bounded run of `prog` on `P` from the initial configuration (program and
input looked up in arrays). -/
def qexecGOutcome (prog : Program) (P : QPolygon) (fuel : ℕ) : QOutcomeG :=
  let progA := prog.toArray
  let PA := P.vertices.toArray
  loopG (qstepGWith (fun i => progA[i]?) PA.size (fun i => PA.getD i (0, 0)))
    (nWrite (fun i => progA[i]?) PA.size) fuel qinit 0 0

/-- `some (t, out, w)` when the guarded run reaches `halt` after exactly `t ≤ fuel`
transitions (the final `halt` included), with output `out` and largest natural word `w`;
`none` on a fault or when the fuel runs out. -/
def qexecG (prog : Program) (P : QPolygon) (fuel : ℕ) : Option (ℕ × List Polygon.Triangle × ℕ) :=
  match qexecGOutcome prog P fuel with
  | .halted c t w => some (t, c.output, w)
  | _ => none

/-- The array lookups agree with the list lookups. -/
theorem qexecGOutcome_eq (prog : Program) (P : QPolygon) (fuel : ℕ) :
    qexecGOutcome prog P fuel =
      loopG (qstepG prog P) (nWrite (listFetch prog) P.vertices.length) fuel qinit 0 0 := by
  have h1 : (fun i => prog.toArray[i]?) = listFetch prog := by
    funext i; simp [listFetch]
  have h2 : (fun i => P.vertices.toArray.getD i (0, 0)) = listVtx P.vertices := by
    funext i; simp [listVtx, Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD]
  simp only [qexecGOutcome, List.size_toArray, h1, h2]
  rfl

/-! ## Soundness and completeness against `SafeRun` -/

section safe

variable {prog : Program} {P : QPolygon}

theorem execWith_stepG_toStepResult (t : ℕ) (s : QStepResult) :
    execWith (stepG prog P.toPolygon) t s.toStepResult =
      (qexecWith (qstepG prog P) t s).map QStepResult.toStepResult :=
  execWith_toStepResult (qstepG_toStepResult prog P) t s

/-- Guarded executions from the initial configuration correspond. -/
theorem execWith_qstepG (t : ℕ) :
    execWith (stepG prog P.toPolygon) t (.cont initConfig) =
      (qexecWith (qstepG prog P) t (.cont qinit)).map QStepResult.toStepResult := by
  rw [← toConfig_qinit]; exact execWith_stepG_toStepResult t (.cont qinit)

private theorem hA {c c' : QConfig} {W : ℕ} (h : qstepG prog P c = .cont c')
    (hc : QWordsBounded W c) (hw : nWrite (listFetch prog) P.vertices.length c ≤ W) :
    QWordsBounded W c' :=
  stepWith_words (qstepGWith_cont h) hc hw

private theorem hB {c c' : QConfig} {W : ℕ} (h : qstepG prog P c = .cont c')
    (hc : QWordsBounded W c') : nWrite (listFetch prog) P.vertices.length c ≤ W :=
  nWrite_le_of_stepWith (qstepGWith_cont h) hc

private theorem hC {c c' : QConfig} (h : qstepG prog P c = .halted c') : c' = c :=
  qstepGWith_halted h

/-- **Soundness of `qexecG`.**  A reported halting run is a successful run of the guarded real
machine on the embedded polygon, of exact cost `t ≤ fuel`, with natural words bounded by the
reported `w` (indeed by any `W ≥ w`) in every state, and output `out`. -/
theorem qexecG_sound {fuel t w : ℕ} {out : List Polygon.Triangle}
    (h : qexecG prog P fuel = some (t, out, w)) {W : ℕ} (hW : w ≤ W) :
    t ≤ fuel ∧ SucceedsExactlyWith (stepG prog P.toPolygon) W t out := by
  unfold qexecG at h
  rw [qexecGOutcome_eq] at h
  split at h
  · rename_i c t₀ w₀ hrun
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    obtain ⟨j, hj, hjf, hr, -, hb⟩ :=
      loopG_halted (fun h hc hw => hA h hc hw) (fun h => hC h) _ _ _ _ _ _ _ hrun
    simp only [Nat.zero_add] at hj
    subst hj
    refine ⟨hjf, fun i hi => ?_, toConfig c, ?_, rfl⟩
    · obtain ⟨s, hs, hsb⟩ := hb W hW (by simp [qinit, initQConfig, QWordsBounded, QConfig.nr,
        QConfig.nm]) i hi
      exact ⟨s.toStepResult, by rw [execWith_qstepG, hs]; rfl,
        (QStepResult.bounded_toStepResult W s).2 hsb⟩
    · rw [execWith_qstepG, hr]; rfl
  all_goals cases h

/-- A reported halting run is a safe run with step budget `t` and word bound `w`. -/
theorem safeRun_of_qexecG {fuel t w : ℕ} {out : List Polygon.Triangle}
    (h : qexecG prog P fuel = some (t, out, w)) : SafeRun prog P.toPolygon w t out :=
  ⟨t, le_rfl, (qexecG_sound h le_rfl).2⟩

/-- **Completeness of `qexecG`.**  A successful guarded real run of exact cost `t ≤ fuel` is
reported by `qexecG`, with the same output and a word `w ≤ W`. -/
theorem qexecG_complete {fuel t W : ℕ} {out : List Polygon.Triangle}
    (h : SucceedsExactlyWith (stepG prog P.toPolygon) W t out) (ht : t ≤ fuel) :
    ∃ w, qexecG prog P fuel = some (t, out, w) ∧ w ≤ W := by
  obtain ⟨hb, c, hc, ho⟩ := h
  rw [execWith_qstepG, Option.map_eq_some_iff] at hc
  obtain ⟨s, hs, hse⟩ := hc
  cases s with
  | cont _ => cases hse
  | fault _ => cases hse
  | halted cq =>
    simp only [QStepResult.toStepResult_halted, StepResult.halted.injEq] at hse
    subst hse
    obtain ⟨w', hw'⟩ := loopG_of_qexecWith (wr := nWrite (listFetch prog) P.vertices.length)
      t fuel qinit cq 0 0 ht hs
    have hall : ∀ i c'', qexecWith (qstepG prog P) i (.cont qinit) = some (.cont c'') →
        QWordsBounded W c'' := by
      intro i c'' hi
      rcases Nat.lt_or_ge t i with hti | hit
      · rw [qexecWith_after_halted hs hti] at hi; cases hi
      · obtain ⟨s', hs', hsb⟩ := hb i hit
        rw [execWith_qstepG, hi] at hs'
        cases hs'
        exact hsb
    have hle := loopG_word_le (fun h hc => hB h hc) _ _ _ _ _ _ _ hw' (Nat.zero_le W) hall
    refine ⟨w', ?_, hle⟩
    simp only [qexecG, qexecGOutcome_eq, hw', Nat.zero_add]
    rw [← ho]; rfl

/-- **`SafeRun` on rational inputs is decided by `qexecG`.** -/
theorem safeRun_iff_qexecG {W S : ℕ} {out : List Polygon.Triangle} :
    SafeRun prog P.toPolygon W S out ↔ ∃ t w, qexecG prog P S = some (t, out, w) ∧ w ≤ W := by
  constructor
  · rintro ⟨t, ht, h⟩
    obtain ⟨w, hw, hwW⟩ := qexecG_complete h ht
    exact ⟨t, w, hw, hwW⟩
  · rintro ⟨t, w, h, hwW⟩
    obtain ⟨ht, hs⟩ := qexecG_sound h hwW
    exact ⟨t, ht, hs⟩

/-- A computable check of `SafeRun prog P.toPolygon W S out`. -/
def checkSafeRun (prog : Program) (P : QPolygon) (W S : ℕ) (out : List Polygon.Triangle) :
    Bool :=
  match qexecG prog P S with
  | some (_, out', w) => decide (out' = out) && decide (w ≤ W)
  | none => false

theorem checkSafeRun_iff {W S : ℕ} {out : List Polygon.Triangle} :
    checkSafeRun prog P W S out = true ↔ SafeRun prog P.toPolygon W S out := by
  rw [safeRun_iff_qexecG]
  unfold checkSafeRun
  cases h : qexecG prog P S with
  | none => simp
  | some r =>
    obtain ⟨t, out', w⟩ := r
    simp only [Bool.and_eq_true, decide_eq_true_eq, Option.some.injEq, Prod.mk.injEq]
    constructor
    · rintro ⟨rfl, h2⟩
      exact ⟨t, w, ⟨rfl, rfl, rfl⟩, h2⟩
    · rintro ⟨t', w', ⟨rfl, rfl, rfl⟩, h2⟩
      exact ⟨rfl, h2⟩

/-- **Faults are reported faithfully.**  If the executor reports the fault `r` after `t`
transitions in configuration `c`, then the guarded real machine on the embedded polygon is in
the running configuration `toConfig c` after `t` transitions and in the state `fault r` after
`t + 1`. -/
theorem qexecGOutcome_fault {fuel t : ℕ} {r : FaultReason} {c : QConfig}
    (h : qexecGOutcome prog P fuel = .fault r c t) :
    execWith (stepG prog P.toPolygon) t (.cont initConfig) = some (.cont (toConfig c)) ∧
      execWith (stepG prog P.toPolygon) (t + 1) (.cont initConfig) = some (.fault r) := by
  rw [qexecGOutcome_eq] at h
  obtain ⟨j, hj, h1, h2⟩ := loopG_fault _ _ _ _ _ _ _ h
  simp only [Nat.zero_add] at hj
  subst hj
  refine ⟨?_, ?_⟩
  · rw [execWith_qstepG, h1]; rfl
  · rw [execWith_qstepG, h2]; rfl

end safe

end

end Rational

end Hardening

end Chazelle
