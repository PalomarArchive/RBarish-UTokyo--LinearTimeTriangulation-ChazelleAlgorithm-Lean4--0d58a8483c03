module

public import Chazelle.Machine.Basic

/-!
# Step outcomes `continue | halted | fault`

The specification (`Chazelle/Spec.lean`) describes one machine step by
`step : Program → Polygon → Config → Option Config`, where `none` covers three different
situations: the program counter is outside the program, a division by zero, and the `halt`
instruction.  The successful runs are then singled out by `RunsWithin`, which separately
requires the last configuration to sit at a `halt` and charges one extra unit for it.

This file makes the three outcomes explicit and proves that nothing changes:

* `FaultReason`: `pcOutOfRange`, `divByZero`, and `inputOutOfRange i` (the latter is only
  produced by the guarded semantics of `Chazelle/Hardening/Machine/Guarded.lean`);
* `StepResult`: `cont c` (the machine is running and its configuration is `c`),
  `halted c` (the machine executed `halt` in configuration `c`; this is a terminal state),
  `fault r` (terminal);
* `step₂ prog P c : StepResult`, written out instruction by instruction;
* the small-step machine over states `StepResult`, for any instruction semantics
  `f : Config → StepResult`: `nextWith f` (one transition; **terminal states have no
  transitions**, `nextWith_halted`, `nextWith_fault`) and `execWith f t` (exactly `t`
  transitions).  **Cost convention:** every transition costs one unit.  In particular the
  final `halt` is the transition `cont c ⟶ halted c`, and it costs exactly one unit
  (`execWith_step₂_halt`); a halted state is never charged again because it has no
  transitions;
* `SucceedsExactlyWith f W t out`: from `cont initConfig`, exactly `t` transitions reach
  `halted c` with `c.output = out`, and every state reached on the way (including the final
  halted one) is word-bounded by `W`; `SucceedsWithinWith f W steps out` allows any `t ≤ steps`;
* `RunsExactly prog P W k out`: the spec-side notion "`k` instructions, then at `halt`",
  with `runsWithin_iff_runsExactly : RunsWithin … steps out ↔ ∃ k, k + 1 ≤ steps ∧ RunsExactly … k out`.

Main results:

* `step_eq_cont?` : `step prog P c = (step₂ prog P c).cont?` (the old step is the `cont` part);
* `step₂_eq_halted_iff`, `step₂_eq_fault_iff`: exactly when `halted`/`fault r` arise;
* `succeedsExactly₂_succ_iff` : `SucceedsExactly₂ prog P W (k + 1) out ↔ RunsExactly prog P W k out`
  (same output, same number of instructions, same word bounds; the `+ 1` is the final `halt`),
  `not_succeedsExactly₂_zero`;
* `runsWithin_iff_succeedsWithin₂` : `RunsWithin prog P W steps out ↔ SucceedsWithin₂ prog P W steps out`.
-/

namespace Chazelle

namespace Hardening

@[expose] public section

open Machine

/-! ### Faults and step results -/

/-- Why a step faults. -/
inductive FaultReason : Type
  /-- The program counter does not address an instruction of the program. -/
  | pcOutOfRange
  /-- A `divR` instruction with a zero divisor. -/
  | divByZero
  /-- A `readX`/`readY` of vertex number `index ≥ n` (guarded semantics only). -/
  | inputOutOfRange (index : ℕ)
  deriving DecidableEq, Repr

/-- The result of one step: the machine continues in configuration `c`, or it executed `halt`
in configuration `c` (successful termination), or it faulted. -/
inductive StepResult : Type
  /-- Running; the next configuration is `c`. -/
  | cont (c : Config)
  /-- `halt` was executed in configuration `c`; terminal. -/
  | halted (c : Config)
  /-- A fault; terminal. -/
  | fault (r : FaultReason)

namespace StepResult

/-- The configuration of a running state. -/
def cont? : StepResult → Option Config
  | cont c => some c
  | _ => none

/-- Halted and faulted states are terminal. -/
def IsTerminal : StepResult → Prop
  | cont _ => False
  | _ => True

/-- The natural-word bound of a state: the configuration of a running or a halted state is
`WordsBounded W`.  A faulted state carries no configuration and is never bounded (it never
occurs in a successful run anyway). -/
def Bounded (W : ℕ) : StepResult → Prop
  | cont c => WordsBounded W c
  | halted c => WordsBounded W c
  | fault _ => False

@[simp] theorem cont?_cont (c : Config) : (cont c).cont? = some c := rfl
@[simp] theorem cont?_halted (c : Config) : (halted c).cont? = none := rfl
@[simp] theorem cont?_fault (r : FaultReason) : (fault r).cont? = none := rfl

theorem cont?_eq_some_iff {s : StepResult} {c : Config} : s.cont? = some c ↔ s = cont c := by
  cases s <;> simp [cont?]

end StepResult

/-! ### The explicit step -/

/-- One step of `prog` on input `P` from configuration `c`, with explicit outcome.  This is the
semantics of `Chazelle.step` (`Chazelle/Spec.lean`) with the three kinds of `none` told apart:
`fault pcOutOfRange` when `prog[c.pc]?` is `none`, `halted c` at a `halt` instruction,
`fault divByZero` at a `divR` with zero divisor; every other instruction continues. -/
noncomputable def step₂ (prog : Program) (P : Polygon) (c : Config) : StepResult :=
  match prog[c.pc]? with
  | none => .fault .pcOutOfRange
  | some ins =>
    match ins with
    | .halt => .halted c
    | .inputSize r => .cont { c with pc := c.pc + 1, nreg := upd c.nreg r P.n }
    | .constN r k => .cont { c with pc := c.pc + 1, nreg := upd c.nreg r k }
    | .copyN r a => .cont { c with pc := c.pc + 1, nreg := upd c.nreg r (c.nreg a) }
    | .addN r a b => .cont { c with pc := c.pc + 1, nreg := upd c.nreg r (c.nreg a + c.nreg b) }
    | .subN r a b => .cont { c with pc := c.pc + 1, nreg := upd c.nreg r (c.nreg a - c.nreg b) }
    | .loadN r a => .cont { c with pc := c.pc + 1, nreg := upd c.nreg r (c.nmem (c.nreg a)) }
    | .storeN a r => .cont { c with pc := c.pc + 1, nmem := upd c.nmem (c.nreg a) (c.nreg r) }
    | .constR r z => .cont { c with pc := c.pc + 1, rreg := upd c.rreg r (z : ℝ) }
    | .copyR r a => .cont { c with pc := c.pc + 1, rreg := upd c.rreg r (c.rreg a) }
    | .addR r a b => .cont { c with pc := c.pc + 1, rreg := upd c.rreg r (c.rreg a + c.rreg b) }
    | .subR r a b => .cont { c with pc := c.pc + 1, rreg := upd c.rreg r (c.rreg a - c.rreg b) }
    | .mulR r a b => .cont { c with pc := c.pc + 1, rreg := upd c.rreg r (c.rreg a * c.rreg b) }
    | .divR r a b =>
        if c.rreg b = 0 then .fault .divByZero
        else .cont { c with pc := c.pc + 1, rreg := upd c.rreg r (c.rreg a / c.rreg b) }
    | .loadR r a => .cont { c with pc := c.pc + 1, rreg := upd c.rreg r (c.rmem (c.nreg a)) }
    | .storeR a r => .cont { c with pc := c.pc + 1, rmem := upd c.rmem (c.nreg a) (c.rreg r) }
    | .readX r a => .cont { c with pc := c.pc + 1, rreg := upd c.rreg r (P.vtx (c.nreg a)).1 }
    | .readY r a => .cont { c with pc := c.pc + 1, rreg := upd c.rreg r (P.vtx (c.nreg a)).2 }
    | .jump l => .cont { c with pc := l }
    | .brLtN a b l => .cont { c with pc := if c.nreg a < c.nreg b then l else c.pc + 1 }
    | .brLtR a b l => .cont { c with pc := if c.rreg a < c.rreg b then l else c.pc + 1 }
    | .emit a b c' =>
        .cont { c with pc := c.pc + 1, output := c.output ++ [(c.nreg a, c.nreg b, c.nreg c')] }

section step₂
variable {prog : Program} {P : Polygon} {c : Config}

/-- The specification's `step` is exactly the `cont` part of `step₂`. -/
theorem step_eq_cont? (prog : Program) (P : Polygon) (c : Config) :
    step prog P c = (step₂ prog P c).cont? := by
  unfold step step₂
  rcases prog[c.pc]? with _ | ins
  · rfl
  · cases ins <;> try rfl
    case divR r a b => by_cases h : c.rreg b = 0 <;> simp [h, StepResult.cont?]

theorem step_eq_some_iff {c' : Config} : step prog P c = some c' ↔ step₂ prog P c = .cont c' := by
  rw [step_eq_cont?, StepResult.cont?_eq_some_iff]

theorem step₂_of_none (h : prog[c.pc]? = none) : step₂ prog P c = .fault .pcOutOfRange := by
  simp [step₂, h]

theorem step₂_of_halt (h : AtHalt prog c) : step₂ prog P c = .halted c := by
  simp [AtHalt] at h; simp [step₂, h]

/-- `halted` arises exactly at a `halt` instruction, and leaves the configuration unchanged. -/
theorem step₂_eq_halted_iff {d : Config} :
    step₂ prog P c = .halted d ↔ AtHalt prog c ∧ d = c := by
  constructor
  · intro h
    unfold step₂ at h
    rcases hp : prog[c.pc]? with _ | ins
    · rw [hp] at h; cases h
    · rw [hp] at h
      cases ins <;> simp at h
      case halt => exact ⟨hp, h.symm⟩
      case divR r a b => split at h <;> cases h
  · rintro ⟨h, rfl⟩; exact step₂_of_halt h

/-- Faults arise exactly from an invalid fetch or a division by zero; `step₂` never reports an
input fault. -/
theorem step₂_eq_fault_iff {r : FaultReason} :
    step₂ prog P c = .fault r ↔
      (r = .pcOutOfRange ∧ prog[c.pc]? = none) ∨
      (r = .divByZero ∧ ∃ x a b, prog[c.pc]? = some (.divR x a b) ∧ c.rreg b = 0) := by
  constructor
  · intro h
    unfold step₂ at h
    rcases hp : prog[c.pc]? with _ | ins
    · rw [hp] at h; cases h; exact Or.inl ⟨rfl, rfl⟩
    · rw [hp] at h
      cases ins <;> simp at h
      case divR x a b =>
        split at h
        · cases h; exact Or.inr ⟨rfl, x, a, b, rfl, by assumption⟩
        · cases h
  · rintro (⟨rfl, h⟩ | ⟨rfl, x, a, b, h, hb⟩)
    · exact step₂_of_none h
    · simp [step₂, h, hb]

theorem step₂_ne_inputOutOfRange (i : ℕ) : step₂ prog P c ≠ .fault (.inputOutOfRange i) := by
  intro h
  rcases step₂_eq_fault_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> cases h1

end step₂

/-! ### The small-step machine over `StepResult` states -/

/-- One transition of the machine whose instruction semantics is `f`.  Only a running state
`cont c` has a successor, namely `f c`; **halted and faulted states have no transitions**.
Each transition costs one unit of time. -/
def nextWith (f : Config → StepResult) : StepResult → Option StepResult
  | .cont c => some (f c)
  | .halted _ => none
  | .fault _ => none

/-- Exactly `t` transitions (cost `t`); `none` if a terminal state is reached earlier. -/
def execWith (f : Config → StepResult) : ℕ → StepResult → Option StepResult
  | 0, s => some s
  | t + 1, s => (nextWith f s).bind (execWith f t)

section execWith
variable {f : Config → StepResult}

@[simp] theorem nextWith_cont (c : Config) : nextWith f (.cont c) = some (f c) := rfl
/-- No transition from a halted state. -/
@[simp] theorem nextWith_halted (c : Config) : nextWith f (.halted c) = none := rfl
/-- No transition from a faulted state. -/
@[simp] theorem nextWith_fault (r : FaultReason) : nextWith f (.fault r) = none := rfl

theorem nextWith_eq_none_iff {s : StepResult} : nextWith f s = none ↔ s.IsTerminal := by
  cases s <;> simp [StepResult.IsTerminal]

@[simp] theorem execWith_zero (s : StepResult) : execWith f 0 s = some s := rfl

theorem execWith_succ (t : ℕ) (s : StepResult) :
    execWith f (t + 1) s = (nextWith f s).bind (execWith f t) := rfl

@[simp] theorem execWith_succ_cont (t : ℕ) (c : Config) :
    execWith f (t + 1) (.cont c) = execWith f t (f c) := rfl

theorem execWith_add (a b : ℕ) (s : StepResult) :
    execWith f (a + b) s = (execWith f a s).bind (execWith f b) := by
  induction a generalizing s with
  | zero => simp
  | succ a ih =>
    rw [Nat.succ_add, execWith_succ, execWith_succ, Option.bind_assoc]
    cases nextWith f s with
    | none => rfl
    | some s₁ => simp [ih]

theorem execWith_succ_right (t : ℕ) (s : StepResult) :
    execWith f (t + 1) s = (execWith f t s).bind (nextWith f) := by
  rw [execWith_add]
  congr 1; funext s'; cases h : nextWith f s' <;> simp [execWith_succ, h]

/-- A terminal state cannot be extended by any transition. -/
theorem execWith_terminal {s : StepResult} (hs : s.IsTerminal) (t : ℕ) :
    execWith f (t + 1) s = none := by
  rw [execWith_succ, nextWith_eq_none_iff.mpr hs, Option.bind_none]

theorem execWith_terminal_eq_some {s s' : StepResult} (hs : s.IsTerminal) {t : ℕ}
    (h : execWith f t s = some s') : t = 0 ∧ s' = s := by
  cases t with
  | zero => exact ⟨rfl, (Option.some.inj h).symm⟩
  | succ t => rw [execWith_terminal hs] at h; cases h

/-- Determinism: from a given state, the state after `t` transitions is unique. -/
theorem execWith_deterministic {t : ℕ} {s s₁ s₂ : StepResult} (h₁ : execWith f t s = some s₁)
    (h₂ : execWith f t s = some s₂) : s₁ = s₂ :=
  Option.some.inj (h₁.symm.trans h₂)

/-- If a state is reached after `t` transitions, every state before it is running. -/
theorem execWith_cont_of_lt {t i : ℕ} {s s' sᵢ : StepResult} (h : execWith f t s = some s')
    (hi : i < t) (hᵢ : execWith f i s = some sᵢ) : ¬ sᵢ.IsTerminal := by
  intro hT
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hi
  rw [show i + d + 1 = i + (d + 1) by omega, execWith_add, hᵢ, Option.bind_some,
    execWith_terminal hT] at h
  cases h

/-- Shorter executions of a successful execution succeed. -/
theorem execWith_isSome_of_le {t i : ℕ} {s s' : StepResult} (h : execWith f t s = some s')
    (hi : i ≤ t) : ∃ sᵢ, execWith f i s = some sᵢ := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hi
  rw [execWith_add, Option.bind_eq_some_iff] at h
  obtain ⟨sᵢ, h1, _⟩ := h
  exact ⟨sᵢ, h1⟩

/-- Running states reached by `execWith f` are the configurations reached by `run`, whenever
the `cont` part of `f` is the specification's `step`. -/
theorem execWith_cont_iff_run {prog : Program} {P : Polygon}
    (hf : ∀ c, (f c).cont? = step prog P c) :
    ∀ (i : ℕ) (c c' : Config), execWith f i (.cont c) = some (.cont c') ↔ run prog P i c = some c'
  | 0, c, c' => by simp
  | i + 1, c, c' => by
    rw [execWith_succ_cont, run_succ]
    rcases h : f c with d | d | r
    · have hs : step prog P c = some d := by rw [← hf, h]; rfl
      rw [hs, Option.bind_some]
      exact execWith_cont_iff_run hf i d c'
    · have hs : step prog P c = none := by rw [← hf, h]; rfl
      rw [hs, Option.bind_none]
      simp only [reduceCtorEq, iff_false]
      intro he
      obtain ⟨-, h2⟩ := execWith_terminal_eq_some (s := .halted d) trivial he
      cases h2
    · have hs : step prog P c = none := by rw [← hf, h]; rfl
      rw [hs, Option.bind_none]
      simp only [reduceCtorEq, iff_false]
      intro he
      obtain ⟨-, h2⟩ := execWith_terminal_eq_some (s := .fault r) trivial he
      cases h2

/-- Reaching a halted state in `k + 1` transitions: `k` transitions to a running state whose
step is `halted`. -/
theorem execWith_succ_eq_halted_iff {k : ℕ} {s : StepResult} {d : Config} :
    execWith f (k + 1) s = some (.halted d) ↔
      ∃ e, execWith f k s = some (.cont e) ∧ f e = .halted d := by
  rw [execWith_succ_right, Option.bind_eq_some_iff]
  constructor
  · rintro ⟨s', h1, h2⟩
    cases s' with
    | cont e => exact ⟨e, h1, Option.some.inj h2⟩
    | halted _ => cases h2
    | fault _ => cases h2
  · rintro ⟨e, h1, h2⟩
    exact ⟨_, h1, by simp [h2]⟩

end execWith

/-! ### Successful runs -/

/-- From `cont initConfig`, exactly `t` transitions (cost `t`, the final `halt` included) reach a
halted state whose output is `out`, and every state reached on the way, the final halted one
included, has its natural words bounded by `W`. -/
def SucceedsExactlyWith (f : Config → StepResult) (W t : ℕ) (out : List Polygon.Triangle) :
    Prop :=
  (∀ i, i ≤ t → ∃ s, execWith f i (.cont initConfig) = some s ∧ s.Bounded W) ∧
  ∃ c, execWith f t (.cont initConfig) = some (.halted c) ∧ c.output = out

/-- A successful run of cost at most `steps`. -/
def SucceedsWithinWith (f : Config → StepResult) (W steps : ℕ) (out : List Polygon.Triangle) :
    Prop :=
  ∃ t, t ≤ steps ∧ SucceedsExactlyWith f W t out

/-- Successful run of exact cost `t` for the explicit-outcome semantics `step₂`. -/
def SucceedsExactly₂ (prog : Program) (P : Polygon) (W t : ℕ) (out : List Polygon.Triangle) :
    Prop :=
  SucceedsExactlyWith (step₂ prog P) W t out

/-- Successful run of cost at most `steps` for the explicit-outcome semantics `step₂`. -/
def SucceedsWithin₂ (prog : Program) (P : Polygon) (W steps : ℕ) (out : List Polygon.Triangle) :
    Prop :=
  SucceedsWithinWith (step₂ prog P) W steps out

/-- Spec-side exact form of `RunsWithin`: the program executes exactly `k` instructions without
faulting and then sits at `halt` with output `out`, every configuration `run … i initConfig`,
`i ≤ k`, being `WordsBounded W`.  Its cost is `k + 1`. -/
def RunsExactly (prog : Program) (P : Polygon) (W k : ℕ) (out : List Polygon.Triangle) : Prop :=
  (∀ i, i ≤ k → ∃ c, run prog P i initConfig = some c ∧ WordsBounded W c) ∧
  ∃ c, run prog P k initConfig = some c ∧ AtHalt prog c ∧ c.output = out

theorem runsWithin_iff_runsExactly {prog : Program} {P : Polygon} {W steps : ℕ}
    {out : List Polygon.Triangle} :
    RunsWithin prog P W steps out ↔ ∃ k, k + 1 ≤ steps ∧ RunsExactly prog P W k out := by
  constructor
  · rintro ⟨k, hk, hb, hf⟩; exact ⟨k, hk, hb, hf⟩
  · rintro ⟨k, hk, hb, hf⟩; exact ⟨k, hk, hb, hf⟩

section succeeds
variable {prog : Program} {P : Polygon} {W : ℕ} {out : List Polygon.Triangle}

theorem cont?_step₂ (c : Config) : (step₂ prog P c).cont? = step prog P c :=
  (step_eq_cont? prog P c).symm

/-- Running states of the `step₂` machine are exactly the configurations reached by `run`. -/
theorem exec₂_cont_iff_run (i : ℕ) (c c' : Config) :
    execWith (step₂ prog P) i (.cont c) = some (.cont c') ↔ run prog P i c = some c' :=
  execWith_cont_iff_run cont?_step₂ i c c'

/-- **The final `halt` costs exactly one unit**: at a `halt`, one transition leads to the halted
state with the same configuration, after which there are no transitions. -/
theorem execWith_step₂_halt {c : Config} (h : AtHalt prog c) :
    execWith (step₂ prog P) 1 (.cont c) = some (.halted c) ∧
      ∀ t, execWith (step₂ prog P) (t + 2) (.cont c) = none := by
  refine ⟨by simp [step₂_of_halt h], fun t => ?_⟩
  rw [show t + 2 = (t + 1) + 1 by omega, execWith_succ_cont, step₂_of_halt h]
  exact execWith_terminal (s := .halted c) trivial t

/-- No successful run has cost `0`: the final `halt` is always charged. -/
theorem not_succeedsExactly₂_zero : ¬ SucceedsExactly₂ prog P W 0 out := by
  rintro ⟨-, c, h, -⟩
  cases h

/-- **Equivalence of the two semantics (exact form).**  A successful `step₂` run of cost `k + 1` is exactly a
spec run of `k` instructions ending at `halt`: same output, same word bounds. -/
theorem succeedsExactly₂_succ_iff {k : ℕ} :
    SucceedsExactly₂ prog P W (k + 1) out ↔ RunsExactly prog P W k out := by
  constructor
  · rintro ⟨hb, c, hc, ho⟩
    obtain ⟨e, he, hfe⟩ := execWith_succ_eq_halted_iff.mp hc
    obtain ⟨hhalt, hce⟩ := step₂_eq_halted_iff.mp hfe
    rw [hce] at ho
    have hrun : run prog P k initConfig = some e := (exec₂_cont_iff_run k _ _).mp he
    refine ⟨fun i hi => ?_, e, hrun, hhalt, ho⟩
    obtain ⟨cᵢ, hcᵢ⟩ := run_eq_some_of_le hrun hi
    obtain ⟨s, hs, hsb⟩ := hb i (by omega)
    rw [(exec₂_cont_iff_run i _ _).mpr hcᵢ] at hs
    cases Option.some.inj hs
    exact ⟨cᵢ, hcᵢ, hsb⟩
  · rintro ⟨hb, e, hrun, hhalt, ho⟩
    have he : execWith (step₂ prog P) k (.cont initConfig) = some (.cont e) :=
      (exec₂_cont_iff_run k _ _).mpr hrun
    have hhalted : execWith (step₂ prog P) (k + 1) (.cont initConfig) = some (.halted e) :=
      execWith_succ_eq_halted_iff.mpr ⟨e, he, step₂_of_halt hhalt⟩
    refine ⟨fun i hi => ?_, e, hhalted, ho⟩
    rcases Nat.lt_or_ge i (k + 1) with hi' | hi'
    · obtain ⟨cᵢ, hcᵢ, hw⟩ := hb i (by omega)
      exact ⟨.cont cᵢ, (exec₂_cont_iff_run i _ _).mpr hcᵢ, hw⟩
    · obtain rfl : i = k + 1 := by omega
      obtain ⟨c', hc', hw⟩ := hb k le_rfl
      rw [hrun] at hc'; cases Option.some.inj hc'
      exact ⟨.halted e, hhalted, hw⟩

/-- A successful `step₂` run has cost `k + 1` for some `k`. -/
theorem succeedsExactly₂_iff {t : ℕ} :
    SucceedsExactly₂ prog P W t out ↔ ∃ k, t = k + 1 ∧ RunsExactly prog P W k out := by
  constructor
  · intro h
    cases t with
    | zero => exact absurd h not_succeedsExactly₂_zero
    | succ k => exact ⟨k, rfl, succeedsExactly₂_succ_iff.mp h⟩
  · rintro ⟨k, rfl, h⟩; exact succeedsExactly₂_succ_iff.mpr h

/-- **Equivalence of the two semantics.**  `RunsWithin` is exactly "a successful run, in the explicit-outcome
semantics, of total cost (final `halt` included) at most `steps`". -/
theorem runsWithin_iff_succeedsWithin₂ {steps : ℕ} :
    RunsWithin prog P W steps out ↔ SucceedsWithin₂ prog P W steps out := by
  rw [runsWithin_iff_runsExactly]
  constructor
  · rintro ⟨k, hk, h⟩; exact ⟨k + 1, hk, succeedsExactly₂_succ_iff.mpr h⟩
  · rintro ⟨t, ht, h⟩
    obtain ⟨k, hk, h'⟩ := succeedsExactly₂_iff.mp h
    exact ⟨k, hk ▸ ht, h'⟩

end succeeds

end

end Hardening

end Chazelle
