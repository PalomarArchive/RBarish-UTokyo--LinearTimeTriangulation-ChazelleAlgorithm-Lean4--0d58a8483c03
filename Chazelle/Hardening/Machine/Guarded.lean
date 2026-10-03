module

public import Chazelle.Hardening.Machine.Outcome

/-!
# Guarded input reads, safe runs, and a static well-formedness check

The specification keeps `Polygon.vtx` total (an out-of-range vertex number denotes the
origin), so `readX`/`readY` never fault in `Chazelle.step`.  Here we define the **guarded
semantics** `stepG`, in which reading vertex number `i ≥ n` is the fault
`inputOutOfRange i`, and relate it to the specification:

* `OutOfRangeRead prog P c`: the instruction at `c.pc` is a `readX`/`readY` of a vertex
  number `≥ P.n`;
* `stepG_eq_step₂`: on every configuration that does not attempt such a read, `stepG`
  coincides with `step₂`, hence with `step` (`step_eq_stepG_cont?`);
  `stepG_of_outOfRangeRead`: an attempted out-of-range read faults;
* `StepSafe prog P c`: the instruction fetch is valid, a `divR` has a nonzero divisor, and
  no out-of-range read is attempted; `stepG_ne_fault_iff`: `stepG` does not fault exactly at
  `StepSafe` configurations;
* `SafeRun prog P W steps out`: a successful run, of total cost at most `steps`, in the guarded
  semantics; `safeRun_iff`: `SafeRun ↔ RunsWithin ∧ no reachable configuration attempts an
  out-of-range read` (agreement of old and new semantics on safe runs);
  `safeRun_of_runsWithin` is the form used for a concrete program;
  `SafeRun.stepSafe`: every configuration of a safe run is `StepSafe` (valid fetch, nonzero
  divisor, in-range input reads);
* `wellFormed : Program → Bool`, a static check (all jump/branch targets are instruction
  addresses; the program is nonempty and its last instruction is `halt` or `jump`, so control
  cannot fall off the end), with soundness `wellFormed_pc_lt`, `wellFormed_run_pc_lt` and
  `wellFormed_no_pcFault`: on a well-formed program no reachable state, in either semantics,
  is a `pcOutOfRange` fault.
-/

namespace Chazelle

namespace Hardening

@[expose] public section

open Machine

/-! ### The guarded step -/

/-- The instruction at `c.pc` reads a coordinate of input vertex number `c.nreg a ≥ P.n`. -/
def OutOfRangeRead (prog : Program) (P : Polygon) (c : Config) : Prop :=
  ∃ r a, (prog[c.pc]? = some (.readX r a) ∨ prog[c.pc]? = some (.readY r a)) ∧ P.n ≤ c.nreg a

/-- The guarded step: as `step₂`, except that `readX r a` / `readY r a` with `nreg a ≥ n`
faults with `inputOutOfRange (nreg a)` instead of reading the origin. -/
noncomputable def stepG (prog : Program) (P : Polygon) (c : Config) : StepResult :=
  match prog[c.pc]? with
  | some (.readX _ a) =>
      if c.nreg a < P.n then step₂ prog P c else .fault (.inputOutOfRange (c.nreg a))
  | some (.readY _ a) =>
      if c.nreg a < P.n then step₂ prog P c else .fault (.inputOutOfRange (c.nreg a))
  | _ => step₂ prog P c

section stepG
variable {prog : Program} {P : Polygon} {c : Config}

/-- **Agreement.**  On a configuration not attempting an out-of-range read, the guarded step is
the explicit-outcome step. -/
theorem stepG_eq_step₂ (h : ¬ OutOfRangeRead prog P c) : stepG prog P c = step₂ prog P c := by
  unfold stepG
  rcases hp : prog[c.pc]? with _ | ins
  · rfl
  · cases ins <;> try rfl
    case readX r a =>
      have : c.nreg a < P.n := by
        by_contra hn; exact h ⟨r, a, Or.inl hp, Nat.le_of_not_lt hn⟩
      simp [this]
    case readY r a =>
      have : c.nreg a < P.n := by
        by_contra hn; exact h ⟨r, a, Or.inr hp, Nat.le_of_not_lt hn⟩
      simp [this]

/-- **Agreement with the specification step.**  On a configuration not attempting an
out-of-range read, the `cont` part of the guarded step is `Chazelle.step`, and the guarded step
halts or faults exactly when `step₂` does. -/
theorem step_eq_stepG_cont? (h : ¬ OutOfRangeRead prog P c) :
    step prog P c = (stepG prog P c).cont? := by
  rw [stepG_eq_step₂ h, step_eq_cont?]

/-- An attempted out-of-range read faults with `inputOutOfRange`. -/
theorem stepG_of_outOfRangeRead (h : OutOfRangeRead prog P c) :
    ∃ i, P.n ≤ i ∧ stepG prog P c = .fault (.inputOutOfRange i) := by
  obtain ⟨r, a, hp | hp, hn⟩ := h <;>
    exact ⟨c.nreg a, hn, by simp [stepG, hp, Nat.not_lt.mpr hn]⟩

/-- The guarded step either agrees with `step₂` or is an input fault. -/
theorem stepG_cases :
    stepG prog P c = step₂ prog P c ∨ ∃ i, stepG prog P c = .fault (.inputOutOfRange i) := by
  by_cases h : OutOfRangeRead prog P c
  · obtain ⟨i, -, hi⟩ := stepG_of_outOfRangeRead h; exact Or.inr ⟨i, hi⟩
  · exact Or.inl (stepG_eq_step₂ h)

/-- Input faults arise exactly from attempted out-of-range reads. -/
theorem exists_stepG_eq_inputFault_iff :
    (∃ i, stepG prog P c = .fault (.inputOutOfRange i)) ↔ OutOfRangeRead prog P c := by
  constructor
  · rintro ⟨i, hi⟩
    by_contra h
    rw [stepG_eq_step₂ h] at hi
    exact step₂_ne_inputOutOfRange i hi
  · intro h
    obtain ⟨i, -, hi⟩ := stepG_of_outOfRangeRead h
    exact ⟨i, hi⟩

/-- A configuration at which a step cannot fault: valid instruction fetch, nonzero divisor for a
`divR`, and no out-of-range input read. -/
def StepSafe (prog : Program) (P : Polygon) (c : Config) : Prop :=
  (∃ ins, prog[c.pc]? = some ins) ∧
  (∀ x a b, prog[c.pc]? = some (.divR x a b) → c.rreg b ≠ 0) ∧
  ¬ OutOfRangeRead prog P c

/-- The guarded step does not fault exactly at `StepSafe` configurations. -/
theorem stepG_ne_fault_iff : (∀ r, stepG prog P c ≠ .fault r) ↔ StepSafe prog P c := by
  constructor
  · intro h
    have hO : ¬ OutOfRangeRead prog P c := fun hO => by
      obtain ⟨i, -, hi⟩ := stepG_of_outOfRangeRead hO; exact h _ hi
    have h2 : ∀ r, step₂ prog P c ≠ .fault r := by rwa [← stepG_eq_step₂ hO]
    refine ⟨?_, fun x a b hp hb => h2 .divByZero
      (step₂_eq_fault_iff.mpr (Or.inr ⟨rfl, x, a, b, hp, hb⟩)), hO⟩
    rcases hp : prog[c.pc]? with _ | ins
    · exact absurd (step₂_eq_fault_iff.mpr (Or.inl ⟨rfl, hp⟩)) (h2 _)
    · exact ⟨ins, rfl⟩
  · rintro ⟨⟨ins, hins⟩, hdiv, hO⟩ r hr
    rw [stepG_eq_step₂ hO] at hr
    rcases step₂_eq_fault_iff.mp hr with ⟨-, hp⟩ | ⟨-, x, a, b, hp, hb⟩
    · rw [hins] at hp; cases hp
    · exact hdiv x a b hp hb

end stepG

/-! ### Executions that agree step by step -/

section agree
variable {f g : Config → StepResult}

/-- Two instruction semantics produce the same execution as long as they agree on every running
configuration reached (by the first one) before the last transition. -/
theorem execWith_eq_of_agree {s₀ : StepResult} :
    ∀ t : ℕ, (∀ i, i < t → ∀ c, execWith f i s₀ = some (.cont c) → f c = g c) →
      execWith f t s₀ = execWith g t s₀
  | 0, _ => rfl
  | t + 1, h => by
    have ih := execWith_eq_of_agree t (fun i hi => h i (by omega))
    rw [execWith_succ_right, execWith_succ_right, ← ih]
    rcases hs : execWith f t s₀ with _ | s
    · rfl
    · cases s with
      | cont c => simp [h t (by omega) c hs]
      | halted _ => rfl
      | fault _ => rfl

/-- A semantics that refines `g` by possibly faulting more often (`f c = g c` or `f c` is a
fault) has only successful runs that are successful runs of `g`, state by state. -/
theorem SucceedsExactlyWith.of_refines {W t : ℕ} {out : List Polygon.Triangle}
    (hfg : ∀ c, f c = g c ∨ ∃ r, f c = .fault r) (h : SucceedsExactlyWith f W t out) :
    (∀ i, i ≤ t → execWith f i (.cont initConfig) = execWith g i (.cont initConfig)) ∧
      SucceedsExactlyWith g W t out := by
  obtain ⟨hb, c, hc, ho⟩ := h
  have hagree : ∀ i, i < t → ∀ d, execWith f i (.cont initConfig) = some (.cont d) → f d = g d := by
    intro i hi d hd
    rcases hfg d with h1 | ⟨r, hr⟩
    · exact h1
    · obtain ⟨s, hs, hsb⟩ := hb (i + 1) (by omega)
      rw [execWith_succ_right, hd, Option.bind_some, nextWith_cont, hr] at hs
      cases Option.some.inj hs
      exact absurd hsb id
  have heq : ∀ i, i ≤ t → execWith f i (.cont initConfig) = execWith g i (.cont initConfig) :=
    fun i hi => execWith_eq_of_agree i (fun j hj => hagree j (by omega))
  refine ⟨heq, fun i hi => ?_, c, (heq t le_rfl) ▸ hc, ho⟩
  obtain ⟨s, hs, hsb⟩ := hb i hi
  exact ⟨s, (heq i hi) ▸ hs, hsb⟩

end agree

/-! ### Safe runs -/

/-- A **safe run**: a successful run of total cost (final `halt` included) at most `steps` in
the guarded semantics, natural words bounded by `W` in every state, output `out`.  It performs
no invalid fetch, no division by zero and no out-of-range input read (`SafeRun.stepSafe`). -/
def SafeRun (prog : Program) (P : Polygon) (W steps : ℕ) (out : List Polygon.Triangle) : Prop :=
  SucceedsWithinWith (stepG prog P) W steps out

section safe
variable {prog : Program} {P : Polygon} {W steps : ℕ} {out : List Polygon.Triangle}

theorem stepG_refines (c : Config) :
    stepG prog P c = step₂ prog P c ∨ ∃ r, stepG prog P c = .fault r := by
  rcases stepG_cases (prog := prog) (P := P) (c := c) with h | ⟨i, h⟩
  · exact Or.inl h
  · exact Or.inr ⟨_, h⟩

/-- At a `halt`, nothing reachable afterwards: running past a halting configuration faults. -/
theorem run_none_after_halt {k : ℕ} {c : Config} (hk : run prog P k initConfig = some c)
    (hh : AtHalt prog c) {i : ℕ} (hi : k < i) : run prog P i initConfig = none := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hi
  rw [show k + d + 1 = k + (d + 1) by omega, run_add_of_run hk,
    run_succ_of_step_none (step_halt hh)]

/-- A safe run is a run of the specification semantics. -/
theorem SafeRun.runsWithin (h : SafeRun prog P W steps out) : RunsWithin prog P W steps out := by
  obtain ⟨t, ht, h⟩ := h
  exact runsWithin_iff_succeedsWithin₂.mpr ⟨t, ht, (h.of_refines stepG_refines).2⟩

/-- Exact-cost guarded success is exact-cost `step₂` success with no out-of-range read before
the end. -/
theorem succeedsExactlyG_iff {t : ℕ} :
    SucceedsExactlyWith (stepG prog P) W t out ↔
      SucceedsExactly₂ prog P W t out ∧
        ∀ i, i < t → ∀ c, execWith (step₂ prog P) i (.cont initConfig) = some (.cont c) →
          ¬ OutOfRangeRead prog P c := by
  constructor
  · intro h
    obtain ⟨heq, h2⟩ := h.of_refines stepG_refines
    refine ⟨h2, fun i hi c hc hO => ?_⟩
    obtain ⟨j, -, hj⟩ := stepG_of_outOfRangeRead hO
    obtain ⟨s, hs, hsb⟩ := h.1 (i + 1) (by omega)
    rw [execWith_succ_right, heq i (by omega), hc, Option.bind_some, nextWith_cont, hj] at hs
    cases Option.some.inj hs
    exact hsb
  · rintro ⟨h, hsafe⟩
    have heq : ∀ i, i ≤ t →
        execWith (step₂ prog P) i (.cont initConfig) =
          execWith (stepG prog P) i (.cont initConfig) := fun i hi =>
      execWith_eq_of_agree i (fun j hj c hc => (stepG_eq_step₂ (hsafe j (by omega) c hc)).symm)
    obtain ⟨hb, c, hc, ho⟩ := h
    refine ⟨fun i hi => ?_, c, (heq t le_rfl) ▸ hc, ho⟩
    obtain ⟨s, hs, hsb⟩ := hb i hi
    exact ⟨s, (heq i hi) ▸ hs, hsb⟩

/-- **Agreement on safe runs.**  A safe run is exactly a run of the specification semantics
in which no reachable configuration attempts an out-of-range input read.  (Configurations
reachable from `initConfig` are exactly those of the run: past the final `halt`, `run` is
`none`, `run_none_after_halt`.) -/
theorem safeRun_iff :
    SafeRun prog P W steps out ↔
      RunsWithin prog P W steps out ∧
        ∀ i c, run prog P i initConfig = some c → ¬ OutOfRangeRead prog P c := by
  constructor
  · intro h
    refine ⟨h.runsWithin, fun i c hc => ?_⟩
    obtain ⟨t, -, h⟩ := h
    obtain ⟨h2, hsafe⟩ := succeedsExactlyG_iff.mp h
    obtain ⟨k, rfl, hk⟩ := succeedsExactly₂_iff.mp h2
    obtain ⟨-, e, he, hh, -⟩ := hk
    have hik : i ≤ k := by
      by_contra hik
      rw [run_none_after_halt he hh (by omega)] at hc; cases hc
    exact hsafe i (by omega) c ((exec₂_cont_iff_run i _ _).mpr hc)
  · rintro ⟨h, hsafe⟩
    obtain ⟨t, ht, h⟩ := runsWithin_iff_succeedsWithin₂.mp h
    exact ⟨t, ht, succeedsExactlyG_iff.mpr
      ⟨h, fun i _ c hc => hsafe i c ((exec₂_cont_iff_run i _ _).mp hc)⟩⟩

/-- The form used for a concrete program: a spec run plus in-range input reads at every
reachable configuration is a safe run. -/
theorem safeRun_of_runsWithin (h : RunsWithin prog P W steps out)
    (hread : ∀ i c, run prog P i initConfig = some c → ¬ OutOfRangeRead prog P c) :
    SafeRun prog P W steps out :=
  safeRun_iff.mpr ⟨h, hread⟩

/-- **Safety of a safe run.**  Every configuration reachable from `initConfig` is `StepSafe`:
its instruction fetch is valid, a `divR` there has a nonzero divisor, and an input read there is
in range. -/
theorem SafeRun.stepSafe (h : SafeRun prog P W steps out) {i : ℕ} {c : Config}
    (hc : run prog P i initConfig = some c) : StepSafe prog P c := by
  obtain ⟨hr, hread⟩ := safeRun_iff.mp h
  obtain ⟨k, -, -, e, he, hh, -⟩ := hr
  have hik : i ≤ k := by
    by_contra hik
    rw [run_none_after_halt he hh (by omega)] at hc; cases hc
  apply stepG_ne_fault_iff.mp
  intro r hr
  rw [stepG_eq_step₂ (hread i c hc)] at hr
  rcases Nat.lt_or_ge i k with hlt | hge
  · obtain ⟨d, hd⟩ := run_eq_some_of_le he (show i + 1 ≤ k by omega)
    rw [run_succ_right, hc, Option.bind_some, step_eq_cont?, hr] at hd
    cases hd
  · obtain rfl : i = k := by omega
    rw [he] at hc; cases Option.some.inj hc
    rw [step₂_of_halt hh] at hr; cases hr

/-- In a safe run of exact cost `t`, no state reached is a fault. -/
theorem SucceedsExactlyWith.no_fault {f : Config → StepResult} {t : ℕ}
    (h : SucceedsExactlyWith f W t out) {i : ℕ} (hi : i ≤ t) (r : FaultReason) :
    execWith f i (.cont initConfig) ≠ some (.fault r) := by
  intro he
  obtain ⟨s, hs, hsb⟩ := h.1 i hi
  rw [he] at hs; cases Option.some.inj hs
  exact hsb

end safe

/-! ### Static well-formedness -/

/-- Jump and branch targets of an instruction lie below `len`. -/
def instrTargetsBelow (len : ℕ) : Instr → Bool
  | .jump l => decide (l < len)
  | .brLtN _ _ l => decide (l < len)
  | .brLtR _ _ l => decide (l < len)
  | _ => true

/-- Control cannot fall through to the next address: `halt` or `jump`. -/
def instrNoFallThrough : Instr → Bool
  | .halt => true
  | .jump _ => true
  | _ => false

/-- **Static well-formedness check.**  Every jump/branch target is an instruction address of the
program, and the program is nonempty and ends with `halt` or `jump` (so no instruction can pass
control to the address just past the end).  The machine has no register declarations: register
files are total; see `Chazelle/Hardening/Machine/Resources.lean` for the registers a program
names. -/
def wellFormed (prog : Program) : Bool :=
  prog.all (instrTargetsBelow prog.length) &&
    match prog.getLast? with
    | some ins => instrNoFallThrough ins
    | none => false

section wellFormed
variable {prog : Program} {P : Polygon}

theorem wellFormed_length_pos (h : wellFormed prog = true) : 0 < prog.length := by
  unfold wellFormed at h
  rcases hl : prog.getLast? with _ | ins
  · rw [hl] at h; simp at h
  · exact List.length_pos_iff.mpr (fun he => by simp [he] at hl)

/-- From a valid program counter, a continuing `step₂` of a well-formed program lands on a valid
program counter. -/
theorem wellFormed_pc_lt (hwf : wellFormed prog = true) {c c' : Config}
    (hpc : c.pc < prog.length) (h : step₂ prog P c = .cont c') : c'.pc < prog.length := by
  unfold wellFormed at hwf
  rw [Bool.and_eq_true, List.all_eq_true] at hwf
  obtain ⟨hall, hlast⟩ := hwf
  have hp : prog[c.pc]? = some prog[c.pc] := List.getElem?_eq_getElem hpc
  have hT := hall _ (List.getElem_mem hpc)
  have hF : c.pc + 1 < prog.length ∨ instrNoFallThrough prog[c.pc] = true := by
    rcases Nat.lt_or_ge (c.pc + 1) prog.length with h1 | h1
    · exact Or.inl h1
    · right
      have : prog.getLast? = some prog[c.pc] := by
        rw [List.getLast?_eq_getElem?, show prog.length - 1 = c.pc by omega, hp]
      rw [this] at hlast; exact hlast
  generalize prog[c.pc] = ins at hp hT hF
  unfold step₂ at h
  rw [hp] at h
  cases ins <;> simp only [StepResult.cont.injEq, reduceCtorEq] at h <;>
    simp only [instrNoFallThrough, instrTargetsBelow, decide_eq_true_eq, reduceCtorEq,
      or_false] at hT hF
  all_goals first
    | (subst h; exact hF)
    | (subst h; exact hT)
    | (subst h; dsimp only; split <;> omega)
    | (split at h
       · cases h
       · cases h; exact hF)

/-- Every running state of a well-formed program, in any semantics that agrees with `step₂` up to
input faults, has a valid program counter, and no reachable state is a `pcOutOfRange` fault. -/
theorem wellFormed_reach {f : Config → StepResult} (hwf : wellFormed prog = true)
    (hf : ∀ c, f c = step₂ prog P c ∨ ∃ i, f c = .fault (.inputOutOfRange i)) :
    ∀ (t : ℕ) (s : StepResult), execWith f t (.cont initConfig) = some s →
      (∀ c, s = .cont c → c.pc < prog.length) ∧ s ≠ .fault .pcOutOfRange
  | 0, s, h => by
    cases Option.some.inj h
    exact ⟨fun c hc => by cases hc; exact wellFormed_length_pos hwf, nofun⟩
  | t + 1, s, h => by
    rw [execWith_succ_right, Option.bind_eq_some_iff] at h
    obtain ⟨s', h1, h2⟩ := h
    obtain ⟨ih, -⟩ := wellFormed_reach hwf hf t s' h1
    cases s' with
    | halted _ => cases h2
    | fault _ => cases h2
    | cont c =>
      have hpc := ih c rfl
      rw [nextWith_cont, Option.some.injEq] at h2
      subst h2
      rcases hf c with hfc | ⟨i, hfc⟩
      · rw [hfc]
        refine ⟨fun c' hc' => wellFormed_pc_lt hwf hpc hc', fun hfault => ?_⟩
        rcases step₂_eq_fault_iff.mp hfault with ⟨-, hn⟩ | ⟨h3, -⟩
        · rw [List.getElem?_eq_getElem hpc] at hn; cases hn
        · cases h3
      · rw [hfc]; exact ⟨nofun, nofun⟩

/-- **Soundness of `wellFormed`** (explicit-outcome semantics): no `pcOutOfRange` fault is
reachable. -/
theorem wellFormed_no_pcFault (hwf : wellFormed prog = true) (t : ℕ) :
    execWith (step₂ prog P) t (.cont initConfig) ≠ some (.fault .pcOutOfRange) :=
  fun h => (wellFormed_reach hwf (fun _ => Or.inl rfl) t _ h).2 rfl

/-- **Soundness of `wellFormed`** (guarded semantics): no `pcOutOfRange` fault is reachable. -/
theorem wellFormed_no_pcFaultG (hwf : wellFormed prog = true) (t : ℕ) :
    execWith (stepG prog P) t (.cont initConfig) ≠ some (.fault .pcOutOfRange) :=
  fun h => (wellFormed_reach hwf (fun _ => stepG_cases) t _ h).2 rfl

/-- **Soundness of `wellFormed`** (specification semantics): every configuration reachable by
`run` has a valid program counter, so `step` can only return `none` there at a `halt` or at a
division by zero. -/
theorem wellFormed_run_pc_lt (hwf : wellFormed prog = true) {i : ℕ} {c : Config}
    (h : run prog P i initConfig = some c) : c.pc < prog.length :=
  (wellFormed_reach hwf (fun _ => Or.inl rfl) i _ ((exec₂_cont_iff_run i _ _).mpr h)).1 c rfl

end wellFormed

end

end Hardening

end Chazelle
