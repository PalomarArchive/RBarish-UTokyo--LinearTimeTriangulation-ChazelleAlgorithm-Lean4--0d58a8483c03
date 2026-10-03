module

public import Chazelle.Hardening.Machine.Guarded

/-!
# Finite execution traces and basic execution laws

* `IsPartialTrace prog P W cs`: `cs` is a nonempty finite list of configurations, its first
  entry is `initConfig`, each consecutive pair is one `step`, and every entry is
  `WordsBounded W`.
* `IsTrace prog P W cs out`: moreover the last entry sits at `halt` and has output `out`.  The
  **exact cost** of the trace is `cs.length`: `cs.length - 1` executed instructions plus the
  final `halt`.

Results:

* `runsExactly_iff_trace` / `runsWithin_iff_trace`: `RunsWithin prog P W steps out` holds iff
  some terminating trace of length (= exact cost) at most `steps` has output `out`;
* determinism: `step_deterministic`, `run_deterministic`, `step₂_deterministic`;
  `IsPartialTrace.getElem_eq_run` (the `i`-th entry of every trace is `run … i initConfig`);
* uniqueness: `IsTrace.unique` (one terminating trace, whatever the budgets), `RunsExactly.unique`
  (unique exact instruction count and output), `RunsWithin.output_unique`;
* prefix compatibility: `IsPartialTrace.take`, `IsPartialTrace.prefix_or_prefix`,
  `IsPartialTrace.prefix_of_isTrace`;
* no extension after termination: `IsTrace.not_extend`, `RunsExactly.run_eq_none`,
  `step_eq_none_of_atHalt`;
* monotonicity in both budgets: `runsWithin_mono` and the exact budget characterisation
  `RunsExactly.runsWithin_iff`;
* output growth: `step_output_length_le`, `run_output_length_le`, `RunsWithin.output_length_lt`;
* the audit lemma `RunsWithin.n_sub_one_le` : `RunsWithin prog P W steps out → P.Triangulates out →
  P.n - 1 ≤ steps` (`n - 2` emits plus the final `halt`); no simplicity hypothesis is needed.
-/

namespace Chazelle

namespace Hardening

@[expose] public section

open Machine

/-! ### Traces -/

/-- A finite partial execution trace of `prog` on `P`: it starts at `initConfig`, consecutive
configurations are related by `step`, and every configuration is `WordsBounded W`. -/
structure IsPartialTrace (prog : Program) (P : Polygon) (W : ℕ) (cs : List Config) : Prop where
  /-- The first configuration is the initial one (in particular `cs ≠ []`). -/
  head_eq : cs.head? = some initConfig
  /-- Consecutive configurations are one machine step apart. -/
  chain : ∀ i (h : i + 1 < cs.length), step prog P cs[i] = some cs[i + 1]
  /-- Natural words are bounded by `W` in every configuration. -/
  bounded : ∀ c ∈ cs, WordsBounded W c

/-- A terminating execution trace: a partial trace whose last configuration sits at `halt` and
has output `out`.  Its exact cost is `cs.length`: one unit per executed instruction
(`cs.length - 1` of them) plus one for the final `halt`. -/
structure IsTrace (prog : Program) (P : Polygon) (W : ℕ) (cs : List Config)
    (out : List Polygon.Triangle) : Prop extends IsPartialTrace prog P W cs where
  /-- The last configuration is at `halt` and carries the output. -/
  last_halt : ∃ c, cs.getLast? = some c ∧ AtHalt prog c ∧ c.output = out

/-- The canonical list of the first `k + 1` configurations of the run. -/
noncomputable def traceOf (prog : Program) (P : Polygon) (k : ℕ) : List Config :=
  (List.range (k + 1)).map fun i => (run prog P i initConfig).getD initConfig

section trace
variable {prog : Program} {P : Polygon} {W : ℕ}

/-! ### Determinism -/

theorem step_deterministic {c c₁ c₂ : Config} (h₁ : step prog P c = some c₁)
    (h₂ : step prog P c = some c₂) : c₁ = c₂ :=
  Option.some.inj (h₁.symm.trans h₂)

theorem run_deterministic {k : ℕ} {c c₁ c₂ : Config} (h₁ : run prog P k c = some c₁)
    (h₂ : run prog P k c = some c₂) : c₁ = c₂ :=
  Option.some.inj (h₁.symm.trans h₂)

theorem step₂_deterministic {c : Config} {s₁ s₂ : StepResult} (h₁ : step₂ prog P c = s₁)
    (h₂ : step₂ prog P c = s₂) : s₁ = s₂ := h₁.symm.trans h₂

/-- At a `halt`, `step` has no successor. -/
theorem step_eq_none_of_atHalt {c : Config} (h : AtHalt prog c) : step prog P c = none :=
  step_halt h

/-! ### Traces are runs -/

theorem IsPartialTrace.length_pos {cs : List Config} (h : IsPartialTrace prog P W cs) :
    0 < cs.length := by
  rcases cs with _ | ⟨c, cs⟩
  · cases h.head_eq
  · simp

/-- The `i`-th entry of a partial trace is the configuration after `i` steps. -/
theorem IsPartialTrace.getElem_eq_run {cs : List Config} (h : IsPartialTrace prog P W cs) :
    ∀ (i : ℕ) (hi : i < cs.length), run prog P i initConfig = some cs[i]
  | 0, hi => by
    have := h.head_eq
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hi] at this
    rw [run_zero, this]
  | i + 1, hi => by
    rw [run_succ_right, h.getElem_eq_run i (by omega), Option.bind_some, h.chain i hi]

theorem traceOf_length (k : ℕ) : (traceOf prog P k).length = k + 1 := by simp [traceOf]

theorem traceOf_getElem {k i : ℕ} (hi : i < (traceOf prog P k).length) :
    (traceOf prog P k)[i] = (run prog P i initConfig).getD initConfig := by
  simp [traceOf]

/-- If the first `k` steps succeed with word-bounded configurations, `traceOf` is a partial
trace. -/
theorem isPartialTrace_traceOf {k : ℕ}
    (hb : ∀ i, i ≤ k → ∃ c, run prog P i initConfig = some c ∧ WordsBounded W c) :
    IsPartialTrace prog P W (traceOf prog P k) where
  head_eq := by rw [traceOf, List.head?_map, List.range_succ_eq_map]; simp
  chain i hi := by
    rw [traceOf_length] at hi
    rw [traceOf_getElem, traceOf_getElem]
    obtain ⟨c, hc, -⟩ := hb i (by omega)
    obtain ⟨c', hc', -⟩ := hb (i + 1) (by omega)
    have hs : step prog P c = some c' := by
      rw [run_succ_right, hc, Option.bind_some] at hc'; exact hc'
    rw [hc, hc', Option.getD_some, Option.getD_some]; exact hs
  bounded c hc := by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hc
    obtain ⟨c, hc, hw⟩ := hb i (by simpa [Nat.lt_succ_iff] using hi)
    rw [hc, Option.getD_some]; exact hw

/-- **Trace characterisation (exact form).**  `k` instructions followed by `halt`, with output
`out` and word bound `W`, is exactly a terminating trace of `k + 1` configurations. -/
theorem runsExactly_iff_trace {k : ℕ} {out : List Polygon.Triangle} :
    RunsExactly prog P W k out ↔ ∃ cs, IsTrace prog P W cs out ∧ cs.length = k + 1 := by
  constructor
  · rintro ⟨hb, c, hc, hh, ho⟩
    refine ⟨traceOf prog P k, ⟨isPartialTrace_traceOf hb, c, ?_, hh, ho⟩, traceOf_length k⟩
    rw [List.getLast?_eq_getElem?, traceOf_length, Nat.add_sub_cancel,
      List.getElem?_eq_getElem (by rw [traceOf_length]; omega), traceOf_getElem, hc,
      Option.getD_some]
  · rintro ⟨cs, ⟨hp, c, hc, hh, ho⟩, hl⟩
    refine ⟨fun i hi => ⟨cs[i]'(by omega), hp.getElem_eq_run i (by omega),
      hp.bounded _ (List.getElem_mem _)⟩, c, ?_, hh, ho⟩
    rw [List.getLast?_eq_getElem?, hl, Nat.add_sub_cancel,
      List.getElem?_eq_getElem (by omega)] at hc
    rw [hp.getElem_eq_run k (by omega), hc]

/-- **Trace characterisation of `RunsWithin`.**  `RunsWithin prog P W steps out` holds iff there
is a terminating trace with output `out` whose exact cost `cs.length` is at most `steps`. -/
theorem runsWithin_iff_trace {steps : ℕ} {out : List Polygon.Triangle} :
    RunsWithin prog P W steps out ↔ ∃ cs, IsTrace prog P W cs out ∧ cs.length ≤ steps := by
  rw [runsWithin_iff_runsExactly]
  constructor
  · rintro ⟨k, hk, h⟩
    obtain ⟨cs, hcs, hl⟩ := runsExactly_iff_trace.mp h
    exact ⟨cs, hcs, hl ▸ hk⟩
  · rintro ⟨cs, hcs, hl⟩
    have hpos := hcs.length_pos
    refine ⟨cs.length - 1, by omega, runsExactly_iff_trace.mpr ⟨cs, hcs, by omega⟩⟩

/-! ### Prefixes, uniqueness, no extension -/

/-- A nonempty prefix of a partial trace is a partial trace. -/
theorem IsPartialTrace.take {cs : List Config} (h : IsPartialTrace prog P W cs) {m : ℕ}
    (hm : 0 < m) : IsPartialTrace prog P W (cs.take m) where
  head_eq := by
    rcases cs with _ | ⟨c, cs⟩
    · cases h.head_eq
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hm
      simpa using h.head_eq
  chain i hi := by
    simp only [List.length_take] at hi
    simp only [List.getElem_take]
    exact h.chain i (by omega)
  bounded c hc := h.bounded c (List.mem_of_mem_take hc)

/-- A partial trace no longer than another partial trace is a prefix of it. -/
theorem IsPartialTrace.prefix_of_length_le {cs₁ cs₂ : List Config}
    (h₁ : IsPartialTrace prog P W cs₁) {W' : ℕ} (h₂ : IsPartialTrace prog P W' cs₂)
    (hl : cs₁.length ≤ cs₂.length) : cs₁ <+: cs₂ := by
  rw [List.prefix_iff_eq_take]
  apply List.ext_getElem (by simp [hl])
  intro i hi₁ hi₂
  have e₁ := h₁.getElem_eq_run i hi₁
  have e₂ := h₂.getElem_eq_run i (by omega)
  rw [List.getElem_take]
  exact Option.some.inj (e₁.symm.trans e₂)

/-- **Prefix compatibility.**  Of two partial traces, one is a prefix of the other. -/
theorem IsPartialTrace.prefix_or_prefix {cs₁ cs₂ : List Config}
    (h₁ : IsPartialTrace prog P W cs₁) {W' : ℕ} (h₂ : IsPartialTrace prog P W' cs₂) :
    cs₁ <+: cs₂ ∨ cs₂ <+: cs₁ := by
  rcases Nat.le_total cs₁.length cs₂.length with hl | hl
  · exact Or.inl (h₁.prefix_of_length_le h₂ hl)
  · exact Or.inr (h₂.prefix_of_length_le h₁ hl)

/-- A partial trace cannot be longer than a terminating trace. -/
theorem IsPartialTrace.length_le_of_isTrace {cs cs' : List Config} {W' : ℕ}
    {out : List Polygon.Triangle} (ht : IsTrace prog P W cs out)
    (hp : IsPartialTrace prog P W' cs') : cs'.length ≤ cs.length := by
  by_contra hlt
  rw [Nat.not_le] at hlt
  obtain ⟨c, hc, hh, -⟩ := ht.last_halt
  have hpos := ht.length_pos
  rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hc
  cases Option.some.inj hc
  have e₁ := ht.getElem_eq_run (cs.length - 1) (by omega)
  have e₂ := hp.getElem_eq_run (cs.length - 1) (by omega)
  have heq : cs'[cs.length - 1] = cs[cs.length - 1] := Option.some.inj (e₂.symm.trans e₁)
  have hs := hp.chain (cs.length - 1) (by omega)
  rw [heq, step_halt hh] at hs
  cases hs

/-- Every partial trace is a prefix of the terminating trace. -/
theorem IsPartialTrace.prefix_of_isTrace {cs cs' : List Config} {W' : ℕ}
    {out : List Polygon.Triangle} (ht : IsTrace prog P W cs out)
    (hp : IsPartialTrace prog P W' cs') : cs' <+: cs :=
  hp.prefix_of_length_le ht.toIsPartialTrace (hp.length_le_of_isTrace ht)

/-- **Uniqueness of the terminating trace** (and hence of its exact cost and output), whatever
the word budgets. -/
theorem IsTrace.unique {cs cs' : List Config} {W' : ℕ} {out out' : List Polygon.Triangle}
    (h : IsTrace prog P W cs out) (h' : IsTrace prog P W' cs' out') : cs = cs' ∧ out = out' := by
  have e : cs = cs' := List.IsPrefix.eq_of_length (h'.toIsPartialTrace.prefix_of_isTrace h)
    (le_antisymm (h.toIsPartialTrace.length_le_of_isTrace h')
      (h'.toIsPartialTrace.length_le_of_isTrace h)).symm |>.symm
  subst e
  obtain ⟨c, hc, -, ho⟩ := h.last_halt
  obtain ⟨c', hc', -, ho'⟩ := h'.last_halt
  rw [hc] at hc'; cases Option.some.inj hc'
  exact ⟨rfl, ho.symm.trans ho'⟩

/-- **No extension of a terminated execution.** -/
theorem IsTrace.not_extend {cs : List Config} {out : List Polygon.Triangle}
    (h : IsTrace prog P W cs out) {W' : ℕ} (c : Config) :
    ¬ IsPartialTrace prog P W' (cs ++ [c]) := by
  intro h'
  have := h'.length_le_of_isTrace h
  simp at this

/-- After the final `halt` of an exact run nothing is reachable. -/
theorem RunsExactly.run_eq_none {k : ℕ} {out : List Polygon.Triangle}
    (h : RunsExactly prog P W k out) (j : ℕ) : run prog P (k + 1 + j) initConfig = none := by
  obtain ⟨-, c, hc, hh, -⟩ := h
  exact run_none_after_halt hc hh (by omega)

/-- **Uniqueness of the exact instruction count and of the output.** -/
theorem RunsExactly.unique {k k' W' : ℕ} {out out' : List Polygon.Triangle}
    (h : RunsExactly prog P W k out) (h' : RunsExactly prog P W' k' out') :
    k = k' ∧ out = out' := by
  obtain ⟨cs, hcs, hl⟩ := runsExactly_iff_trace.mp h
  obtain ⟨cs', hcs', hl'⟩ := runsExactly_iff_trace.mp h'
  obtain ⟨rfl, rfl⟩ := hcs.unique hcs'
  exact ⟨by omega, rfl⟩

/-- Two successful runs (any budgets) have the same output. -/
theorem RunsWithin.output_unique {W' steps steps' : ℕ} {out out' : List Polygon.Triangle}
    (h : RunsWithin prog P W steps out) (h' : RunsWithin prog P W' steps' out') : out = out' := by
  obtain ⟨k, -, hk⟩ := runsWithin_iff_runsExactly.mp h
  obtain ⟨k', -, hk'⟩ := runsWithin_iff_runsExactly.mp h'
  exact (hk.unique hk').2

/-! ### Budgets -/

/-- Monotonicity in the time and word budgets. -/
theorem runsWithin_mono {W' steps steps' : ℕ} {out : List Polygon.Triangle}
    (h : RunsWithin prog P W steps out) (hW : W ≤ W') (hs : steps ≤ steps') :
    RunsWithin prog P W' steps' out :=
  Machine.RunsWithin.mono h hW hs

/-- Monotonicity of traces in the word budget. -/
theorem IsTrace.mono_W {cs : List Config} {W' : ℕ} {out : List Polygon.Triangle}
    (h : IsTrace prog P W cs out) (hW : W ≤ W') : IsTrace prog P W' cs out :=
  { head_eq := h.head_eq, chain := h.chain,
    bounded := fun c hc => WordsBounded.mono (h.bounded c hc) hW, last_halt := h.last_halt }

/-- **The time budget is exactly characterised by the exact cost.**  If the run executes
exactly `k` instructions before `halt`, then it runs within `steps` (word budget `W`) iff
`k + 1 ≤ steps`, and the output is forced. -/
theorem RunsExactly.runsWithin_iff {k steps : ℕ} {out out' : List Polygon.Triangle}
    (h : RunsExactly prog P W k out) :
    RunsWithin prog P W steps out' ↔ k + 1 ≤ steps ∧ out' = out := by
  constructor
  · intro h'
    obtain ⟨k', hk', h''⟩ := runsWithin_iff_runsExactly.mp h'
    obtain ⟨rfl, rfl⟩ := h.unique h''
    exact ⟨hk', rfl⟩
  · rintro ⟨hk, rfl⟩
    exact runsWithin_iff_runsExactly.mpr ⟨k, hk, h⟩

/-! ### Output growth and the audit lemma -/

/-- One step appends at most one triangle to the output. -/
theorem step_output_length_le {c c' : Config} (h : step prog P c = some c') :
    c'.output.length ≤ c.output.length + 1 := by
  rcases hins : prog[c.pc]? with _ | ins
  · rw [step_none_of_none hins] at h; cases h
  · cases ins <;> simp only [step, hins, Option.some.injEq] at h <;>
      first
      | (subst h; simp)
      | (split at h
         · cases h
         · cases h; simp)
      | cases h

/-- `k` steps append at most `k` triangles. -/
theorem run_output_length_le {k : ℕ} {c c' : Config} (h : run prog P k c = some c') :
    c'.output.length ≤ c.output.length + k := by
  induction k generalizing c with
  | zero => simp at h; subst h; simp
  | succ k ih =>
    rw [run_succ, Option.bind_eq_some_iff] at h
    obtain ⟨c₁, h1, h2⟩ := h
    have := step_output_length_le h1
    have := ih h2
    omega

/-- A successful run is charged strictly more than the number of triangles it emits. -/
theorem RunsWithin.output_length_lt {steps : ℕ} {out : List Polygon.Triangle}
    (h : RunsWithin prog P W steps out) : out.length < steps := by
  obtain ⟨k, hk, -, c, hc, -, rfl⟩ := h
  have := run_output_length_le hc
  simp [initConfig] at this
  omega

/-- **Audit lemma.**  A successful run whose output triangulates `P` is charged at least
`n - 1` steps: `n - 2` emits plus the final `halt`.  (No simplicity hypothesis is needed.) -/
theorem RunsWithin.n_sub_one_le {steps : ℕ} {out : List Polygon.Triangle}
    (h : RunsWithin prog P W steps out) (ht : P.Triangulates out) : P.n - 1 ≤ steps := by
  have h1 := RunsWithin.output_length_lt h
  have h2 := ht.2.1
  omega

/-- The audit lemma in the form stated in the hardening request (with `P.Simple`). -/
theorem RunsWithin.n_sub_one_le_of_simple {steps : ℕ} {out : List Polygon.Triangle}
    (h : RunsWithin prog P W steps out) (_hS : P.Simple) (ht : P.Triangulates out) :
    P.n - 1 ≤ steps :=
  RunsWithin.n_sub_one_le h ht

end trace

end

end Hardening

end Chazelle
