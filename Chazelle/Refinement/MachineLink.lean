module

public import Chazelle.Refinement.HookLoop

/-!
# Refinement, part 10: the logged calls are calls of the compiled program

The log of an observed run (`ExecH`) records each call with its start time relative to the start
of the template, counted in executed machine instructions as in the compiled code
(`Stmt.compile`).  Here this is made precise: **every logged call `⟨t, c, c', k⟩` of an observed
run of the template `s` with calls of `h` is a call of the compiled program.**  If
`compile (s.fill h) base` sits at `base` inside the program `q`, then running `q` from the
initial configuration of the template (with `pc := base`) for `t` steps reaches the entry `c` of
the call at a site `site` holding `compile h site`, and `t + k` steps reach the exit `c'` at
`site + codeSize h` (`ExecH.callRuns`, the analogue of `Exec.runsTo`).

`ExecH.callRuns_top`: the instance for a program compiled at `0` and run from `initConfig`, in
terms of `run` itself.
-/

namespace Chazelle.Refinement

open Chazelle.Machine Chazelle.Machine.Stmt

@[expose] public section

/-- **A logged call is a call of the program `q`**: from `c₀` with `pc := base`, `x.t` steps reach
the entry `x.c` at a site holding the code of `h`, and `x.t + x.k` steps reach its exit `x.c'` at
the end of that code, every visited configuration being `WordsBounded W`. -/
def CallRuns (q : Program) (P : Polygon) (W : ℕ) (h : Stmt) (c₀ : Config) (base : ℕ) (x : Call) :
    Prop :=
  ∃ site, SubAt (compile h site) q site ∧
    RunsTo q P W x.t { c₀ with pc := base } { x.c with pc := site } ∧
    RunsTo q P W (x.t + x.k) { c₀ with pc := base } { x.c' with pc := site + codeSize h }

/-- A call after a prefix run: shift its time by the length of the prefix. -/
theorem CallRuns.prefix {q : Program} {P : Polygon} {W : ℕ} {h : Stmt} {c₀ c₁ : Config}
    {base base₁ d : ℕ} {x : Call}
    (hpre : RunsTo q P W d { c₀ with pc := base } { c₁ with pc := base₁ })
    (hx : CallRuns q P W h c₁ base₁ x) : CallRuns q P W h c₀ base (x.shift d) := by
  obtain ⟨site, hs, r1, r2⟩ := hx
  refine ⟨site, hs, (hpre.trans r1).cast (by simp [Call.shift]; omega),
    (hpre.trans r2).cast (by simp [Call.shift]; omega)⟩

/-- **Simulation of the observed semantics.**  Every logged call of an observed run of the
template `s` with calls of `h` is a call of any program holding `compile (s.fill h) base` at
`base`. -/
theorem ExecH.callRuns {P : Polygon} {W : ℕ} {h s : Stmt} {c c' : Config} {k : ℕ}
    {L : List Call} (e : ExecH P W (Exec P W h) s c c' k L) {q : Program} {base : ℕ}
    (hq : SubAt (compile (s.fill h) base) q base) : ∀ x ∈ L, CallRuns q P W h c base x := by
  induction e generalizing q base with
  | skip _ => simp
  | instr _ _ _ _ _ => simp
  | @call c c' k hc hw hw' =>
    intro x hx
    simp only [List.mem_singleton] at hx
    subst hx
    refine ⟨base, hq, RunsTo.zero (wordsBounded_setPc.mpr hw), ?_⟩
    simpa using hc.runsTo hq
  | @seq s t c c₁ c₂ k₁ k₂ L₁ L₂ e₁ _ ih₁ ih₂ =>
    simp only [fill_seq, compile] at hq
    intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · exact ih₁ hq.of_append_left x hx
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      have hq₂ : SubAt (compile (t.fill h) (base + codeSize (s.fill h))) q
          (base + codeSize (s.fill h)) :=
        hq.of_append_right.cast (by rw [length_compile])
      exact CallRuns.prefix (e₁.erase.runsTo hq.of_append_left) (ih₂ hq₂ y hy)
  | @ifLtN_true a b t f c c' k L ht e₁ ih =>
    simp only [fill_ifLtN, compile] at hq
    have h0 : q[base]? = some (.brLtN a b (base + 2 + codeSize (f.fill h))) := hq.head
    have hqt : SubAt (compile (t.fill h) (base + 2 + codeSize (f.fill h))) q
        (base + 2 + codeSize (f.fill h)) :=
      hq.tail.of_append_right.tail.cast (by rw [length_compile]; omega)
    have hst : step q P { c with pc := base } =
        some { c with pc := base + 2 + codeSize (f.fill h) } := step_brLtN_true h0 ht
    have hw : WordsBounded W { c with pc := base } := wordsBounded_setPc.mpr e₁.wb_left
    intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    exact CallRuns.prefix (RunsTo.single hw (wordsBounded_setPc.mpr e₁.wb_left) hst)
      (ih hqt y hy)
  | @ifLtN_false a b t f c c' k L ht e₁ ih =>
    simp only [fill_ifLtN, compile] at hq
    have h0 : q[base]? = some (.brLtN a b (base + 2 + codeSize (f.fill h))) := hq.head
    have hqe : SubAt (compile (f.fill h) (base + 1)) q (base + 1) := hq.tail.of_append_left
    have hst : step q P { c with pc := base } = some { c with pc := base + 1 } :=
      step_brLtN_false h0 ht
    have hw : WordsBounded W { c with pc := base } := wordsBounded_setPc.mpr e₁.wb_left
    intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    exact CallRuns.prefix (RunsTo.single hw (wordsBounded_setPc.mpr e₁.wb_left) hst)
      (ih hqe y hy)
  | @ifLtR_true a b t f c c' k L ht e₁ ih =>
    simp only [fill_ifLtR, compile] at hq
    have h0 : q[base]? = some (.brLtR a b (base + 2 + codeSize (f.fill h))) := hq.head
    have hqt : SubAt (compile (t.fill h) (base + 2 + codeSize (f.fill h))) q
        (base + 2 + codeSize (f.fill h)) :=
      hq.tail.of_append_right.tail.cast (by rw [length_compile]; omega)
    have hst : step q P { c with pc := base } =
        some { c with pc := base + 2 + codeSize (f.fill h) } := step_brLtR_true h0 ht
    have hw : WordsBounded W { c with pc := base } := wordsBounded_setPc.mpr e₁.wb_left
    intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    exact CallRuns.prefix (RunsTo.single hw (wordsBounded_setPc.mpr e₁.wb_left) hst)
      (ih hqt y hy)
  | @ifLtR_false a b t f c c' k L ht e₁ ih =>
    simp only [fill_ifLtR, compile] at hq
    have h0 : q[base]? = some (.brLtR a b (base + 2 + codeSize (f.fill h))) := hq.head
    have hqe : SubAt (compile (f.fill h) (base + 1)) q (base + 1) := hq.tail.of_append_left
    have hst : step q P { c with pc := base } = some { c with pc := base + 1 } :=
      step_brLtR_false h0 ht
    have hw : WordsBounded W { c with pc := base } := wordsBounded_setPc.mpr e₁.wb_left
    intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    exact CallRuns.prefix (RunsTo.single hw (wordsBounded_setPc.mpr e₁.wb_left) hst)
      (ih hqe y hy)
  | whileLtN_false _ _ => simp
  | @whileLtN_true a b body c c₁ c' k₁ k₂ L₁ L₂ ht e₁ _ ih₁ ih₂ =>
    have hq' := hq
    simp only [fill_whileLtN, compile] at hq
    have h0 : q[base]? = some (.brLtN a b (base + 2)) := hq.head
    have hqb : SubAt (compile (body.fill h) (base + 2)) q (base + 2) :=
      hq.tail.tail.of_append_left.cast (by omega)
    have hj : q[base + 2 + codeSize (body.fill h)]? = some (.jump base) :=
      hq.tail.tail.of_append_right.cast (by rw [length_compile]) |>.head
    have hst : step q P { c with pc := base } = some { c with pc := base + 2 } :=
      step_brLtN_true h0 ht
    have hw : WordsBounded W { c with pc := base } := wordsBounded_setPc.mpr e₁.wb_left
    have hw2 : WordsBounded W { c with pc := base + 2 } := wordsBounded_setPc.mpr e₁.wb_left
    intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      exact CallRuns.prefix (RunsTo.single hw hw2 hst) (ih₁ hqb y hy)
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      have hrun := e₁.erase.runsTo hqb
      have hstj : step q P { c₁ with pc := base + 2 + codeSize (body.fill h) } =
          some { c₁ with pc := base } := step_jump hj
      have hpre : RunsTo q P W (k₁ + 2) { c with pc := base } { c₁ with pc := base } :=
        ((RunsTo.cons hw hst hrun).snoc hstj (wordsBounded_setPc.mpr e₁.wb_right)).cast
          (by omega)
      exact CallRuns.prefix hpre (ih₂ hq' y hy)
  | whileLtR_false _ _ => simp
  | @whileLtR_true a b body c c₁ c' k₁ k₂ L₁ L₂ ht e₁ _ ih₁ ih₂ =>
    have hq' := hq
    simp only [fill_whileLtR, compile] at hq
    have h0 : q[base]? = some (.brLtR a b (base + 2)) := hq.head
    have hqb : SubAt (compile (body.fill h) (base + 2)) q (base + 2) :=
      hq.tail.tail.of_append_left.cast (by omega)
    have hj : q[base + 2 + codeSize (body.fill h)]? = some (.jump base) :=
      hq.tail.tail.of_append_right.cast (by rw [length_compile]) |>.head
    have hst : step q P { c with pc := base } = some { c with pc := base + 2 } :=
      step_brLtR_true h0 ht
    have hw : WordsBounded W { c with pc := base } := wordsBounded_setPc.mpr e₁.wb_left
    have hw2 : WordsBounded W { c with pc := base + 2 } := wordsBounded_setPc.mpr e₁.wb_left
    intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      exact CallRuns.prefix (RunsTo.single hw hw2 hst) (ih₁ hqb y hy)
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      have hrun := e₁.erase.runsTo hqb
      have hstj : step q P { c₁ with pc := base + 2 + codeSize (body.fill h) } =
          some { c₁ with pc := base } := step_jump hj
      have hpre : RunsTo q P W (k₁ + 2) { c with pc := base } { c₁ with pc := base } :=
        ((RunsTo.cons hw hst hrun).snoc hstj (wordsBounded_setPc.mpr e₁.wb_right)).cast
          (by omega)
      exact CallRuns.prefix hpre (ih₂ hq' y hy)

/-- **The calls of a run from the initial configuration**, for a program `q` whose code starts
with `compile S 0`, `S = s.fill h`: for every logged call `⟨t, c, c', k⟩` there is a site holding
the code of `h` such that the machine run of `q` from `initConfig` is at the entry `c` (with
`pc := site`) after `t` steps and at the exit `c'` (with `pc := site + codeSize h`) after
`t + k` steps. -/
theorem ExecH.callRuns_top {P : Polygon} {W : ℕ} {h s : Stmt} {c' : Config} {k : ℕ}
    {L : List Call} (e : ExecH P W (Exec P W h) s initConfig c' k L) {q : Program}
    (hq : SubAt (compile (s.fill h) 0) q 0) :
    ∀ x ∈ L, ∃ site, SubAt (compile h site) q site ∧
      run q P x.t initConfig = some { x.c with pc := site } ∧
      run q P (x.t + x.k) initConfig = some { x.c' with pc := site + codeSize h } := by
  intro x hx
  obtain ⟨site, hs, r1, r2⟩ := e.callRuns hq x hx
  exact ⟨site, hs, r1.1, r2.1⟩

/-- **The logged calls are ordered and disjoint in time**: each call ends (`t + k`) by the end of
the run, and every call ends before the next one starts. -/
theorem ExecH.log_ordered {P : Polygon} {W : ℕ} {R : Config → Config → ℕ → Prop} {s : Stmt}
    {c c' : Config} {k : ℕ} {L : List Call} (e : ExecH P W R s c c' k L) :
    (∀ x ∈ L, x.t + x.k ≤ k) ∧ L.Pairwise (fun x y => x.t + x.k ≤ y.t) := by
  induction e with
  | skip _ => simp
  | instr _ _ _ _ _ => simp
  | call _ _ _ => simp
  | @seq s t c c₁ c₂ k₁ k₂ L₁ L₂ _ _ ih₁ ih₂ =>
    obtain ⟨b₁, p₁⟩ := ih₁
    obtain ⟨b₂, p₂⟩ := ih₂
    refine ⟨fun x hx => ?_, List.pairwise_append.2 ⟨p₁, ?_, fun x hx y hy => ?_⟩⟩
    · rcases List.mem_append.1 hx with hx | hx
      · have := b₁ x hx; omega
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
        have := b₂ y hy; simp only [Call.shift_t, Call.shift_k]; omega
    · rw [List.pairwise_map]
      exact p₂.imp fun h => by simp only [Call.shift_t, Call.shift_k]; omega
    · obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
      have := b₁ x hx; simp only [Call.shift_t]; omega
  | ifLtN_true _ _ ih | ifLtN_false _ _ ih | ifLtR_true _ _ ih | ifLtR_false _ _ ih =>
    obtain ⟨b, p⟩ := ih
    refine ⟨fun x hx => ?_, ?_⟩
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      have := b y hy; simp only [Call.shift_t, Call.shift_k]; omega
    · rw [List.pairwise_map]
      exact p.imp fun h => by simp only [Call.shift_t, Call.shift_k]; omega
  | whileLtN_false _ _ | whileLtR_false _ _ => simp
  | @whileLtN_true a b body c c₁ c' k₁ k₂ L₁ L₂ _ _ _ ih₁ ih₂ =>
    obtain ⟨b₁, p₁⟩ := ih₁
    obtain ⟨b₂, p₂⟩ := ih₂
    refine ⟨fun x hx => ?_, List.pairwise_append.2 ⟨?_, ?_, fun x hx y hy => ?_⟩⟩
    · rcases List.mem_append.1 hx with hx | hx
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
        have := b₁ y hy; simp only [Call.shift_t, Call.shift_k]; omega
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
        have := b₂ y hy; simp only [Call.shift_t, Call.shift_k]; omega
    · rw [List.pairwise_map]
      exact p₁.imp fun h => by simp only [Call.shift_t, Call.shift_k]; omega
    · rw [List.pairwise_map]
      exact p₂.imp fun h => by simp only [Call.shift_t, Call.shift_k]; omega
    · obtain ⟨x₀, hx₀, rfl⟩ := List.mem_map.1 hx
      obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
      have := b₁ x₀ hx₀; simp only [Call.shift_t, Call.shift_k]; omega
  | @whileLtR_true a b body c c₁ c' k₁ k₂ L₁ L₂ _ _ _ ih₁ ih₂ =>
    obtain ⟨b₁, p₁⟩ := ih₁
    obtain ⟨b₂, p₂⟩ := ih₂
    refine ⟨fun x hx => ?_, List.pairwise_append.2 ⟨?_, ?_, fun x hx y hy => ?_⟩⟩
    · rcases List.mem_append.1 hx with hx | hx
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
        have := b₁ y hy; simp only [Call.shift_t, Call.shift_k]; omega
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
        have := b₂ y hy; simp only [Call.shift_t, Call.shift_k]; omega
    · rw [List.pairwise_map]
      exact p₁.imp fun h => by simp only [Call.shift_t, Call.shift_k]; omega
    · rw [List.pairwise_map]
      exact p₂.imp fun h => by simp only [Call.shift_t, Call.shift_k]; omega
    · obtain ⟨x₀, hx₀, rfl⟩ := List.mem_map.1 hx
      obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
      have := b₁ x₀ hx₀; simp only [Call.shift_t, Call.shift_k]; omega

end

end Chazelle.Refinement
