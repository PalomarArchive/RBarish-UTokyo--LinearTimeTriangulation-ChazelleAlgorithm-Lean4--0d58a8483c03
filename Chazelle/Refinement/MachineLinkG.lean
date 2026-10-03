module

public import Chazelle.Refinement.MachineLink
public import Chazelle.Refinement.Template
public import Chazelle.Hardening.Program.Guard
public meta import Chazelle.Hardening.Program.StmtOKGen

/-!
# Refinement, part 11: the merge calls in the runs of the named programs

The logged merge calls of an observed run of the template `chazelleStmtH` are calls of the
machine programs:

* **unguarded** (`chazelleProgramUnguarded = compile chazelleStmt 0 ++ [halt]`):
  `chazelleProgramUnguarded_calls`: every logged call `⟨t, c, c', k⟩` is, in the run of the
  program from `initConfig`, the configuration `c` (at a site holding the code of `chzMerge`)
  after `t` steps and `c'` (at the end of that code) after `t + k` steps;
* **guarded** (`chazelleProgram = compile (guard chazelleT chazelleStmt) 0 ++ [halt]`, the named
  program): `chazelleProgram_calls`: the log corresponds call by call, in order
  (`List.Forall₂ (GuardRel n chazelleT)`), to calls of the guarded merge procedure
  `guard chazelleT chzMerge` in the run of `chazelleProgram` from `initConfig`, at times at most
  `4 t` and with counts at most `4 k`, whose entry and exit configurations are those of the
  logged call except for the guard register `chazelleT = 2^40` (`setT`).  This is the time map of
  the guard (`Exec.guard`, `Hardening/Program/Guard.lean`), extended to observed runs
  (`ExecH.guard`, with `guard_fill : guard t (s.fill h) = (guard t s).fill (guard t h)`).
-/

namespace Chazelle.Refinement

open Chazelle Chazelle.Machine Chazelle.Machine.Stmt Chazelle.Hardening.Program

@[expose] public section

/-! ## Guarding a template -/

/-- The guarded form of an instruction other than the marker has no marker. -/
theorem noHook_guardInstr {t : ℕ} {i : Instr} (hi : isHook i = false) :
    NoHook (guardInstr t i) := by
  cases i with
  | readX r a => exact .seq (.instr rfl) (.ifLtN (.instr rfl) (.instr rfl))
  | readY r a => exact .seq (.instr rfl) (.ifLtN (.instr rfl) (.instr rfl))
  | _ => exact .instr hi

/-- **Guarding commutes with filling.** -/
theorem guard_fill (t : ℕ) (h : Stmt) :
    ∀ s : Stmt, guard t (s.fill h) = (guard t s).fill (guard t h)
  | .skip => rfl
  | .instr i => by
    by_cases hi : isHook i = true
    · obtain rfl : i = hookI := (isHook_iff i).1 hi
      rfl
    · simp only [Bool.not_eq_true] at hi
      rw [fill_instr_of_not hi]
      exact ((noHook_guardInstr hi).fill_eq _).symm
  | .seq a b => by simp only [fill_seq, Hardening.Program.guard, guard_fill t h a, guard_fill t h b]
  | .ifLtN x y a b => by
    simp only [fill_ifLtN, Hardening.Program.guard, guard_fill t h a, guard_fill t h b]
  | .ifLtR x y a b => by
    simp only [fill_ifLtR, Hardening.Program.guard, guard_fill t h a, guard_fill t h b]
  | .whileLtN x y a => by simp only [fill_whileLtN, Hardening.Program.guard, guard_fill t h a]
  | .whileLtR x y a => by simp only [fill_whileLtR, Hardening.Program.guard, guard_fill t h a]

/-- **A logged call and its guarded counterpart**: the entry and exit configurations agree except
for the guard register `T` (set to values `≤ n`), the count and the start time are at most four
times larger. -/
def GuardRel (n T : ℕ) (x x' : Call) : Prop :=
  ∃ v v', v ≤ n ∧ v' ≤ n ∧ x'.c = setT T v x.c ∧ x'.c' = setT T v' x.c' ∧ x'.k ≤ 4 * x.k ∧
    x'.t ≤ 4 * x.t

theorem GuardRel.shift {n T : ℕ} {x x' : Call} (h : GuardRel n T x x') {d d' : ℕ}
    (hd : d' ≤ 4 * d) : GuardRel n T (x.shift d) (x'.shift d') := by
  obtain ⟨v, v', hv, hv', h1, h2, h3, h4⟩ := h
  exact ⟨v, v', hv, hv', h1, h2, h3, by simp only [Call.shift_t]; omega⟩

theorem forall₂_guardRel_shift {n T : ℕ} {L L' : List Call}
    (h : List.Forall₂ (GuardRel n T) L L') {d d' : ℕ} (hd : d' ≤ 4 * d) :
    List.Forall₂ (GuardRel n T) (L.map (Call.shift d)) (L'.map (Call.shift d')) := by
  rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
  exact h.imp fun _ _ hx => hx.shift hd

theorem bne_ne' {a t : ℕ} (h : (a != t) = true) : a ≠ t := by simpa using h

/-- **Simulation of an observed run by the guarded template** (`Exec.guard` for `ExecH`): from
`setT t v c` (`v ≤ n`) the guarded template, with calls of the guarded procedure, reaches
`setT t v' c'` in at most `4 k` steps, its log corresponding call by call to the original one. -/
theorem ExecH.guard {P : Polygon} {W : ℕ} {h s : Stmt} {c c' : Config} {k : ℕ} {L : List Call}
    (e : ExecH P W (Exec P W h) s c c' k L) {t : ℕ} (hok : StmtOK t (s.fill h)) (hn : P.n ≤ W)
    {v : ℕ} (hv : v ≤ P.n) :
    ∃ k' v' L', ExecH P W (Exec P W (Hardening.Program.guard t h)) (Hardening.Program.guard t s)
      (setT t v c) (setT t v' c') k' L' ∧ k' ≤ 4 * k ∧ v' ≤ P.n ∧
        List.Forall₂ (GuardRel P.n t) L L' := by
  induction e generalizing v with
  | skip hw => exact ⟨0, v, [], .skip (setT_wb hw (hv.trans hn)), le_rfl, hv, .nil⟩
  | @instr ins c c' hi hs he hw hw' =>
    rw [fill_instr_of_not hi] at hok
    obtain ⟨k', v', eS, hk', hv'⟩ := Exec.guard (Exec.instr hs he hw hw') hok hn hv
    exact ⟨k', v', [], ExecH.ofExec_noHook (noHook_guardInstr hi) eS.toExec, hk', hv', .nil⟩
  | @call c c' k hc hw hw' =>
    obtain ⟨k', v', eS, hk', hv'⟩ := Exec.guard hc hok hn hv
    have e' := eS.toExec
    exact ⟨k', v', [⟨0, setT t v c, setT t v' c', k'⟩], ExecH.call e' e'.wb_left e'.wb_right,
      hk', hv', .cons ⟨v, v', hv, hv', rfl, rfl, hk', le_rfl⟩ .nil⟩
  | seq _ _ ih₁ ih₂ =>
    rw [fill_seq] at hok
    cases hok with
    | seq h₁ h₂ =>
      obtain ⟨k₁, v₁, L₁, e₁, hk₁, hv₁, hR₁⟩ := ih₁ h₁ hv
      obtain ⟨k₂, v₂, L₂, e₂, hk₂, hv₂, hR₂⟩ := ih₂ h₂ hv₁
      exact ⟨k₁ + k₂, v₂, L₁ ++ L₂.map (Call.shift k₁), .seq e₁ e₂, by omega, hv₂,
        List.rel_append hR₁ (forall₂_guardRel_shift hR₂ hk₁)⟩
  | ifLtN_true ht _ ih =>
    rw [fill_ifLtN] at hok
    cases hok with
    | ifLtN ha hb h₁ _ =>
      obtain ⟨k₁, v₁, L₁, e₁, hk₁, hv₁, hR₁⟩ := ih h₁ hv
      refine ⟨k₁ + 1, v₁, L₁.map (Call.shift 1), .ifLtN_true ?_ e₁, by omega, hv₁,
        forall₂_guardRel_shift hR₁ (by omega)⟩
      rwa [setT_nreg_ne (bne_ne' ha), setT_nreg_ne (bne_ne' hb)]
  | ifLtN_false ht _ ih =>
    rw [fill_ifLtN] at hok
    cases hok with
    | ifLtN ha hb _ h₂ =>
      obtain ⟨k₁, v₁, L₁, e₁, hk₁, hv₁, hR₁⟩ := ih h₂ hv
      refine ⟨k₁ + 2, v₁, L₁.map (Call.shift 1), .ifLtN_false ?_ e₁, by omega, hv₁,
        forall₂_guardRel_shift hR₁ (by omega)⟩
      rwa [setT_nreg_ne (bne_ne' ha), setT_nreg_ne (bne_ne' hb)]
  | ifLtR_true ht _ ih =>
    rw [fill_ifLtR] at hok
    cases hok with
    | ifLtR h₁ _ =>
      obtain ⟨k₁, v₁, L₁, e₁, hk₁, hv₁, hR₁⟩ := ih h₁ hv
      exact ⟨k₁ + 1, v₁, L₁.map (Call.shift 1), .ifLtR_true ht e₁, by omega, hv₁,
        forall₂_guardRel_shift hR₁ (by omega)⟩
  | ifLtR_false ht _ ih =>
    rw [fill_ifLtR] at hok
    cases hok with
    | ifLtR _ h₂ =>
      obtain ⟨k₁, v₁, L₁, e₁, hk₁, hv₁, hR₁⟩ := ih h₂ hv
      exact ⟨k₁ + 2, v₁, L₁.map (Call.shift 1), .ifLtR_false ht e₁, by omega, hv₁,
        forall₂_guardRel_shift hR₁ (by omega)⟩
  | whileLtN_false ht hw =>
    rw [fill_whileLtN] at hok
    cases hok with
    | whileLtN ha hb _ =>
      refine ⟨2, v, [], .whileLtN_false ?_ (setT_wb hw (hv.trans hn)), by omega, hv, .nil⟩
      rwa [setT_nreg_ne (bne_ne' ha), setT_nreg_ne (bne_ne' hb)]
  | whileLtN_true ht _ _ ih₁ ih₂ =>
    have hok' := hok
    rw [fill_whileLtN] at hok
    cases hok with
    | whileLtN ha hb h₁ =>
      obtain ⟨k₁, v₁, L₁, e₁, hk₁, hv₁, hR₁⟩ := ih₁ h₁ hv
      obtain ⟨k₂, v₂, L₂, e₂, hk₂, hv₂, hR₂⟩ := ih₂ hok' hv₁
      refine ⟨k₁ + 2 + k₂, v₂,
        L₁.map (Call.shift 1) ++ L₂.map (Call.shift (k₁ + 2)),
        .whileLtN_true ?_ e₁ e₂, by omega, hv₂,
        List.rel_append (forall₂_guardRel_shift hR₁ (by omega))
          (forall₂_guardRel_shift hR₂ (by omega))⟩
      rwa [setT_nreg_ne (bne_ne' ha), setT_nreg_ne (bne_ne' hb)]
  | whileLtR_false ht hw =>
    exact ⟨2, v, [], .whileLtR_false ht (setT_wb hw (hv.trans hn)), by omega, hv, .nil⟩
  | whileLtR_true ht _ _ ih₁ ih₂ =>
    have hok' := hok
    rw [fill_whileLtR] at hok
    cases hok with
    | whileLtR h₁ =>
      obtain ⟨k₁, v₁, L₁, e₁, hk₁, hv₁, hR₁⟩ := ih₁ h₁ hv
      obtain ⟨k₂, v₂, L₂, e₂, hk₂, hv₂, hR₂⟩ := ih₂ hok' hv₁
      exact ⟨k₁ + 2 + k₂, v₂,
        L₁.map (Call.shift 1) ++ L₂.map (Call.shift (k₁ + 2)),
        .whileLtR_true ht e₁ e₂, by omega, hv₂,
        List.rel_append (forall₂_guardRel_shift hR₁ (by omega))
          (forall₂_guardRel_shift hR₂ (by omega))⟩

/-- The guard register of the initial configuration is `0`. -/
theorem setT_zero_initConfig (t : ℕ) : setT t 0 initConfig = initConfig := by
  unfold setT
  congr 1
  funext j
  unfold upd
  split <;> rfl

/-! ## The named programs -/

/-- `chazelleStmt` meets the syntactic condition of the guard (DAG-shaped proof, as in
`Correct.lean`). -/
theorem stmtOK_chazelleStmt : StmtOK chazelleT chazelleStmt := by stmt_ok

/-- **The merge calls in the run of the unguarded program.** -/
theorem chazelleProgramUnguarded_calls {P : Polygon} {W k : ℕ} {cf : Config} {L : List Call}
    (e : ExecH P W (Exec P W chzMerge) chazelleStmtH initConfig cf k L) :
    ∀ x ∈ L, ∃ site, SubAt (compile chzMerge site) chazelleProgramUnguarded site ∧
      run chazelleProgramUnguarded P x.t initConfig = some { x.c with pc := site } ∧
      run chazelleProgramUnguarded P (x.t + x.k) initConfig =
        some { x.c' with pc := site + codeSize chzMerge } :=
  e.callRuns_top (by rw [chazelleStmtH_fill]; exact SubAt.append_left _ _)

/-- **The merge calls in the run of the named (guarded) program**: the log of an observed run of
the template corresponds, call by call and in order, to calls of the guarded merge procedure in
the run of `chazelleProgram` from `initConfig` (configurations equal up to the guard register,
times and counts at most four times larger; the calls are ordered and disjoint in time). -/
theorem chazelleProgram_calls {P : Polygon} {W k : ℕ} {cf : Config} {L : List Call}
    (e : ExecH P W (Exec P W chzMerge) chazelleStmtH initConfig cf k L) (hn : P.n ≤ W) :
    ∃ L', List.Forall₂ (GuardRel P.n chazelleT) L L' ∧
      L'.Pairwise (fun x y => x.t + x.k ≤ y.t) ∧
      ∀ x ∈ L', ∃ site, SubAt (compile (Hardening.Program.guard chazelleT chzMerge) site)
          chazelleProgram site ∧
        run chazelleProgram P x.t initConfig = some { x.c with pc := site } ∧
        run chazelleProgram P (x.t + x.k) initConfig =
          some { x.c' with
            pc := site + codeSize (Hardening.Program.guard chazelleT chzMerge) } := by
  have hok : StmtOK chazelleT (chazelleStmtH.fill chzMerge) := by
    rw [chazelleStmtH_fill]; exact stmtOK_chazelleStmt
  obtain ⟨k', v', L', e', -, -, hR⟩ := e.guard hok hn (Nat.zero_le _)
  rw [setT_zero_initConfig] at e'
  refine ⟨L', hR, e'.log_ordered.2, e'.callRuns_top ?_⟩
  rw [← guard_fill, chazelleStmtH_fill]
  exact SubAt.append_left _ _

end

end Chazelle.Refinement
