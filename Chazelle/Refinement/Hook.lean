module

public import Chazelle.Core.SpecRam

/-!
# Refinement, part 1: observing the calls of a hook

The refinement theorem (`docs/hardening/refinement-design.md`) observes every call of the merge
procedure `chzMerge` during the run of the program.  The program is written as a **template**
in which every call site holds the marker statement `hook` (one instruction on the register
`hookReg = 2^40 + 1`, used nowhere in the program); `Stmt.fill h s` puts the procedure `h` at
every marker of `s`.

`ExecH P W R s c c' k L` is the big-step semantics `Exec` of the template `s`, in which every
execution of a marker is a **call**: a step `c → c'` of `k` instructions allowed by the relation
`R`, recorded in the log `L` with its start time (relative to the start of `s`, counted in
executed machine instructions, as in the compiled code).  The rules are those of `Exec`, plus
`call`; an ordinary instruction must not be the marker, so the log of an execution is canonical
(every marker execution is recorded, and nothing else).

* `exec_fill_iff`: the executions of `s.fill h` are exactly the executions of the template with
  calls of `h` (`R = Exec P W h`), the log being unique (`ExecH.det`).
* `MeetsH`: the judgement `Meets` with a log property; `MeetsH.toMeets`, `MeetsH.ofMeets`,
  `MeetsH.call`, `MeetsH.seq`.
-/

namespace Chazelle.Refinement

open Chazelle.Machine Chazelle.Core

@[expose] public section

/-! ## The marker -/

/-- The hook register `2^40 + 1` (the read guards use `2^40`). -/
def hookReg : ℕ := 1099511627777

/-- The marker instruction. -/
def hookI : Instr := .constN hookReg 0

/-- The marker statement. -/
def hook : Stmt := .instr hookI

/-- Whether an instruction is the marker (a decidable test on two numerals). -/
def isHook : Instr → Bool
  | .constN r k => r == hookReg && k == 0
  | _ => false

theorem isHook_iff (i : Instr) : isHook i = true ↔ i = hookI := by
  cases i <;> simp [isHook, hookI]

/-- **Filling a template**: replace every marker of `s` by `h` (`s.fill h`). -/
def _root_.Chazelle.Machine.Stmt.fill : Stmt → Stmt → Stmt
  | .skip, _ => .skip
  | .instr i, h => if isHook i then h else .instr i
  | .seq s t, h => .seq (s.fill h) (t.fill h)
  | .ifLtN a b t e, h => .ifLtN a b (t.fill h) (e.fill h)
  | .ifLtR a b t e, h => .ifLtR a b (t.fill h) (e.fill h)
  | .whileLtN a b body, h => .whileLtN a b (body.fill h)
  | .whileLtR a b body, h => .whileLtR a b (body.fill h)

@[simp] theorem fill_skip (h : Stmt) : Stmt.skip.fill h = .skip := rfl
@[simp] theorem fill_hook (h : Stmt) : hook.fill h = h := rfl
@[simp] theorem fill_seq (h s t : Stmt) : (Stmt.seq s t).fill h = .seq (s.fill h) (t.fill h) := rfl
@[simp] theorem fill_ifLtN (h : Stmt) (a b : ℕ) (t e : Stmt) :
    (Stmt.ifLtN a b t e).fill h = .ifLtN a b (t.fill h) (e.fill h) := rfl
@[simp] theorem fill_ifLtR (h : Stmt) (a b : ℕ) (t e : Stmt) :
    (Stmt.ifLtR a b t e).fill h = .ifLtR a b (t.fill h) (e.fill h) := rfl
@[simp] theorem fill_whileLtN (h : Stmt) (a b : ℕ) (body : Stmt) :
    (Stmt.whileLtN a b body).fill h = .whileLtN a b (body.fill h) := rfl
@[simp] theorem fill_whileLtR (h : Stmt) (a b : ℕ) (body : Stmt) :
    (Stmt.whileLtR a b body).fill h = .whileLtR a b (body.fill h) := rfl

theorem fill_instr_of_not {h : Stmt} {i : Instr} (hi : isHook i = false) :
    (Stmt.instr i).fill h = .instr i := by
  simp [Stmt.fill, hi]

/-- **No marker** in a statement. -/
inductive NoHook : Stmt → Prop
  | skip : NoHook .skip
  | instr {i : Instr} : isHook i = false → NoHook (.instr i)
  | seq {s t : Stmt} : NoHook s → NoHook t → NoHook (.seq s t)
  | ifLtN {a b : ℕ} {t e : Stmt} : NoHook t → NoHook e → NoHook (.ifLtN a b t e)
  | ifLtR {a b : ℕ} {t e : Stmt} : NoHook t → NoHook e → NoHook (.ifLtR a b t e)
  | whileLtN {a b : ℕ} {body : Stmt} : NoHook body → NoHook (.whileLtN a b body)
  | whileLtR {a b : ℕ} {body : Stmt} : NoHook body → NoHook (.whileLtR a b body)

/-- A statement without marker is its own filling. -/
theorem NoHook.fill_eq {s : Stmt} (hs : NoHook s) (h : Stmt) : s.fill h = s := by
  induction hs with
  | skip => rfl
  | instr hi => exact fill_instr_of_not hi
  | seq _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | ifLtN _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | ifLtR _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | whileLtN _ ih => simp [ih]
  | whileLtR _ ih => simp [ih]

theorem NoHook.block : ∀ {l : List Instr}, (∀ i ∈ l, isHook i = false) → NoHook (Stmt.block l)
  | [], _ => .skip
  | i :: l, h => by
    rw [Stmt.block_cons]
    exact .seq (.instr (h i (by simp)))
      (NoHook.block (l := l) fun x hx => h x (List.mem_cons_of_mem _ hx))

/-! ## Calls and the observed semantics -/

/-- One call of the hook: its start time (relative), entry and exit configurations, and its
number of executed instructions. -/
structure Call where
  /-- Start time, relative to the start of the enclosing execution. -/
  t : ℕ
  /-- The configuration on entry. -/
  c : Config
  /-- The configuration on exit. -/
  c' : Config
  /-- The number of instructions executed by the call. -/
  k : ℕ

/-- Shift the start time of a call. -/
def Call.shift (d : ℕ) (e : Call) : Call := { e with t := e.t + d }

@[simp] theorem Call.shift_c (d : ℕ) (e : Call) : (e.shift d).c = e.c := rfl
@[simp] theorem Call.shift_c' (d : ℕ) (e : Call) : (e.shift d).c' = e.c' := rfl
@[simp] theorem Call.shift_k (d : ℕ) (e : Call) : (e.shift d).k = e.k := rfl
@[simp] theorem Call.shift_t (d : ℕ) (e : Call) : (e.shift d).t = e.t + d := rfl

theorem Call.shift_shift (d d' : ℕ) (e : Call) : (e.shift d).shift d' = e.shift (d + d') := by
  simp [Call.shift, Nat.add_assoc]

/-- **The observed semantics of a template.**  The rules of `Exec`, an ordinary instruction
being different from the marker, plus `call`: an execution of the marker is a step allowed by
`R`, logged with start time `0`.  Start times follow the compiled code (`compile`): the branch of
an `if` and the body of a `while` start one instruction after the test, the next round of a
`while` two instructions after the end of the body. -/
inductive ExecH (P : Polygon) (W : ℕ) (R : Config → Config → ℕ → Prop) :
    Stmt → Config → Config → ℕ → List Call → Prop
  | skip {c : Config} : WordsBounded W c → ExecH P W R .skip c c 0 []
  | instr {ins : Instr} {c c' : Config} : isHook ins = false → ins.IsStraight →
      ins.effect P c = some c' → WordsBounded W c → WordsBounded W c' →
      ExecH P W R (.instr ins) c c' 1 []
  | call {c c' : Config} {k : ℕ} : R c c' k → WordsBounded W c → WordsBounded W c' →
      ExecH P W R hook c c' k [⟨0, c, c', k⟩]
  | seq {s t : Stmt} {c c₁ c₂ : Config} {k₁ k₂ : ℕ} {L₁ L₂ : List Call} :
      ExecH P W R s c c₁ k₁ L₁ → ExecH P W R t c₁ c₂ k₂ L₂ →
      ExecH P W R (.seq s t) c c₂ (k₁ + k₂) (L₁ ++ L₂.map (Call.shift k₁))
  | ifLtN_true {a b : ℕ} {t e : Stmt} {c c' : Config} {k : ℕ} {L : List Call} :
      c.nreg a < c.nreg b → ExecH P W R t c c' k L →
      ExecH P W R (.ifLtN a b t e) c c' (k + 1) (L.map (Call.shift 1))
  | ifLtN_false {a b : ℕ} {t e : Stmt} {c c' : Config} {k : ℕ} {L : List Call} :
      ¬ c.nreg a < c.nreg b → ExecH P W R e c c' k L →
      ExecH P W R (.ifLtN a b t e) c c' (k + 2) (L.map (Call.shift 1))
  | ifLtR_true {a b : ℕ} {t e : Stmt} {c c' : Config} {k : ℕ} {L : List Call} :
      c.rreg a < c.rreg b → ExecH P W R t c c' k L →
      ExecH P W R (.ifLtR a b t e) c c' (k + 1) (L.map (Call.shift 1))
  | ifLtR_false {a b : ℕ} {t e : Stmt} {c c' : Config} {k : ℕ} {L : List Call} :
      ¬ c.rreg a < c.rreg b → ExecH P W R e c c' k L →
      ExecH P W R (.ifLtR a b t e) c c' (k + 2) (L.map (Call.shift 1))
  | whileLtN_false {a b : ℕ} {body : Stmt} {c : Config} : ¬ c.nreg a < c.nreg b →
      WordsBounded W c → ExecH P W R (.whileLtN a b body) c c 2 []
  | whileLtN_true {a b : ℕ} {body : Stmt} {c c₁ c' : Config} {k₁ k₂ : ℕ} {L₁ L₂ : List Call} :
      c.nreg a < c.nreg b → ExecH P W R body c c₁ k₁ L₁ →
      ExecH P W R (.whileLtN a b body) c₁ c' k₂ L₂ →
      ExecH P W R (.whileLtN a b body) c c' (k₁ + 2 + k₂)
        (L₁.map (Call.shift 1) ++ L₂.map (Call.shift (k₁ + 2)))
  | whileLtR_false {a b : ℕ} {body : Stmt} {c : Config} : ¬ c.rreg a < c.rreg b →
      WordsBounded W c → ExecH P W R (.whileLtR a b body) c c 2 []
  | whileLtR_true {a b : ℕ} {body : Stmt} {c c₁ c' : Config} {k₁ k₂ : ℕ} {L₁ L₂ : List Call} :
      c.rreg a < c.rreg b → ExecH P W R body c c₁ k₁ L₁ →
      ExecH P W R (.whileLtR a b body) c₁ c' k₂ L₂ →
      ExecH P W R (.whileLtR a b body) c c' (k₁ + 2 + k₂)
        (L₁.map (Call.shift 1) ++ L₂.map (Call.shift (k₁ + 2)))

namespace ExecH

variable {P : Polygon} {W : ℕ} {R : Config → Config → ℕ → Prop}

/-- Erasing the log: an observed execution of a template with calls of `h` is an execution of
the filled program. -/
theorem erase {h : Stmt} {s : Stmt} {c c' : Config} {k : ℕ} {L : List Call}
    (e : ExecH P W (Exec P W h) s c c' k L) : Exec P W (s.fill h) c c' k := by
  induction e with
  | skip hw => exact .skip hw
  | instr hi hs he hw hw' => rw [fill_instr_of_not hi]; exact .instr hs he hw hw'
  | call hR _ _ => exact hR
  | seq _ _ ih₁ ih₂ => exact .seq ih₁ ih₂
  | ifLtN_true ht _ ih => exact .ifLtN_true ht ih
  | ifLtN_false ht _ ih => exact .ifLtN_false ht ih
  | ifLtR_true ht _ ih => exact .ifLtR_true ht ih
  | ifLtR_false ht _ ih => exact .ifLtR_false ht ih
  | whileLtN_false ht hw => exact .whileLtN_false ht hw
  | whileLtN_true ht _ _ ih₁ ih₂ => exact .whileLtN_true ht ih₁ ih₂
  | whileLtR_false ht hw => exact .whileLtR_false ht hw
  | whileLtR_true ht _ _ ih₁ ih₂ => exact .whileLtR_true ht ih₁ ih₂

/-- A template without markers has an observed execution with empty log. -/
theorem ofExec_noHook {s : Stmt} (hs : NoHook s) {c c' : Config} {k : ℕ}
    (e : Exec P W s c c' k) : ExecH P W R s c c' k [] := by
  induction e with
  | skip hw => exact .skip hw
  | instr hst he hw hw' =>
    cases hs with
    | instr hi => exact .instr hi hst he hw hw'
  | seq _ _ ih₁ ih₂ =>
    cases hs with
    | seq h₁ h₂ => simpa using ExecH.seq (ih₁ h₁) (ih₂ h₂)
  | ifLtN_true ht _ ih =>
    cases hs with
    | ifLtN h₁ _ => simpa using ExecH.ifLtN_true (e := _) ht (ih h₁)
  | ifLtN_false ht _ ih =>
    cases hs with
    | ifLtN _ h₂ => simpa using ExecH.ifLtN_false (t := _) ht (ih h₂)
  | ifLtR_true ht _ ih =>
    cases hs with
    | ifLtR h₁ _ => simpa using ExecH.ifLtR_true (e := _) ht (ih h₁)
  | ifLtR_false ht _ ih =>
    cases hs with
    | ifLtR _ h₂ => simpa using ExecH.ifLtR_false (t := _) ht (ih h₂)
  | whileLtN_false ht hw => exact .whileLtN_false ht hw
  | whileLtN_true ht _ _ ih₁ ih₂ =>
    cases hs with
    | whileLtN h₁ => simpa using ExecH.whileLtN_true ht (ih₁ h₁) (ih₂ (.whileLtN h₁))
  | whileLtR_false ht hw => exact .whileLtR_false ht hw
  | whileLtR_true ht _ _ ih₁ ih₂ =>
    cases hs with
    | whileLtR h₁ => simpa using ExecH.whileLtR_true ht (ih₁ h₁) (ih₂ (.whileLtR h₁))

/-- **Every execution of a filled template is observed.** -/
theorem ofExec_fill {h : Stmt} :
    ∀ (s : Stmt) {c c' : Config} {k : ℕ}, Exec P W (s.fill h) c c' k →
      ∃ L, ExecH P W (Exec P W h) s c c' k L
  | .skip, _, _, _, e => by
    cases e with
    | skip hw => exact ⟨[], .skip hw⟩
  | .instr i, _, _, _, e => by
    by_cases hi : isHook i = true
    · have : i = hookI := (isHook_iff i).1 hi
      subst this
      exact ⟨_, .call e e.wb_left e.wb_right⟩
    · simp only [Bool.not_eq_true] at hi
      rw [fill_instr_of_not hi] at e
      cases e with
      | instr hs he hw hw' => exact ⟨[], .instr hi hs he hw hw'⟩
  | .seq s t, _, _, _, e => by
    cases e with
    | seq e₁ e₂ =>
      obtain ⟨L₁, h₁⟩ := ofExec_fill s e₁
      obtain ⟨L₂, h₂⟩ := ofExec_fill t e₂
      exact ⟨_, .seq h₁ h₂⟩
  | .ifLtN a b t f, _, _, _, e => by
    cases e with
    | ifLtN_true ht e₁ =>
      obtain ⟨L, h₁⟩ := ofExec_fill t e₁
      exact ⟨_, .ifLtN_true ht h₁⟩
    | ifLtN_false ht e₁ =>
      obtain ⟨L, h₁⟩ := ofExec_fill f e₁
      exact ⟨_, .ifLtN_false ht h₁⟩
  | .ifLtR a b t f, _, _, _, e => by
    cases e with
    | ifLtR_true ht e₁ =>
      obtain ⟨L, h₁⟩ := ofExec_fill t e₁
      exact ⟨_, .ifLtR_true ht h₁⟩
    | ifLtR_false ht e₁ =>
      obtain ⟨L, h₁⟩ := ofExec_fill f e₁
      exact ⟨_, .ifLtR_false ht h₁⟩
  | .whileLtN a b body, c, c', k, e => by
    generalize hS : (Stmt.whileLtN a b body).fill h = S at e
    induction e with
    | whileLtN_false ht hw =>
      simp only [fill_whileLtN, Stmt.whileLtN.injEq] at hS
      obtain ⟨rfl, rfl, -⟩ := hS
      exact ⟨[], .whileLtN_false ht hw⟩
    | whileLtN_true ht e₁ _ _ ih₂ =>
      simp only [fill_whileLtN, Stmt.whileLtN.injEq] at hS
      obtain ⟨rfl, rfl, rfl⟩ := hS
      obtain ⟨L₁, h₁⟩ := ofExec_fill body e₁
      obtain ⟨L₂, h₂⟩ := ih₂ rfl
      exact ⟨_, .whileLtN_true ht h₁ h₂⟩
    | _ => simp at hS
  | .whileLtR a b body, c, c', k, e => by
    generalize hS : (Stmt.whileLtR a b body).fill h = S at e
    induction e with
    | whileLtR_false ht hw =>
      simp only [fill_whileLtR, Stmt.whileLtR.injEq] at hS
      obtain ⟨rfl, rfl, -⟩ := hS
      exact ⟨[], .whileLtR_false ht hw⟩
    | whileLtR_true ht e₁ _ _ ih₂ =>
      simp only [fill_whileLtR, Stmt.whileLtR.injEq] at hS
      obtain ⟨rfl, rfl, rfl⟩ := hS
      obtain ⟨L₁, h₁⟩ := ofExec_fill body e₁
      obtain ⟨L₂, h₂⟩ := ih₂ rfl
      exact ⟨_, .whileLtR_true ht h₁ h₂⟩
    | _ => simp at hS

end ExecH

namespace ExecH

variable {P : Polygon} {W : ℕ} {R : Config → Config → ℕ → Prop}

/-- The starting configuration of an observed execution is word-bounded. -/
theorem wb_left {s : Stmt} {c c' : Config} {k : ℕ} {L : List Call}
    (h : ExecH P W R s c c' k L) : WordsBounded W c := by
  induction h with
  | skip hw => exact hw
  | instr _ _ _ hw _ => exact hw
  | call _ hw _ => exact hw
  | seq _ _ ih₁ _ => exact ih₁
  | ifLtN_true _ _ ih => exact ih
  | ifLtN_false _ _ ih => exact ih
  | ifLtR_true _ _ ih => exact ih
  | ifLtR_false _ _ ih => exact ih
  | whileLtN_false _ hw => exact hw
  | whileLtN_true _ _ _ ih₁ _ => exact ih₁
  | whileLtR_false _ hw => exact hw
  | whileLtR_true _ _ _ ih₁ _ => exact ih₁

/-- The final configuration of an observed execution is word-bounded. -/
theorem wb_right {s : Stmt} {c c' : Config} {k : ℕ} {L : List Call}
    (h : ExecH P W R s c c' k L) : WordsBounded W c' := by
  induction h with
  | skip hw => exact hw
  | instr _ _ _ _ hw => exact hw
  | call _ _ hw => exact hw
  | seq _ _ _ ih₂ => exact ih₂
  | ifLtN_true _ _ ih => exact ih
  | ifLtN_false _ _ ih => exact ih
  | ifLtR_true _ _ ih => exact ih
  | ifLtR_false _ _ ih => exact ih
  | whileLtN_false _ hw => exact hw
  | whileLtN_true _ _ _ _ ih₂ => exact ih₂
  | whileLtR_false _ hw => exact hw
  | whileLtR_true _ _ _ _ ih₂ => exact ih₂

end ExecH

/-- **The executions of a filled template** are the observed executions of the template. -/
theorem exec_fill_iff {P : Polygon} {W : ℕ} {h s : Stmt} {c c' : Config} {k : ℕ} :
    Exec P W (s.fill h) c c' k ↔ ∃ L, ExecH P W (Exec P W h) s c c' k L :=
  ⟨ExecH.ofExec_fill s, fun ⟨_, e⟩ => e.erase⟩

/-! ## The judgement with a log property -/

/-- **`Meets` with a log property** `Good`: as `Meets s bands Pre Post cost` for the template `s`
with calls allowed by `R P W`, and the log of the execution satisfies `Good P W c c' L`. -/
def MeetsH (R : Polygon → ℕ → Config → Config → ℕ → Prop) (s : Stmt) (bands : Finset ℕ)
    (Pre : Polygon → ℕ → Config → Prop) (Post : Polygon → Config → Config → Prop)
    (cost : Polygon → Config → ℕ)
    (Good : Polygon → ℕ → Config → Config → List Call → Prop) : Prop :=
  ∀ (P : Polygon) (W : ℕ) (c : Config), WordsBounded W c → Pre P W c →
    c.nreg ALLOC + cost P c ≤ W →
      ∃ c' k L, ExecH P W (R P W) s c c' k L ∧ k ≤ cost P c ∧ Post P c c' ∧
        Frame bands c c' k ∧ Good P W c c' L

/-- Calls of `h` (the relation of the filled program). -/
def callsOf (h : Stmt) : Polygon → ℕ → Config → Config → ℕ → Prop := fun P W => Exec P W h

/-- **Forgetting the log**: the filled program meets the specification. -/
theorem MeetsH.toMeets {h s : Stmt} {bands : Finset ℕ} {Pre : Polygon → ℕ → Config → Prop}
    {Post : Polygon → Config → Config → Prop} {cost : Polygon → Config → ℕ}
    {Good : Polygon → ℕ → Config → Config → List Call → Prop}
    (hs : MeetsH (callsOf h) s bands Pre Post cost Good) :
    Meets (s.fill h) bands Pre Post cost := by
  intro P W c hw hpre hb
  obtain ⟨c', k, L, e, hk, hpost, hf, -⟩ := hs P W c hw hpre hb
  exact ⟨c', k, e.erase, hk, hpost, hf⟩

/-- A statement without marker: the log is empty. -/
theorem MeetsH.ofMeets {R : Polygon → ℕ → Config → Config → ℕ → Prop} {s : Stmt}
    (hs : NoHook s) {bands : Finset ℕ} {Pre : Polygon → ℕ → Config → Prop}
    {Post : Polygon → Config → Config → Prop} {cost : Polygon → Config → ℕ}
    (h : Meets s bands Pre Post cost) :
    MeetsH R s bands Pre Post cost (fun _ _ _ _ L => L = []) := by
  intro P W c hw hpre hb
  obtain ⟨c', k, e, hk, hpost, hf⟩ := h P W c hw hpre hb
  exact ⟨c', k, [], ExecH.ofExec_noHook hs e, hk, hpost, hf, rfl⟩

/-- **A call**: the marker, run as a call of a procedure `h` meeting its specification, logs
exactly one call, whose entry satisfies the precondition and whose exit the postcondition. -/
theorem MeetsH.call {h : Stmt} {bands : Finset ℕ} {Pre : Polygon → ℕ → Config → Prop}
    {Post : Polygon → Config → Config → Prop} {cost : Polygon → Config → ℕ}
    (hh : Meets h bands Pre Post cost) :
    MeetsH (callsOf h) hook bands Pre Post cost
      (fun P W c c' L => ∃ k, L = [⟨0, c, c', k⟩] ∧ Pre P W c ∧ Post P c c') := by
  intro P W c hw hpre hb
  obtain ⟨c', k, e, hk, hpost, hf⟩ := hh P W c hw hpre hb
  exact ⟨c', k, _, .call e e.wb_left e.wb_right, hk, hpost, hf, k, rfl, hpre, hpost⟩

/-- **Sequencing** with logs (the analogue of `Meets.seq`; the log is the concatenation, the
second part shifted by the step count of the first). -/
theorem MeetsH.seq {R : Polygon → ℕ → Config → Config → ℕ → Prop} {s₁ s₂ : Stmt}
    {B₁ B₂ : Finset ℕ} {Pre₁ Pre₂ Pre : Polygon → ℕ → Config → Prop}
    {Post₁ Post₂ Post : Polygon → Config → Config → Prop}
    {cost₁ cost₂ cost : Polygon → Config → ℕ}
    {G₁ G₂ G : Polygon → ℕ → Config → Config → List Call → Prop}
    (h₁ : MeetsH R s₁ B₁ Pre₁ Post₁ cost₁ G₁) (h₂ : MeetsH R s₂ B₂ Pre₂ Post₂ cost₂ G₂)
    (hpre : ∀ P W c, Pre P W c → Pre₁ P W c ∧ cost₁ P c ≤ cost P c)
    (hmid : ∀ P W c c₁ k₁, Pre P W c → Post₁ P c c₁ → Frame B₁ c c₁ k₁ → k₁ ≤ cost₁ P c →
      Pre₂ P W c₁ ∧ k₁ + cost₂ P c₁ ≤ cost P c)
    (hpost : ∀ P c c₁ c₂ k₁ k₂, Post₁ P c c₁ → Frame B₁ c c₁ k₁ → Post₂ P c₁ c₂ →
      Frame B₂ c₁ c₂ k₂ → Post P c c₂)
    (hgood : ∀ P W c c₁ c₂ k₁ k₂ L₁ L₂, Pre P W c → Post₁ P c c₁ → Frame B₁ c c₁ k₁ →
      Post₂ P c₁ c₂ → Frame B₂ c₁ c₂ k₂ → G₁ P W c c₁ L₁ → G₂ P W c₁ c₂ L₂ →
      G P W c c₂ (L₁ ++ L₂.map (Call.shift k₁))) :
    MeetsH R (.seq s₁ s₂) (B₁ ∪ B₂) Pre Post cost G := by
  intro P W c hw hp hb
  obtain ⟨hp₁, hc₁⟩ := hpre P W c hp
  obtain ⟨c₁, k₁, L₁, e₁, hk₁, hq₁, hf₁, hg₁⟩ := h₁ P W c hw hp₁ (by omega)
  obtain ⟨hp₂, hc₂⟩ := hmid P W c c₁ k₁ hp hq₁ hf₁ hk₁
  have hb₂ : c₁.nreg ALLOC + cost₂ P c₁ ≤ W := by have := hf₁.2.2.2.2.2.2; omega
  obtain ⟨c₂, k₂, L₂, e₂, hk₂, hq₂, hf₂, hg₂⟩ := h₂ P W c₁ e₁.wb_right hp₂ hb₂
  exact ⟨c₂, k₁ + k₂, _, .seq e₁ e₂, by omega, hpost P c c₁ c₂ k₁ k₂ hq₁ hf₁ hq₂ hf₂,
    hf₁.trans hf₂, hgood P W c c₁ c₂ k₁ k₂ L₁ L₂ hp hq₁ hf₁ hq₂ hf₂ hg₁ hg₂⟩


end

end Chazelle.Refinement
