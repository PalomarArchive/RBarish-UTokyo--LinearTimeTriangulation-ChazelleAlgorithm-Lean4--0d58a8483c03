module

public import Chazelle.Refinement.HookDet

/-!
# Refinement, part 3: combinators for observed executions

Tools to port a driver proof (`X_exec : ∃ c' k, Exec P W S c c' k ∧ …`) to its template
(`∃ c' k L, ExecH P W R S c c' k L ∧ … ∧ G L`):

* **log algebra**: `Call.shift_zero`, `map_shift_zero`, `map_shift_shift` (simp), `map_shift_congr`,
  `forall₂_map_shift` (a time-free relation does not see the shifts);
* **closed pieces**: `ExecH.ofExec_noHook` (in `Hook.lean`), `ExecH.seq_closed_left`,
  `ExecH.seq_closed_right`, `ExecH.noHook_toExec` (an observed run of a closed piece is a run with
  empty log), `ExecH.cast`, `ExecH.mono` (enlarging the call relation), `ExecH.callExec`;
* **spec-style steps** (as `Programs/Tactics.lean`): `specH_seq`, `specH_closed`,
  `specH_ifLtN_true`,
  …, `specH_use`;
* **loops**, with an invariant `I t L c` that sees the elapsed time `t` (relative to the start of
  the loop, at the next test) and the log `L` so far: `ExecH.loopH_acc` (the general rule) and the
  analogues of the loop lemmas of the drivers: `ExecH.whileLtN_potential`,
  `ExecH.whileLtN_potential_lb` (= `L41.whileLtN_potential_lb'`, `SortRam`'s
  `whileLtN_potential_lb`), `ExecH.whileLtN_potential_frame` (= `DrvR.whileLtN_potential_frame`),
  `ExecH.whileLtN_bounded`, `ExecH.forStep2` (= `L41.forStep2`), `ExecH.forLoopF`
  (= `DrvG.forLoopF`), and the `whileLtR` versions of the general rules.

In each loop rule the body of an iteration starting at time `t` with log `L` must re-establish the
invariant at time `t + k + 2` with log `L ++ Lb.map (Call.shift (t + 1))` (`Lb` the log of the
body); the loop ends at time `k - 2` (`k` the count of the loop) with the full log.  An invariant
that ignores the times is written `fun _ L c => …`.
-/

namespace Chazelle.Refinement

open Chazelle.Machine Chazelle.Core Finset

@[expose] public section

/-! ## Log algebra -/

@[simp] theorem Call.shift_zero (e : Call) : e.shift 0 = e := by
  cases e; simp [Call.shift]

@[simp] theorem map_shift_zero (L : List Call) : L.map (Call.shift 0) = L := by
  induction L with
  | nil => rfl
  | cons e L ih => simp [ih]

@[simp] theorem map_shift_shift (L : List Call) (a b : ℕ) :
    (L.map (Call.shift a)).map (Call.shift b) = L.map (Call.shift (a + b)) := by
  simp [Function.comp_def, Call.shift_shift]

theorem map_shift_congr (L : List Call) {a b : ℕ} (h : a = b) :
    L.map (Call.shift a) = L.map (Call.shift b) := by rw [h]

@[simp] theorem map_shift_c (L : List Call) (d : ℕ) :
    (L.map (Call.shift d)).map Call.c = L.map Call.c := by
  simp [Function.comp_def]

@[simp] theorem map_shift_c' (L : List Call) (d : ℕ) :
    (L.map (Call.shift d)).map Call.c' = L.map Call.c' := by
  simp [Function.comp_def]

@[simp] theorem map_shift_k (L : List Call) (d : ℕ) :
    (L.map (Call.shift d)).map Call.k = L.map Call.k := by
  simp [Function.comp_def]

/-- A relation that does not look at the start times does not see a shift. -/
theorem forall₂_map_shift {α : Type*} {Rel : Call → α → Prop}
    (hR : ∀ e d a, Rel (e.shift d) a ↔ Rel e a) (L : List Call) (d : ℕ) (l : List α) :
    List.Forall₂ Rel (L.map (Call.shift d)) l ↔ List.Forall₂ Rel L l := by
  rw [List.forall₂_map_left_iff]
  exact ⟨fun h => h.imp fun e a => (hR e d a).1, fun h => h.imp fun e a => (hR e d a).2⟩

/-- `forall₂_map_shift` for a relation on the entry and exit configurations only. -/
theorem forall₂_map_shift_cc {α : Type*} (Rel : Config → Config → α → Prop) (L : List Call)
    (d : ℕ) (l : List α) :
    List.Forall₂ (fun e a => Rel e.c e.c' a) (L.map (Call.shift d)) l ↔
      List.Forall₂ (fun e a => Rel e.c e.c' a) L l :=
  forall₂_map_shift (fun _ _ _ => Iff.rfl) L d l

/-! ## Filling: congruence lemmas (used by the tactic `fill_dag`) -/

theorem fill_instr_hook {i : Instr} (hi : isHook i = true) (h : Stmt) :
    (Stmt.instr i).fill h = h := by
  simp [Stmt.fill, hi]

theorem fill_seq_eq {h a b a' b' : Stmt} (h₁ : a.fill h = a') (h₂ : b.fill h = b') :
    (Stmt.seq a b).fill h = .seq a' b' := by
  rw [fill_seq, h₁, h₂]

theorem fill_ifLtN_eq {h : Stmt} {x y : ℕ} {a b a' b' : Stmt} (h₁ : a.fill h = a')
    (h₂ : b.fill h = b') : (Stmt.ifLtN x y a b).fill h = .ifLtN x y a' b' := by
  rw [fill_ifLtN, h₁, h₂]

theorem fill_ifLtR_eq {h : Stmt} {x y : ℕ} {a b a' b' : Stmt} (h₁ : a.fill h = a')
    (h₂ : b.fill h = b') : (Stmt.ifLtR x y a b).fill h = .ifLtR x y a' b' := by
  rw [fill_ifLtR, h₁, h₂]

theorem fill_whileLtN_eq {h : Stmt} {x y : ℕ} {a a' : Stmt} (h₁ : a.fill h = a') :
    (Stmt.whileLtN x y a).fill h = .whileLtN x y a' := by
  rw [fill_whileLtN, h₁]

theorem fill_whileLtR_eq {h : Stmt} {x y : ℕ} {a a' : Stmt} (h₁ : a.fill h = a') :
    (Stmt.whileLtR x y a).fill h = .whileLtR x y a' := by
  rw [fill_whileLtR, h₁]

/-- The marker has a marker. -/
theorem not_noHook_hook : ¬ NoHook hook := by
  intro h; cases h with
  | instr hi => exact absurd hi (by decide)

/-! ## Basic rules -/

namespace ExecH

variable {P : Polygon} {W : ℕ} {R : Config → Config → ℕ → Prop}

/-- Replace the count and the log by equal ones. -/
theorem cast {s : Stmt} {c c' : Config} {k k' : ℕ} {L L' : List Call}
    (h : ExecH P W R s c c' k L) (hk : k = k') (hL : L = L') : ExecH P W R s c c' k' L' :=
  hk ▸ hL ▸ h

/-- Replace the final configuration by an equal one. -/
theorem cast_end {s : Stmt} {c c' c'' : Config} {k : ℕ} {L : List Call}
    (h : ExecH P W R s c c' k L) (hc : c' = c'') : ExecH P W R s c c'' k L := hc ▸ h

/-- Sequencing, with the count and the log given by equations. -/
theorem seq_eq {s t : Stmt} {c c₁ c₂ : Config} {k₁ k₂ k : ℕ} {L₁ L₂ L : List Call}
    (e₁ : ExecH P W R s c c₁ k₁ L₁) (e₂ : ExecH P W R t c₁ c₂ k₂ L₂) (hk : k₁ + k₂ = k)
    (hL : L₁ ++ L₂.map (Call.shift k₁) = L) : ExecH P W R (.seq s t) c c₂ k L :=
  (ExecH.seq e₁ e₂).cast hk hL

/-- A closed piece, then an observed one. -/
theorem seq_closed_left {s t : Stmt} (hs : NoHook s) {c c₁ c₂ : Config} {k₁ k₂ : ℕ}
    {L : List Call} (e₁ : Exec P W s c c₁ k₁) (e₂ : ExecH P W R t c₁ c₂ k₂ L) :
    ExecH P W R (.seq s t) c c₂ (k₁ + k₂) (L.map (Call.shift k₁)) :=
  (ExecH.seq (ofExec_noHook hs e₁) e₂).cast rfl (by simp)

/-- An observed piece, then a closed one. -/
theorem seq_closed_right {s t : Stmt} (ht : NoHook t) {c c₁ c₂ : Config} {k₁ k₂ : ℕ}
    {L : List Call} (e₁ : ExecH P W R s c c₁ k₁ L) (e₂ : Exec P W t c₁ c₂ k₂) :
    ExecH P W R (.seq s t) c c₂ (k₁ + k₂) L :=
  (ExecH.seq e₁ (ofExec_noHook ht e₂)).cast rfl (by simp)

/-- **An observed run of a closed piece** is a run, with empty log. -/
theorem noHook_toExec {s : Stmt} (hs : NoHook s) {c c' : Config} {k : ℕ} {L : List Call}
    (e : ExecH P W R s c c' k L) : Exec P W s c c' k ∧ L = [] := by
  induction e with
  | skip hw => exact ⟨.skip hw, rfl⟩
  | instr _ hst he hw hw' => exact ⟨.instr hst he hw hw', rfl⟩
  | call _ _ _ => exact absurd hs not_noHook_hook
  | seq _ _ ih₁ ih₂ =>
    cases hs with
    | seq h₁ h₂ =>
      obtain ⟨e₁, rfl⟩ := ih₁ h₁; obtain ⟨e₂, rfl⟩ := ih₂ h₂; exact ⟨.seq e₁ e₂, rfl⟩
  | ifLtN_true ht _ ih =>
    cases hs with
    | ifLtN h₁ _ => obtain ⟨e, rfl⟩ := ih h₁; exact ⟨.ifLtN_true ht e, rfl⟩
  | ifLtN_false ht _ ih =>
    cases hs with
    | ifLtN _ h₂ => obtain ⟨e, rfl⟩ := ih h₂; exact ⟨.ifLtN_false ht e, rfl⟩
  | ifLtR_true ht _ ih =>
    cases hs with
    | ifLtR h₁ _ => obtain ⟨e, rfl⟩ := ih h₁; exact ⟨.ifLtR_true ht e, rfl⟩
  | ifLtR_false ht _ ih =>
    cases hs with
    | ifLtR _ h₂ => obtain ⟨e, rfl⟩ := ih h₂; exact ⟨.ifLtR_false ht e, rfl⟩
  | whileLtN_false ht hw => exact ⟨.whileLtN_false ht hw, rfl⟩
  | whileLtN_true ht _ _ ih₁ ih₂ =>
    cases hs with
    | whileLtN h₁ =>
      obtain ⟨e₁, rfl⟩ := ih₁ h₁; obtain ⟨e₂, rfl⟩ := ih₂ (.whileLtN h₁)
      exact ⟨.whileLtN_true ht e₁ e₂, rfl⟩
  | whileLtR_false ht hw => exact ⟨.whileLtR_false ht hw, rfl⟩
  | whileLtR_true ht _ _ ih₁ ih₂ =>
    cases hs with
    | whileLtR h₁ =>
      obtain ⟨e₁, rfl⟩ := ih₁ h₁; obtain ⟨e₂, rfl⟩ := ih₂ (.whileLtR h₁)
      exact ⟨.whileLtR_true ht e₁ e₂, rfl⟩

/-- **Enlarging the call relation.** -/
theorem mono {R' : Config → Config → ℕ → Prop} (hR : ∀ c c' k, R c c' k → R' c c' k)
    {s : Stmt} {c c' : Config} {k : ℕ} {L : List Call} (e : ExecH P W R s c c' k L) :
    ExecH P W R' s c c' k L := by
  induction e with
  | skip hw => exact .skip hw
  | instr hi hst he hw hw' => exact .instr hi hst he hw hw'
  | call hc hw hw' => exact .call (hR _ _ _ hc) hw hw'
  | seq _ _ ih₁ ih₂ => exact .seq ih₁ ih₂
  | ifLtN_true ht _ ih => exact .ifLtN_true ht ih
  | ifLtN_false ht _ ih => exact .ifLtN_false ht ih
  | ifLtR_true ht _ ih => exact .ifLtR_true ht ih
  | ifLtR_false ht _ ih => exact .ifLtR_false ht ih
  | whileLtN_false ht hw => exact .whileLtN_false ht hw
  | whileLtN_true ht _ _ ih₁ ih₂ => exact .whileLtN_true ht ih₁ ih₂
  | whileLtR_false ht hw => exact .whileLtR_false ht hw
  | whileLtR_true ht _ _ ih₁ ih₂ => exact .whileLtR_true ht ih₁ ih₂

/-- Every call in the log of an observed run is allowed by `R`. -/
theorem log_R {s : Stmt} {c c' : Config} {k : ℕ} {L : List Call} (e : ExecH P W R s c c' k L) :
    ∀ x ∈ L, R x.c x.c' x.k := by
  induction e with
  | skip _ => simp
  | instr _ _ _ _ _ => simp
  | call hc _ _ => simpa using hc
  | seq _ _ ih₁ ih₂ =>
    simp only [List.mem_append, List.mem_map]
    rintro x (hx | ⟨y, hy, rfl⟩)
    · exact ih₁ x hx
    · exact ih₂ y hy
  | ifLtN_true _ _ ih | ifLtN_false _ _ ih | ifLtR_true _ _ ih | ifLtR_false _ _ ih =>
    simp only [List.mem_map]
    rintro x ⟨y, hy, rfl⟩
    exact ih y hy
  | whileLtN_false _ _ | whileLtR_false _ _ => simp
  | whileLtN_true _ _ _ ih₁ ih₂ | whileLtR_true _ _ _ ih₁ ih₂ =>
    simp only [List.mem_append, List.mem_map]
    rintro x (⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩)
    · exact ih₁ y hy
    · exact ih₂ y hy

/-- A call of a procedure `h`, as an observed run of the marker. -/
theorem callExec {h : Stmt} {c c' : Config} {k : ℕ} (e : Exec P W h c c' k) :
    ExecH P W (Exec P W h) hook c c' k [⟨0, c, c', k⟩] :=
  .call e e.wb_left e.wb_right

/-- An observed run of the marker is one call. -/
theorem hook_inv {c c' : Config} {k : ℕ} {L : List Call} (e : ExecH P W R hook c c' k L) :
    R c c' k ∧ L = [⟨0, c, c', k⟩] := by
  cases e with
  | instr hi _ _ _ _ => exact absurd hi (by decide)
  | call hc _ _ => exact ⟨hc, rfl⟩

end ExecH

/-! ## Spec-style steps -/

section spec

variable {P : Polygon} {W : ℕ} {R : Config → Config → ℕ → Prop}

/-- Sequencing (`spec_seq`): costs add, logs concatenate (the second shifted). -/
theorem specH_seq {s t : Stmt} {c : Config} {Q : Config → ℕ → List Call → Prop}
    (h : ∃ c₁ k₁ L₁, ExecH P W R s c c₁ k₁ L₁ ∧ ∃ c' k₂ L₂, ExecH P W R t c₁ c' k₂ L₂ ∧
      Q c' (k₁ + k₂) (L₁ ++ L₂.map (Call.shift k₁))) :
    ∃ c' k L, ExecH P W R (.seq s t) c c' k L ∧ Q c' k L := by
  obtain ⟨c₁, k₁, L₁, e₁, c', k₂, L₂, e₂, q⟩ := h
  exact ⟨c', _, _, .seq e₁ e₂, q⟩

/-- A closed piece meeting a spec: empty log. -/
theorem specH_closed {s : Stmt} (hs : NoHook s) {c : Config} {Q : Config → ℕ → List Call → Prop}
    (h : ∃ c' k, Exec P W s c c' k ∧ Q c' k []) :
    ∃ c' k L, ExecH P W R s c c' k L ∧ Q c' k L := by
  obtain ⟨c', k, e, q⟩ := h
  exact ⟨c', k, [], ExecH.ofExec_noHook hs e, q⟩

/-- `ifLtN`, test true: cost `k + 1`, log shifted by `1`. -/
theorem specH_ifLtN_true {a b : ℕ} {t e : Stmt} {c : Config} {Q : Config → ℕ → List Call → Prop}
    (ht : c.nreg a < c.nreg b)
    (h : ∃ c' k L, ExecH P W R t c c' k L ∧ Q c' (k + 1) (L.map (Call.shift 1))) :
    ∃ c' k L, ExecH P W R (.ifLtN a b t e) c c' k L ∧ Q c' k L := by
  obtain ⟨c', k, L, ex, q⟩ := h
  exact ⟨c', _, _, .ifLtN_true ht ex, q⟩

/-- `ifLtN`, test false: cost `k + 2`, log shifted by `1`. -/
theorem specH_ifLtN_false {a b : ℕ} {t e : Stmt} {c : Config} {Q : Config → ℕ → List Call → Prop}
    (ht : ¬ c.nreg a < c.nreg b)
    (h : ∃ c' k L, ExecH P W R e c c' k L ∧ Q c' (k + 2) (L.map (Call.shift 1))) :
    ∃ c' k L, ExecH P W R (.ifLtN a b t e) c c' k L ∧ Q c' k L := by
  obtain ⟨c', k, L, ex, q⟩ := h
  exact ⟨c', _, _, .ifLtN_false ht ex, q⟩

/-- `ifLtR`, test true. -/
theorem specH_ifLtR_true {a b : ℕ} {t e : Stmt} {c : Config} {Q : Config → ℕ → List Call → Prop}
    (ht : c.rreg a < c.rreg b)
    (h : ∃ c' k L, ExecH P W R t c c' k L ∧ Q c' (k + 1) (L.map (Call.shift 1))) :
    ∃ c' k L, ExecH P W R (.ifLtR a b t e) c c' k L ∧ Q c' k L := by
  obtain ⟨c', k, L, ex, q⟩ := h
  exact ⟨c', _, _, .ifLtR_true ht ex, q⟩

/-- `ifLtR`, test false. -/
theorem specH_ifLtR_false {a b : ℕ} {t e : Stmt} {c : Config} {Q : Config → ℕ → List Call → Prop}
    (ht : ¬ c.rreg a < c.rreg b)
    (h : ∃ c' k L, ExecH P W R e c c' k L ∧ Q c' (k + 2) (L.map (Call.shift 1))) :
    ∃ c' k L, ExecH P W R (.ifLtR a b t e) c c' k L ∧ Q c' k L := by
  obtain ⟨c', k, L, ex, q⟩ := h
  exact ⟨c', _, _, .ifLtR_false ht ex, q⟩

/-- Plug in a lemma for a sub-statement (`spec_use`). -/
theorem specH_use {s : Stmt} {c : Config} {K : ℕ} {post : Config → List Call → Prop}
    {Q : Config → ℕ → List Call → Prop}
    (h : ∃ c' k L, ExecH P W R s c c' k L ∧ k ≤ K ∧ post c' L)
    (hQ : ∀ c' k L, k ≤ K → WordsBounded W c' → post c' L → Q c' k L) :
    ∃ c' k L, ExecH P W R s c c' k L ∧ Q c' k L := by
  obtain ⟨c', k, L, ex, hk, hp⟩ := h
  exact ⟨c', k, L, ex, hQ c' k L hk ex.wb_right hp⟩

/-- Weaken the postcondition (`spec_imp`). -/
theorem specH_imp {s : Stmt} {c : Config} {Q Q' : Config → ℕ → List Call → Prop}
    (h : ∃ c' k L, ExecH P W R s c c' k L ∧ Q c' k L) (hQ : ∀ c' k L, Q c' k L → Q' c' k L) :
    ∃ c' k L, ExecH P W R s c c' k L ∧ Q' c' k L := by
  obtain ⟨c', k, L, ex, q⟩ := h
  exact ⟨c', k, L, ex, hQ c' k L q⟩

end spec

/-! ## Loops -/

namespace ExecH

variable {P : Polygon} {W : ℕ} {R : Config → Config → ℕ → Prop}

/-- **The general loop rule with a log accumulator.**  `I t L c`: at time `t` (relative to the
start of the loop), with log `L` so far, the loop is about to test in configuration `c`.  The
result: the loop ends after `k + 2` instructions (time `t + k` of the last test) with log `L'`,
and the invariant holds with the full log `L ++ L'.map (Call.shift t)`. -/
theorem loopH_acc (test : Config → Prop) (body loop : Stmt)
    (hfalse : ∀ c, ¬ test c → WordsBounded W c → ExecH P W R loop c c 2 [])
    (htrue : ∀ c c₁ c' k₁ k₂ L₁ L₂, test c → ExecH P W R body c c₁ k₁ L₁ →
      ExecH P W R loop c₁ c' k₂ L₂ →
      ExecH P W R loop c c' (k₁ + 2 + k₂) (L₁.map (Call.shift 1) ++ L₂.map (Call.shift (k₁ + 2))))
    (I : ℕ → List Call → Config → Prop) (Φ : Config → ℕ)
    (hI : ∀ t L c, I t L c → WordsBounded W c)
    (hbody : ∀ t L c, I t L c → test c → ∃ c' k Lb, ExecH P W R body c c' k Lb ∧
      I (t + k + 2) (L ++ Lb.map (Call.shift (t + 1))) c' ∧ Φ c' + k + 2 ≤ Φ c)
    {t : ℕ} {L : List Call} {c : Config} (hc : I t L c) :
    ∃ c' k L', ExecH P W R loop c c' (k + 2) L' ∧ I (t + k) (L ++ L'.map (Call.shift t)) c' ∧
      ¬ test c' ∧ k ≤ Φ c := by
  induction hn : Φ c using Nat.strong_induction_on generalizing t L c with
  | _ n ih =>
    by_cases ht : test c
    · obtain ⟨c₁, k₁, Lb, eb, hI₁, hΦ⟩ := hbody t L c hc ht
      obtain ⟨c', k₂, L₂, el, hI', ht', hk₂⟩ := ih (Φ c₁) (by omega) hI₁ rfl
      refine ⟨c', k₁ + 2 + k₂, _, (htrue c c₁ c' k₁ (k₂ + 2) Lb L₂ ht eb el).cast
        (by omega) rfl, ?_, ht', by omega⟩
      have e1 : t + k₁ + 2 + k₂ = t + (k₁ + 2 + k₂) := by omega
      rw [e1] at hI'
      have e2 : L ++ (Lb.map (Call.shift 1) ++ L₂.map (Call.shift (k₁ + 2))).map (Call.shift t) =
          L ++ Lb.map (Call.shift (t + 1)) ++ L₂.map (Call.shift (t + k₁ + 2)) := by
        rw [List.map_append, map_shift_shift, map_shift_shift, List.append_assoc,
          map_shift_congr Lb (show 1 + t = t + 1 by omega),
          map_shift_congr L₂ (show k₁ + 2 + t = t + k₁ + 2 by omega)]
      rw [e2]
      exact hI'
    · exact ⟨c, 0, [], hfalse c ht (hI t L c hc), by simpa using hc, ht, Nat.zero_le _⟩

/-- The general rule for `whileLtN`. -/
theorem whileLtN_acc {a b : ℕ} {body : Stmt} (I : ℕ → List Call → Config → Prop)
    (Φ : Config → ℕ) (hI : ∀ t L c, I t L c → WordsBounded W c)
    (hbody : ∀ t L c, I t L c → c.nreg a < c.nreg b → ∃ c' k Lb, ExecH P W R body c c' k Lb ∧
      I (t + k + 2) (L ++ Lb.map (Call.shift (t + 1))) c' ∧ Φ c' + k + 2 ≤ Φ c)
    {t : ℕ} {L : List Call} {c : Config} (hc : I t L c) :
    ∃ c' k L', ExecH P W R (.whileLtN a b body) c c' (k + 2) L' ∧
      I (t + k) (L ++ L'.map (Call.shift t)) c' ∧ ¬ c'.nreg a < c'.nreg b ∧ k ≤ Φ c :=
  loopH_acc (fun c => c.nreg a < c.nreg b) body _ (fun _ ht hw => .whileLtN_false ht hw)
    (fun _ _ _ _ _ _ _ ht hb hl => .whileLtN_true ht hb hl) I Φ hI hbody hc

/-- The general rule for `whileLtR`. -/
theorem whileLtR_acc {a b : ℕ} {body : Stmt} (I : ℕ → List Call → Config → Prop)
    (Φ : Config → ℕ) (hI : ∀ t L c, I t L c → WordsBounded W c)
    (hbody : ∀ t L c, I t L c → c.rreg a < c.rreg b → ∃ c' k Lb, ExecH P W R body c c' k Lb ∧
      I (t + k + 2) (L ++ Lb.map (Call.shift (t + 1))) c' ∧ Φ c' + k + 2 ≤ Φ c)
    {t : ℕ} {L : List Call} {c : Config} (hc : I t L c) :
    ∃ c' k L', ExecH P W R (.whileLtR a b body) c c' (k + 2) L' ∧
      I (t + k) (L ++ L'.map (Call.shift t)) c' ∧ ¬ c'.rreg a < c'.rreg b ∧ k ≤ Φ c :=
  loopH_acc (fun c => c.rreg a < c.rreg b) body _ (fun _ ht hw => .whileLtR_false ht hw)
    (fun _ _ _ _ _ _ _ ht hb hl => .whileLtR_true ht hb hl) I Φ hI hbody hc

/-- **Loop rule with a potential** (`Exec.whileLtN_potential`), the invariant seeing the time
and the log; starts at time `0` with the empty log, ends at time `k - 2`. -/
theorem whileLtN_potential {a b : ℕ} {body : Stmt} (I : ℕ → List Call → Config → Prop)
    (Φ : Config → ℕ) (hI : ∀ t L c, I t L c → WordsBounded W c)
    (hbody : ∀ t L c, I t L c → c.nreg a < c.nreg b → ∃ c' k Lb, ExecH P W R body c c' k Lb ∧
      I (t + k + 2) (L ++ Lb.map (Call.shift (t + 1))) c' ∧ Φ c' + k + 2 ≤ Φ c)
    {c : Config} (hc : I 0 [] c) :
    ∃ c' k L, ExecH P W R (.whileLtN a b body) c c' k L ∧ I (k - 2) L c' ∧
      ¬ c'.nreg a < c'.nreg b ∧ k ≤ Φ c + 2 := by
  obtain ⟨c', k, L', e, hI', ht, hk⟩ := whileLtN_acc I Φ hI hbody hc
  refine ⟨c', k + 2, L', e, ?_, ht, by omega⟩
  simpa using hI'

/-- `whileLtR` with a potential. -/
theorem whileLtR_potential {a b : ℕ} {body : Stmt} (I : ℕ → List Call → Config → Prop)
    (Φ : Config → ℕ) (hI : ∀ t L c, I t L c → WordsBounded W c)
    (hbody : ∀ t L c, I t L c → c.rreg a < c.rreg b → ∃ c' k Lb, ExecH P W R body c c' k Lb ∧
      I (t + k + 2) (L ++ Lb.map (Call.shift (t + 1))) c' ∧ Φ c' + k + 2 ≤ Φ c)
    {c : Config} (hc : I 0 [] c) :
    ∃ c' k L, ExecH P W R (.whileLtR a b body) c c' k L ∧ I (k - 2) L c' ∧
      ¬ c'.rreg a < c'.rreg b ∧ k ≤ Φ c + 2 := by
  obtain ⟨c', k, L', e, hI', ht, hk⟩ := whileLtR_acc I Φ hI hbody hc
  refine ⟨c', k + 2, L', e, ?_, ht, by omega⟩
  simpa using hI'

/-- **Potential and growth bound** (`L41.whileLtN_potential_lb'`, `whileLtN_potential_lb`): a
quantity `ψ` raised by each iteration by at most its cost is raised by the loop by at most its
cost. -/
theorem whileLtN_potential_lb {a b : ℕ} {body : Stmt} (I : ℕ → List Call → Config → Prop)
    (Φ ψ : Config → ℕ) (hI : ∀ t L c, I t L c → WordsBounded W c)
    (hbody : ∀ t L c, I t L c → c.nreg a < c.nreg b → ∃ c' k Lb, ExecH P W R body c c' k Lb ∧
      I (t + k + 2) (L ++ Lb.map (Call.shift (t + 1))) c' ∧ Φ c' + k + 2 ≤ Φ c ∧
      ψ c' ≤ ψ c + k)
    {c : Config} (hc : I 0 [] c) :
    ∃ c' k L, ExecH P W R (.whileLtN a b body) c c' k L ∧ I (k - 2) L c' ∧
      ¬ c'.nreg a < c'.nreg b ∧ k ≤ Φ c + 2 ∧ ψ c' ≤ ψ c + k := by
  obtain ⟨c', k, L', e, ⟨hI', hψ⟩, ht, hk⟩ := whileLtN_acc (P := P) (W := W) (R := R)
    (a := a) (b := b) (body := body) (fun t L x => I t L x ∧ ψ x ≤ ψ c + t) Φ
    (fun t L x h => hI t L x h.1)
    (fun t L x h htest => by
      obtain ⟨c₁, k₁, Lb, eb, hI₁, hΦ, hψ₁⟩ := hbody t L x h.1 htest
      exact ⟨c₁, k₁, Lb, eb, ⟨hI₁, by have := h.2; omega⟩, hΦ⟩) (t := 0) (L := [])
    ⟨hc, by omega⟩
  refine ⟨c', k + 2, L', e, ?_, ht, by omega, by simp at hψ; omega⟩
  simpa using hI'

/-- **Potential with a frame** (`DrvR.whileLtN_potential_frame`). -/
theorem whileLtN_potential_frame {a b : ℕ} {body : Stmt} {B : Finset ℕ}
    (I : ℕ → List Call → Config → Prop) (Φ : Config → ℕ) (hI : ∀ t L c, I t L c → WordsBounded W c)
    (hbody : ∀ t L c, I t L c → c.nreg a < c.nreg b → ∃ c' k Lb, ExecH P W R body c c' k Lb ∧
      I (t + k + 2) (L ++ Lb.map (Call.shift (t + 1))) c' ∧ Frame B c c' k ∧ Φ c' + k + 2 ≤ Φ c)
    {c : Config} (hc : I 0 [] c) :
    ∃ c' k L, ExecH P W R (.whileLtN a b body) c c' k L ∧ I (k - 2) L c' ∧
      ¬ c'.nreg a < c'.nreg b ∧ Frame B c c' k ∧ k ≤ Φ c + 2 := by
  obtain ⟨c', k, L', e, ⟨hI', hF⟩, ht, hk⟩ := whileLtN_acc (P := P) (W := W) (R := R)
    (a := a) (b := b) (body := body) (fun t L x => I t L x ∧ Frame B c x t) Φ
    (fun t L x h => hI t L x h.1)
    (fun t L x h htest => by
      obtain ⟨c₁, k₁, Lb, eb, hI₁, hF₁, hΦ⟩ := hbody t L x h.1 htest
      refine ⟨c₁, k₁, Lb, eb, ⟨hI₁, ?_⟩, hΦ⟩
      have := h.2.trans hF₁
      rw [Finset.union_self] at this
      exact this.mono (le_refl _) (by omega)) (t := 0) (L := [])
    ⟨hc, ⟨fun _ _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, rfl, le_rfl,
      by omega⟩⟩
  refine ⟨c', k + 2, L', e, ?_, ht, ?_, by omega⟩
  · simpa using hI'
  · exact hF.mono (le_refl _) (by omega)

/-- **Bounded body cost, decreasing measure** (`Exec.whileLtN_bounded`). -/
theorem whileLtN_bounded {a b : ℕ} {body : Stmt} (I : ℕ → List Call → Config → Prop)
    (μ : Config → ℕ) (B : ℕ) (hI : ∀ t L c, I t L c → WordsBounded W c)
    (hbody : ∀ t L c, I t L c → c.nreg a < c.nreg b → ∃ c' k Lb, ExecH P W R body c c' k Lb ∧
      I (t + k + 2) (L ++ Lb.map (Call.shift (t + 1))) c' ∧ k ≤ B ∧ μ c' < μ c)
    {c : Config} (hc : I 0 [] c) :
    ∃ c' k L, ExecH P W R (.whileLtN a b body) c c' k L ∧ I (k - 2) L c' ∧
      ¬ c'.nreg a < c'.nreg b ∧ k ≤ (B + 2) * μ c + 2 :=
  whileLtN_potential I (fun c => (B + 2) * μ c) hI
    (fun t L c hc ht => by
      obtain ⟨c', k, Lb, he, hI', hk, hμ⟩ := hbody t L c hc ht
      refine ⟨c', k, Lb, he, hI', ?_⟩
      have : (B + 2) * (μ c' + 1) ≤ (B + 2) * μ c := Nat.mul_le_mul_left _ hμ
      rw [Nat.mul_add, Nat.mul_one] at this
      omega) hc

/-- `whileLtR` with a bounded body cost and a decreasing measure. -/
theorem whileLtR_bounded {a b : ℕ} {body : Stmt} (I : ℕ → List Call → Config → Prop)
    (μ : Config → ℕ) (B : ℕ) (hI : ∀ t L c, I t L c → WordsBounded W c)
    (hbody : ∀ t L c, I t L c → c.rreg a < c.rreg b → ∃ c' k Lb, ExecH P W R body c c' k Lb ∧
      I (t + k + 2) (L ++ Lb.map (Call.shift (t + 1))) c' ∧ k ≤ B ∧ μ c' < μ c)
    {c : Config} (hc : I 0 [] c) :
    ∃ c' k L, ExecH P W R (.whileLtR a b body) c c' k L ∧ I (k - 2) L c' ∧
      ¬ c'.rreg a < c'.rreg b ∧ k ≤ (B + 2) * μ c + 2 :=
  whileLtR_potential I (fun c => (B + 2) * μ c) hI
    (fun t L c hc ht => by
      obtain ⟨c', k, Lb, he, hI', hk, hμ⟩ := hbody t L c hc ht
      refine ⟨c', k, Lb, he, hI', ?_⟩
      have : (B + 2) * (μ c' + 1) ≤ (B + 2) * μ c := Nat.mul_le_mul_left _ hμ
      rw [Nat.mul_add, Nat.mul_one] at this
      omega) hc

/-- **A loop over pairs** (`L41.forStep2`): `ri` counts by `2` up to `N`, iteration `p` costs at
most `b p`.  The invariant `I p t L c` sees the iteration count `p`, the time `t` and the log. -/
theorem forStep2 {ri rn : ℕ} {body : Stmt} (I : ℕ → ℕ → List Call → Config → Prop) (N : ℕ)
    (b : ℕ → ℕ)
    (hI : ∀ p t L c, I p t L c → WordsBounded W c ∧ c.nreg ri = 2 * p ∧ c.nreg rn = N)
    (hbody : ∀ p t L c, 2 * p < N → I p t L c → ∃ c' k Lb, ExecH P W R body c c' k Lb ∧
      k ≤ b p ∧ I (p + 1) (t + k + 2) (L ++ Lb.map (Call.shift (t + 1))) c' ∧
      c'.nreg ALLOC ≤ c.nreg ALLOC + k)
    {c : Config} (hc : I 0 0 [] c) :
    ∃ c' k L, ExecH P W R (.whileLtN ri rn body) c c' k L ∧
      k ≤ (∑ q ∈ range ((N + 1) / 2), (b q + 2)) + 2 ∧ I ((N + 1) / 2) (k - 2) L c' ∧
      c'.nreg ALLOC ≤ c.nreg ALLOC + k := by
  obtain ⟨c', k, L', e, ⟨p', hIp, hp', hψ⟩, htest, hk⟩ := whileLtN_acc (P := P) (W := W)
    (R := R) (a := ri) (b := rn) (body := body)
    (fun t L x => ∃ p, I p t L x ∧ p ≤ (N + 1) / 2 ∧ x.nreg ALLOC ≤ c.nreg ALLOC + t)
    (fun x => ∑ q ∈ Ico (x.nreg ri / 2) ((N + 1) / 2), (b q + 2))
    (fun t L x ⟨p, h, _⟩ => (hI p t L x h).1)
    (fun t L x ⟨p, h, hpn, hA⟩ htest => by
      obtain ⟨-, hri, hrn⟩ := hI p t L x h
      rw [hri, hrn] at htest
      obtain ⟨c₁, k₁, Lb, eb, hk₁, h', hA'⟩ := hbody p t L x htest h
      obtain ⟨-, hri', -⟩ := hI (p + 1) _ _ c₁ h'
      refine ⟨c₁, k₁, Lb, eb, ⟨p + 1, h', by omega, by omega⟩, ?_⟩
      rw [hri, hri', show 2 * (p + 1) / 2 = p + 1 by omega, show 2 * p / 2 = p by omega,
        Finset.sum_eq_sum_Ico_succ_bot (show p < (N + 1) / 2 by omega)]
      omega) (t := 0) (L := []) ⟨0, hc, Nat.zero_le _, by omega⟩
  obtain ⟨-, hri, hrn⟩ := hI p' _ _ c' hIp
  have hpn : p' = (N + 1) / 2 := by rw [hri, hrn] at htest; omega
  subst hpn
  obtain ⟨-, hri0, -⟩ := hI 0 0 [] c hc
  rw [hri0, show 2 * 0 / 2 = 0 by rfl, ← Finset.range_eq_Ico] at hk
  refine ⟨c', k + 2, L', e, by omega, ?_, by omega⟩
  simpa using hIp

/-- **A counted loop with frames** (`DrvG.forLoopF`): `ir` counts from `j` to `N`, each iteration
costs at most `Kb`.  The invariant `Inv j t L c` sees the counter, the time and the log. -/
theorem forLoopF {ir nr : ℕ} {body : Stmt} {B : Finset ℕ}
    (Inv : ℕ → ℕ → List Call → Config → Prop) (Kb N : ℕ)
    (hI : ∀ j t L c, Inv j t L c → WordsBounded W c ∧ c.nreg ir = j ∧ c.nreg nr = N)
    (hbody : ∀ j t L c, j < N → Inv j t L c → ∃ c' k Lb, ExecH P W R body c c' k Lb ∧
      Inv (j + 1) (t + k + 2) (L ++ Lb.map (Call.shift (t + 1))) c' ∧ k ≤ Kb ∧ Frame B c c' k)
    {j : ℕ} {c : Config} (hc : Inv j 0 [] c) (hj : j ≤ N) :
    ∃ c' k L, ExecH P W R (.whileLtN ir nr body) c c' k L ∧ Inv N (k - 2) L c' ∧
      k ≤ (Kb + 2) * (N - j) + 2 ∧ Frame B c c' k := by
  obtain ⟨c', k, L', e, hI', htest, hF, hk⟩ := whileLtN_potential_frame (P := P) (W := W)
    (R := R) (a := ir) (b := nr) (body := body) (B := B)
    (fun t L x => ∃ i, Inv i t L x ∧ i ≤ N) (fun x => (Kb + 2) * (N - x.nreg ir))
    (fun t L x ⟨i, h, _⟩ => (hI i t L x h).1)
    (fun t L x ⟨i, h, hiN⟩ htest => by
      obtain ⟨-, h1, h2⟩ := hI i t L x h
      rw [h1, h2] at htest
      obtain ⟨c₁, k₁, Lb, eb, h', hk₁, hF₁⟩ := hbody i t L x htest h
      obtain ⟨-, h1', -⟩ := hI (i + 1) _ _ c₁ h'
      refine ⟨c₁, k₁, Lb, eb, ⟨i + 1, h', by omega⟩, hF₁, ?_⟩
      rw [h1, h1', show N - i = (N - (i + 1)) + 1 by omega, Nat.mul_add, Nat.mul_one]
      omega) ⟨j, hc, hj⟩
  obtain ⟨i, hIi, hiN⟩ := hI'
  obtain ⟨-, h1, h2⟩ := hI i _ _ c' hIi
  have hi : i = N := by rw [h1, h2] at htest; omega
  subst hi
  obtain ⟨-, h0, -⟩ := hI j 0 [] c hc
  rw [h0] at hk
  exact ⟨c', k, L', e, hIi, hk, hF⟩

end ExecH

/-! ## `MeetsH` -/

/-- Weakening of a `MeetsH` judgement (precondition, postcondition, bands, cost and log
property). -/
theorem MeetsH.weaken {R : Polygon → ℕ → Config → Config → ℕ → Prop} {s : Stmt}
    {B B' : Finset ℕ} {Pre Pre' : Polygon → ℕ → Config → Prop}
    {Post Post' : Polygon → Config → Config → Prop} {cost cost' : Polygon → Config → ℕ}
    {G G' : Polygon → ℕ → Config → Config → List Call → Prop}
    (h : MeetsH R s B Pre Post cost G) (hB : B ⊆ B')
    (hpre : ∀ P W c, Pre' P W c → Pre P W c ∧ cost P c ≤ cost' P c)
    (hpost : ∀ P W c c' k L, Pre' P W c → Post P c c' → Frame B c c' k → G P W c c' L →
      Post' P c c' ∧ G' P W c c' L) :
    MeetsH R s B' Pre' Post' cost' G' := by
  intro P W c hw hp hb
  obtain ⟨hp', hc⟩ := hpre P W c hp
  obtain ⟨c', k, L, e, hk, hq, hf, hg⟩ := h P W c hw hp' (by omega)
  obtain ⟨hq', hg'⟩ := hpost P W c c' k L hp hq hf hg
  exact ⟨c', k, L, e, by omega, hq', hf.mono hB (le_refl _), hg'⟩

/-- Enlarging the call relation of a `MeetsH` judgement. -/
theorem MeetsH.mono_R {R R' : Polygon → ℕ → Config → Config → ℕ → Prop}
    (hR : ∀ P W c c' k, R P W c c' k → R' P W c c' k) {s : Stmt} {B : Finset ℕ}
    {Pre : Polygon → ℕ → Config → Prop} {Post : Polygon → Config → Config → Prop}
    {cost : Polygon → Config → ℕ} {G : Polygon → ℕ → Config → Config → List Call → Prop}
    (h : MeetsH R s B Pre Post cost G) : MeetsH R' s B Pre Post cost G := by
  intro P W c hw hp hb
  obtain ⟨c', k, L, e, hk, hq, hf, hg⟩ := h P W c hw hp hb
  exact ⟨c', k, L, e.mono (hR P W), hk, hq, hf, hg⟩

end

end Chazelle.Refinement
