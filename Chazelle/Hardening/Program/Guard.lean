module

public import Chazelle.Machine.Structured
public import Chazelle.Hardening.Machine.Guarded

/-!
# Guarding the input reads of a structured program

The specification keeps `Polygon.vtx` total: reading vertex number `i ≥ n` gives the origin.
The guarded semantics (`Chazelle/Hardening/Machine/Guarded.lean`, `stepG`) makes such a read a
fault.  To obtain a program that *never* attempts an out-of-range read, we transform the
structured program: with a register `t` that the program does not use, every

    readX r a      becomes      inputSize t ; if nreg a < nreg t then readX r a else constR r 0

(and likewise `readY`).  Out of range, `vtx` is the origin, so the transformed program computes
exactly the same thing.  Its cost is at most `4` times the original cost, and it reads the
input only at indices `< n`.

* `instrOK t`, `StmtOK t s`: every instruction of `s` is straight-line and does not mention
  the natural register `t`, and no test of `s` mentions `t`.  This is a syntactic property,
  checked by `decide` on each instruction.
* `guard t s`: the transformed program.
* `ExecS`: executions (as `Exec`) in which every executed input read is in range.
* `Exec.guard`: **simulation.**  An execution of `s` gives an `ExecS` execution of `guard t s`,
  with cost `≤ 4 ×`.  The configurations agree except at register `t`, which holds `0` or `n`.
* `ExecS.runsToS`: an `ExecS` execution runs the compiled code through read-safe
  configurations only.
* `safeRun_of_execS`: an `ExecS` execution from `initConfig` is a `SafeRun` of the compiled
  program followed by `halt`.
* `wellFormed_compile`: the compiled program of a `StmtOK` statement, followed by `halt`, is
  `wellFormed`.
-/

namespace Chazelle.Hardening.Program

open Chazelle Chazelle.Hardening Chazelle.Machine Chazelle.Machine.Stmt

@[expose] public section

/-! ## Syntactic conditions -/

/-- The natural registers of an instruction avoid `t` (real registers are a separate file). -/
def instrAvoids (t : ℕ) : Instr → Bool
  | .inputSize r => r != t
  | .constN r _ => r != t
  | .copyN r a => r != t && a != t
  | .addN r a b => r != t && a != t && b != t
  | .subN r a b => r != t && a != t && b != t
  | .loadN r a => r != t && a != t
  | .storeN a r => a != t && r != t
  | .constR _ _ => true
  | .copyR _ _ => true
  | .addR _ _ _ => true
  | .subR _ _ _ => true
  | .mulR _ _ _ => true
  | .divR _ _ _ => true
  | .loadR _ a => a != t
  | .storeR a _ => a != t
  | .readX _ a => a != t
  | .readY _ a => a != t
  | .emit a b d => a != t && b != t && d != t
  | .halt => false
  | .jump _ => false
  | .brLtN _ _ _ => false
  | .brLtR _ _ _ => false

/-- An instruction is straight-line and avoids register `t`. -/
def instrOK (t : ℕ) (i : Instr) : Bool := !i.isControl && instrAvoids t i

/-- Every instruction of the statement is straight-line and avoids `t`; no natural test
mentions `t`. -/
inductive StmtOK (t : ℕ) : Stmt → Prop
  | skip : StmtOK t .skip
  | instr {i : Instr} : instrOK t i = true → StmtOK t (.instr i)
  | seq {s₁ s₂ : Stmt} : StmtOK t s₁ → StmtOK t s₂ → StmtOK t (.seq s₁ s₂)
  | ifLtN {a b : ℕ} {s₁ s₂ : Stmt} : (a != t) = true → (b != t) = true →
      StmtOK t s₁ → StmtOK t s₂ → StmtOK t (.ifLtN a b s₁ s₂)
  | ifLtR {a b : ℕ} {s₁ s₂ : Stmt} : StmtOK t s₁ → StmtOK t s₂ → StmtOK t (.ifLtR a b s₁ s₂)
  | whileLtN {a b : ℕ} {s : Stmt} : (a != t) = true → (b != t) = true → StmtOK t s →
      StmtOK t (.whileLtN a b s)
  | whileLtR {a b : ℕ} {s : Stmt} : StmtOK t s → StmtOK t (.whileLtR a b s)

/-! ## The transformation -/

/-- The guarded form of one instruction. -/
def guardInstr (t : ℕ) : Instr → Stmt
  | .readX r a => .seq (.instr (.inputSize t)) (.ifLtN a t (.instr (.readX r a)) (.instr (.constR r 0)))
  | .readY r a => .seq (.instr (.inputSize t)) (.ifLtN a t (.instr (.readY r a)) (.instr (.constR r 0)))
  | i => .instr i

/-- **The read-guarded program.** -/
def guard (t : ℕ) : Stmt → Stmt
  | .skip => .skip
  | .instr i => guardInstr t i
  | .seq s₁ s₂ => .seq (guard t s₁) (guard t s₂)
  | .ifLtN a b s₁ s₂ => .ifLtN a b (guard t s₁) (guard t s₂)
  | .ifLtR a b s₁ s₂ => .ifLtR a b (guard t s₁) (guard t s₂)
  | .whileLtN a b s => .whileLtN a b (guard t s)
  | .whileLtR a b s => .whileLtR a b (guard t s)

/-! ## Executions with in-range reads -/

/-- An executed instruction does not read the input out of range. -/
def ReadOK (P : Polygon) (c : Config) : Instr → Prop
  | .readX _ a => c.nreg a < P.n
  | .readY _ a => c.nreg a < P.n
  | _ => True

/-- `Exec` in which every executed input read is in range. -/
inductive ExecS (P : Polygon) (W : ℕ) : Stmt → Config → Config → ℕ → Prop
  | skip {c : Config} : WordsBounded W c → ExecS P W .skip c c 0
  | instr {ins : Instr} {c c' : Config} : ins.IsStraight → ReadOK P c ins →
      ins.effect P c = some c' → WordsBounded W c → WordsBounded W c' → ExecS P W (.instr ins) c c' 1
  | seq {s t : Stmt} {c c₁ c₂ : Config} {k₁ k₂ : ℕ} :
      ExecS P W s c c₁ k₁ → ExecS P W t c₁ c₂ k₂ → ExecS P W (.seq s t) c c₂ (k₁ + k₂)
  | ifLtN_true {a b : ℕ} {t e : Stmt} {c c' : Config} {k : ℕ} : c.nreg a < c.nreg b →
      ExecS P W t c c' k → ExecS P W (.ifLtN a b t e) c c' (k + 1)
  | ifLtN_false {a b : ℕ} {t e : Stmt} {c c' : Config} {k : ℕ} : ¬ c.nreg a < c.nreg b →
      ExecS P W e c c' k → ExecS P W (.ifLtN a b t e) c c' (k + 2)
  | ifLtR_true {a b : ℕ} {t e : Stmt} {c c' : Config} {k : ℕ} : c.rreg a < c.rreg b →
      ExecS P W t c c' k → ExecS P W (.ifLtR a b t e) c c' (k + 1)
  | ifLtR_false {a b : ℕ} {t e : Stmt} {c c' : Config} {k : ℕ} : ¬ c.rreg a < c.rreg b →
      ExecS P W e c c' k → ExecS P W (.ifLtR a b t e) c c' (k + 2)
  | whileLtN_false {a b : ℕ} {body : Stmt} {c : Config} : ¬ c.nreg a < c.nreg b →
      WordsBounded W c → ExecS P W (.whileLtN a b body) c c 2
  | whileLtN_true {a b : ℕ} {body : Stmt} {c c₁ c' : Config} {k₁ k₂ : ℕ} : c.nreg a < c.nreg b →
      ExecS P W body c c₁ k₁ → ExecS P W (.whileLtN a b body) c₁ c' k₂ →
      ExecS P W (.whileLtN a b body) c c' (k₁ + 2 + k₂)
  | whileLtR_false {a b : ℕ} {body : Stmt} {c : Config} : ¬ c.rreg a < c.rreg b →
      WordsBounded W c → ExecS P W (.whileLtR a b body) c c 2
  | whileLtR_true {a b : ℕ} {body : Stmt} {c c₁ c' : Config} {k₁ k₂ : ℕ} : c.rreg a < c.rreg b →
      ExecS P W body c c₁ k₁ → ExecS P W (.whileLtR a b body) c₁ c' k₂ →
      ExecS P W (.whileLtR a b body) c c' (k₁ + 2 + k₂)

end

/-! ## Simulation -/

/-- `c` with register `t` set to `v`. -/
@[expose] public def setT (t v : ℕ) (c : Config) : Config := { c with nreg := upd c.nreg t v }

section sim

variable {P : Polygon} {W : ℕ}

public theorem vtx_of_le {i : ℕ} (h : P.n ≤ i) : P.vtx i = (0, 0) := by
  unfold Polygon.vtx
  unfold Polygon.n at h
  simp [List.getD, List.getElem?_eq_none h]

public theorem setT_nreg_ne {t v r : ℕ} {c : Config} (h : r ≠ t) : (setT t v c).nreg r = c.nreg r := by
  simp [setT, upd, h]

public theorem setT_nreg_t {t v : ℕ} {c : Config} : (setT t v c).nreg t = v := by simp [setT, upd]

public theorem setT_wb {t v : ℕ} {c : Config} (hc : WordsBounded W c) (hv : v ≤ W) :
    WordsBounded W (setT t v c) := by
  refine ⟨fun r => ?_, hc.2⟩
  by_cases h : r = t
  · subst h; rw [setT_nreg_t]; exact hv
  · rw [setT_nreg_ne h]; exact hc.1 r

theorem ne_of_bne {a t : ℕ} (h : (a != t) = true) : a ≠ t := by simpa using h

/-- One straight-line instruction avoiding `t` commutes with setting `t`. -/
public theorem effect_setT {t v : ℕ} {ins : Instr} {c c' : Config} (hok : instrAvoids t ins = true)
    (he : ins.effect P c = some c') : ins.effect P (setT t v c) = some (setT t v c') := by
  have key : ∀ (f : ℕ → ℕ) (r w : ℕ), r ≠ t → upd (upd f t v) r w = upd (upd f r w) t v :=
    fun f r w h => upd_upd_comm f v w (Ne.symm h)
  have rd : ∀ a, a ≠ t → upd c.nreg t v a = c.nreg a := fun a h => upd_other _ _ _ h
  cases ins <;> simp only [instrAvoids, Bool.and_eq_true] at hok <;>
    simp only [Instr.effect, Option.some.injEq, setT] at he ⊢
  case divR r a b =>
    by_cases hb : c.rreg b = 0
    · simp [hb] at he
    · simp only [hb, ↓reduceIte, Option.some.injEq] at he ⊢; cases he; rfl
  all_goals first
    | (exact Option.noConfusion he)
    | (exact absurd hok (by decide))
    | (obtain ⟨⟨h1, h2⟩, h3⟩ := hok
       subst he; (try dsimp only)
       rw [rd _ (ne_of_bne h2), rd _ (ne_of_bne h3), key _ _ _ (ne_of_bne h1)])
    | (obtain ⟨⟨h1, h2⟩, h3⟩ := hok
       subst he; (try dsimp only)
       rw [rd _ (ne_of_bne h1), rd _ (ne_of_bne h2), rd _ (ne_of_bne h3)])
    | (obtain ⟨h1, h2⟩ := hok
       subst he; (try dsimp only)
       first
         | rw [rd _ (ne_of_bne h2), key _ _ _ (ne_of_bne h1)]
         | rw [rd _ (ne_of_bne h1), rd _ (ne_of_bne h2)])
    | (subst he; (try dsimp only); rw [rd _ (ne_of_bne hok)])
    | (subst he; (try dsimp only); rw [key _ _ _ (ne_of_bne hok)])
    | (subst he; rfl)

public theorem setT_setT {t v w : ℕ} {c : Config} : setT t w (setT t v c) = setT t w c := by
  simp [setT]

public theorem setT_rreg {t v : ℕ} {c : Config} : (setT t v c).rreg = c.rreg := rfl

public theorem readOK_of_not_read {c : Config} {ins : Instr} (h1 : ∀ r a, ins ≠ .readX r a)
    (h2 : ∀ r a, ins ≠ .readY r a) : ReadOK P c ins := by
  cases ins <;> first | trivial | exact absurd rfl (h1 _ _) | exact absurd rfl (h2 _ _)

/-- The guarded read: from `setT t v c`, the guarded `readX`/`readY` reaches `setT t n c'` in
at most `4` steps, reading in range. -/
public theorem guard_read {t v : ℕ} {c c' : Config} {r a : ℕ} {ins : Instr}
    (hins : ins = .readX r a ∨ ins = .readY r a) (hat : a ≠ t) (hvW : v ≤ W) (hn : P.n ≤ W)
    (he : ins.effect P c = some c') (hw : WordsBounded W c) (hw' : WordsBounded W c') :
    ∃ k', ExecS P W (.seq (.instr (.inputSize t)) (.ifLtN a t (.instr ins) (.instr (.constR r 0))))
      (setT t v c) (setT t P.n c') k' ∧ k' ≤ 4 := by
  have h0 : (Instr.inputSize t).effect P (setT t v c) = some (setT t P.n c) := by
    simp [Instr.effect, setT]
  have e0 : ExecS P W (.instr (.inputSize t)) (setT t v c) (setT t P.n c) 1 :=
    .instr rfl trivial h0 (setT_wb hw hvW) (setT_wb hw hn)
  have hok : instrAvoids t ins = true := by
    rcases hins with rfl | rfl <;> simpa [instrAvoids] using hat
  have hst : ins.IsStraight := by rcases hins with rfl | rfl <;> rfl
  have hna : (setT t P.n c).nreg a = c.nreg a := setT_nreg_ne hat
  by_cases hin : c.nreg a < P.n
  · have e1 : ExecS P W (.instr ins) (setT t P.n c) (setT t P.n c') 1 :=
      .instr hst (by rcases hins with rfl | rfl <;> (show (setT t P.n c).nreg a < P.n; rw [hna]; exact hin))
        (effect_setT hok he) (setT_wb hw hn) (setT_wb hw' hn)
    refine ⟨1 + (1 + 1), .seq e0 (.ifLtN_true ?_ e1), by omega⟩
    rw [hna, setT_nreg_t]; exact hin
  · have hv0 : P.vtx (c.nreg a) = (0, 0) := vtx_of_le (Nat.le_of_not_lt hin)
    have hc' : c' = { c with rreg := upd c.rreg r 0 } := by
      rcases hins with rfl | rfl <;>
        · simp only [Instr.effect, hv0, Option.some.injEq] at he; rw [← he]
    have h1 : (Instr.constR r 0).effect P (setT t P.n c) = some (setT t P.n c') := by
      rw [hc']; simp [Instr.effect, setT]
    have e1 : ExecS P W (.instr (.constR r 0)) (setT t P.n c) (setT t P.n c') 1 :=
      .instr rfl trivial h1 (setT_wb hw hn) (setT_wb hw' hn)
    refine ⟨1 + (1 + 2), .seq e0 (.ifLtN_false ?_ e1), by omega⟩
    rw [hna, setT_nreg_t]; exact hin

/-- **Simulation by the guarded program.**  From `setT t v c` (`v ≤ n`), the guarded program
reaches `setT t v' c'` (`v' ≤ n`) in at most `4 k` steps, reading the input only in range. -/
public theorem Exec.guard {s : Stmt} {c c' : Config} {k : ℕ} (h : Exec P W s c c' k) {t : ℕ}
    (hok : StmtOK t s) (hn : P.n ≤ W) {v : ℕ} (hv : v ≤ P.n) :
    ∃ k' v', ExecS P W (guard t s) (setT t v c) (setT t v' c') k' ∧ k' ≤ 4 * k ∧ v' ≤ P.n := by
  induction h generalizing v with
  | skip hw => exact ⟨0, v, .skip (setT_wb hw (hv.trans hn)), le_rfl, hv⟩
  | @instr ins c c' hs he hw hw' =>
    cases hok with
    | instr hi =>
      simp only [instrOK, Bool.and_eq_true, Bool.not_eq_true'] at hi
      obtain ⟨-, hav⟩ := hi
      cases ins with
      | readX r a =>
        obtain ⟨k', e, hk⟩ := guard_read (Or.inl rfl) (by simpa [instrAvoids] using hav)
          (hv.trans hn) hn he hw hw'
        exact ⟨k', P.n, e, by omega, le_rfl⟩
      | readY r a =>
        obtain ⟨k', e, hk⟩ := guard_read (Or.inr rfl) (by simpa [instrAvoids] using hav)
          (hv.trans hn) hn he hw hw'
        exact ⟨k', P.n, e, by omega, le_rfl⟩
      | _ =>
        exact ⟨1, v, .instr hs (by trivial) (effect_setT hav he) (setT_wb hw (hv.trans hn))
          (setT_wb hw' (hv.trans hn)), by omega, hv⟩
  | seq _ _ ih₁ ih₂ =>
    cases hok with
    | seq h₁ h₂ =>
      obtain ⟨k₁, v₁, e₁, hk₁, hv₁⟩ := ih₁ h₁ hv
      obtain ⟨k₂, v₂, e₂, hk₂, hv₂⟩ := ih₂ h₂ hv₁
      exact ⟨k₁ + k₂, v₂, .seq e₁ e₂, by omega, hv₂⟩
  | ifLtN_true ht _ ih =>
    cases hok with
    | ifLtN ha hb h₁ _ =>
      obtain ⟨k₁, v₁, e₁, hk₁, hv₁⟩ := ih h₁ hv
      refine ⟨k₁ + 1, v₁, .ifLtN_true ?_ e₁, by omega, hv₁⟩
      rwa [setT_nreg_ne (ne_of_bne ha), setT_nreg_ne (ne_of_bne hb)]
  | ifLtN_false ht _ ih =>
    cases hok with
    | ifLtN ha hb _ h₂ =>
      obtain ⟨k₁, v₁, e₁, hk₁, hv₁⟩ := ih h₂ hv
      refine ⟨k₁ + 2, v₁, .ifLtN_false ?_ e₁, by omega, hv₁⟩
      rwa [setT_nreg_ne (ne_of_bne ha), setT_nreg_ne (ne_of_bne hb)]
  | ifLtR_true ht _ ih =>
    cases hok with
    | ifLtR h₁ _ =>
      obtain ⟨k₁, v₁, e₁, hk₁, hv₁⟩ := ih h₁ hv
      exact ⟨k₁ + 1, v₁, .ifLtR_true ht e₁, by omega, hv₁⟩
  | ifLtR_false ht _ ih =>
    cases hok with
    | ifLtR _ h₂ =>
      obtain ⟨k₁, v₁, e₁, hk₁, hv₁⟩ := ih h₂ hv
      exact ⟨k₁ + 2, v₁, .ifLtR_false ht e₁, by omega, hv₁⟩
  | whileLtN_false ht hw =>
    cases hok with
    | whileLtN ha hb _ =>
      refine ⟨2, v, .whileLtN_false ?_ (setT_wb hw (hv.trans hn)), by omega, hv⟩
      rwa [setT_nreg_ne (ne_of_bne ha), setT_nreg_ne (ne_of_bne hb)]
  | whileLtN_true ht _ _ ih₁ ih₂ =>
    have hok' := hok
    cases hok with
    | whileLtN ha hb h₁ =>
      obtain ⟨k₁, v₁, e₁, hk₁, hv₁⟩ := ih₁ h₁ hv
      obtain ⟨k₂, v₂, e₂, hk₂, hv₂⟩ := ih₂ hok' hv₁
      refine ⟨k₁ + 2 + k₂, v₂, .whileLtN_true ?_ e₁ e₂, by omega, hv₂⟩
      rwa [setT_nreg_ne (ne_of_bne ha), setT_nreg_ne (ne_of_bne hb)]
  | whileLtR_false ht hw =>
    exact ⟨2, v, .whileLtR_false ht (setT_wb hw (hv.trans hn)), by omega, hv⟩
  | whileLtR_true ht _ _ ih₁ ih₂ =>
    have hok' := hok
    cases hok with
    | whileLtR h₁ =>
      obtain ⟨k₁, v₁, e₁, hk₁, hv₁⟩ := ih₁ h₁ hv
      obtain ⟨k₂, v₂, e₂, hk₂, hv₂⟩ := ih₂ hok' hv₁
      exact ⟨k₁ + 2 + k₂, v₂, .whileLtR_true ht e₁ e₂, by omega, hv₂⟩

end sim

/-! ## Read-safe runs of the compiled code -/

section safe

variable {P : Polygon} {W : ℕ}

/-- Forget the in-range condition. -/
public theorem ExecS.toExec {s : Stmt} {c c' : Config} {k : ℕ} (h : ExecS P W s c c' k) :
    Exec P W s c c' k := by
  induction h with
  | skip hw => exact .skip hw
  | instr hs _ he hw hw' => exact .instr hs he hw hw'
  | seq _ _ ih₁ ih₂ => exact .seq ih₁ ih₂
  | ifLtN_true ht _ ih => exact .ifLtN_true ht ih
  | ifLtN_false ht _ ih => exact .ifLtN_false ht ih
  | ifLtR_true ht _ ih => exact .ifLtR_true ht ih
  | ifLtR_false ht _ ih => exact .ifLtR_false ht ih
  | whileLtN_false ht hw => exact .whileLtN_false ht hw
  | whileLtN_true ht _ _ ih₁ ih₂ => exact .whileLtN_true ht ih₁ ih₂
  | whileLtR_false ht hw => exact .whileLtR_false ht hw
  | whileLtR_true ht _ _ ih₁ ih₂ => exact .whileLtR_true ht ih₁ ih₂

/-- Every configuration visited by the first `k` steps from `c` is read-safe. -/
public def SafeAlong (q : Program) (P : Polygon) (k : ℕ) (c : Config) : Prop :=
  ∀ i, i < k → ∀ d, run q P i c = some d → ¬ OutOfRangeRead q P d

public theorem SafeAlong.zero {q : Program} {c : Config} : SafeAlong q P 0 c := fun _ h => absurd h (by omega)

public theorem SafeAlong.cons {q : Program} {k : ℕ} {c c₁ : Config} (h0 : ¬ OutOfRangeRead q P c)
    (hs : step q P c = some c₁) (h : SafeAlong q P k c₁) : SafeAlong q P (k + 1) c := by
  intro i hi d hd
  cases i with
  | zero => simp only [run_zero, Option.some.injEq] at hd; exact hd ▸ h0
  | succ i => rw [run_succ_of_step hs] at hd; exact h i (by omega) d hd

public theorem SafeAlong.trans {q : Program} {a b : ℕ} {c c₁ : Config} (h₁ : SafeAlong q P a c)
    (hr : run q P a c = some c₁) (h₂ : SafeAlong q P b c₁) : SafeAlong q P (a + b) c := by
  intro i hi d hd
  by_cases hia : i < a
  · exact h₁ i hia d hd
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt hia)
    rw [run_add_of_run hr] at hd
    exact h₂ j (by omega) d hd

public theorem SafeAlong.cast {q : Program} {k k' : ℕ} {c : Config} (h : SafeAlong q P k c) (hk : k = k') :
    SafeAlong q P k' c := hk ▸ h

/-- No out-of-range read is attempted at an instruction satisfying `ReadOK`. -/
public theorem not_oor {q : Program} {d : Config} {ins : Instr} (h : q[d.pc]? = some ins)
    (hr : ReadOK P d ins) : ¬ OutOfRangeRead q P d := by
  rintro ⟨r, a, hp | hp, hn⟩ <;> rw [h] at hp <;> cases hp <;> exact absurd hr (by
    simp only [ReadOK]; omega)

/-- **Read safety of the compiled code.**  An `ExecS` execution placed at `base` in `q` runs
through read-safe configurations only. -/
public theorem ExecS.safeAlong {s : Stmt} {c c' : Config} {k : ℕ} (h : ExecS P W s c c' k) {q : Program}
    {base : ℕ} (hq : SubAt (compile s base) q base) : SafeAlong q P k { c with pc := base } := by
  induction h generalizing q base with
  | skip _ => exact SafeAlong.zero
  | @instr ins c c' hs hr he hw hw' =>
    have hq0 : q[base]? = some ins := SubAt.singleton_iff.mp hq
    have hst : step q P { c with pc := base } = some { c' with pc := base + 1 } := by
      have := Instr.step_of_effect (P := P) (c := { c with pc := base }) hq0 hs
        (by rw [Instr.effect_setPc, he]; rfl)
      exact this
    exact SafeAlong.cons (not_oor (d := { c with pc := base }) hq0 (by cases ins <;> exact hr))
      hst SafeAlong.zero
  | @seq s t c c₁ c₂ k₁ k₂ e₁ _ ih₁ ih₂ =>
    simp only [compile] at hq
    have hq₁ := hq.of_append_left
    have hq₂ : SubAt (compile t (base + codeSize s)) q (base + codeSize s) :=
      hq.of_append_right.cast (by rw [length_compile])
    exact (ih₁ hq₁).trans (e₁.toExec.runsTo hq₁).1 (ih₂ hq₂)
  | @ifLtN_true a b t e c c' k ht _ ih =>
    simp only [compile] at hq
    have h0 : q[base]? = some (.brLtN a b (base + 2 + codeSize e)) := hq.head
    have hqt : SubAt (compile t (base + 2 + codeSize e)) q (base + 2 + codeSize e) :=
      hq.tail.of_append_right.tail.cast (by rw [length_compile]; omega)
    exact (SafeAlong.cons (not_oor (d := { c with pc := base }) h0 trivial) (step_brLtN_true (c := { c with pc := base }) h0 ht) (ih hqt)).cast
      (by omega)
  | @ifLtN_false a b t e c c' k ht e₁ ih =>
    simp only [compile] at hq
    have h0 : q[base]? = some (.brLtN a b (base + 2 + codeSize e)) := hq.head
    have hqe : SubAt (compile e (base + 1)) q (base + 1) := hq.tail.of_append_left
    have hj : q[base + 1 + codeSize e]? = some (.jump (base + 2 + codeSize e + codeSize t)) :=
      hq.tail.of_append_right.cast (by rw [length_compile]) |>.head
    have hrun := (e₁.toExec.runsTo hqe).1
    have hlast : SafeAlong q P 1 { c' with pc := base + 1 + codeSize e } :=
      SafeAlong.cons (not_oor (d := { c' with pc := base + 1 + codeSize e }) hj trivial) (step_jump (c := { c' with pc := base + 1 + codeSize e }) hj) SafeAlong.zero
    exact (SafeAlong.cons (not_oor (d := { c with pc := base }) h0 trivial) (step_brLtN_false (c := { c with pc := base }) h0 ht)
      ((ih hqe).trans hrun hlast)).cast (by omega)
  | @ifLtR_true a b t e c c' k ht _ ih =>
    simp only [compile] at hq
    have h0 : q[base]? = some (.brLtR a b (base + 2 + codeSize e)) := hq.head
    have hqt : SubAt (compile t (base + 2 + codeSize e)) q (base + 2 + codeSize e) :=
      hq.tail.of_append_right.tail.cast (by rw [length_compile]; omega)
    exact (SafeAlong.cons (not_oor (d := { c with pc := base }) h0 trivial) (step_brLtR_true (c := { c with pc := base }) h0 ht) (ih hqt)).cast
      (by omega)
  | @ifLtR_false a b t e c c' k ht e₁ ih =>
    simp only [compile] at hq
    have h0 : q[base]? = some (.brLtR a b (base + 2 + codeSize e)) := hq.head
    have hqe : SubAt (compile e (base + 1)) q (base + 1) := hq.tail.of_append_left
    have hj : q[base + 1 + codeSize e]? = some (.jump (base + 2 + codeSize e + codeSize t)) :=
      hq.tail.of_append_right.cast (by rw [length_compile]) |>.head
    have hrun := (e₁.toExec.runsTo hqe).1
    have hlast : SafeAlong q P 1 { c' with pc := base + 1 + codeSize e } :=
      SafeAlong.cons (not_oor (d := { c' with pc := base + 1 + codeSize e }) hj trivial) (step_jump (c := { c' with pc := base + 1 + codeSize e }) hj) SafeAlong.zero
    exact (SafeAlong.cons (not_oor (d := { c with pc := base }) h0 trivial) (step_brLtR_false (c := { c with pc := base }) h0 ht)
      ((ih hqe).trans hrun hlast)).cast (by omega)
  | @whileLtN_false a b body c ht _ =>
    simp only [compile] at hq
    have h0 : q[base]? = some (.brLtN a b (base + 2)) := hq.head
    have h1 : q[base + 1]? = some (.jump (base + 3 + codeSize body)) := hq.tail.head
    exact SafeAlong.cons (not_oor (d := { c with pc := base }) h0 trivial) (step_brLtN_false (c := { c with pc := base }) h0 ht)
      (SafeAlong.cons (not_oor (d := { c with pc := base + 1 }) h1 trivial) (step_jump (c := { c with pc := base + 1 }) h1) SafeAlong.zero)
  | @whileLtN_true a b body c c₁ c' k₁ k₂ ht e₁ _ ih₁ ih₂ =>
    have hq' := hq
    simp only [compile] at hq
    have h0 : q[base]? = some (.brLtN a b (base + 2)) := hq.head
    have hqb : SubAt (compile body (base + 2)) q (base + 2) :=
      hq.tail.tail.of_append_left.cast (by omega)
    have hj : q[base + 2 + codeSize body]? = some (.jump base) :=
      hq.tail.tail.of_append_right.cast (by rw [length_compile]) |>.head
    have hrun := (e₁.toExec.runsTo hqb).1
    have hback : SafeAlong q P (1 + k₂) { c₁ with pc := base + 2 + codeSize body } :=
      SafeAlong.cons (not_oor (d := { c₁ with pc := base + 2 + codeSize body }) hj trivial) (step_jump (c := { c₁ with pc := base + 2 + codeSize body }) hj) (ih₂ hq') |>.cast (by omega)
    exact (SafeAlong.cons (not_oor (d := { c with pc := base }) h0 trivial) (step_brLtN_true (c := { c with pc := base }) h0 ht)
      ((ih₁ hqb).trans hrun hback)).cast (by omega)
  | @whileLtR_false a b body c ht _ =>
    simp only [compile] at hq
    have h0 : q[base]? = some (.brLtR a b (base + 2)) := hq.head
    have h1 : q[base + 1]? = some (.jump (base + 3 + codeSize body)) := hq.tail.head
    exact SafeAlong.cons (not_oor (d := { c with pc := base }) h0 trivial) (step_brLtR_false (c := { c with pc := base }) h0 ht)
      (SafeAlong.cons (not_oor (d := { c with pc := base + 1 }) h1 trivial) (step_jump (c := { c with pc := base + 1 }) h1) SafeAlong.zero)
  | @whileLtR_true a b body c c₁ c' k₁ k₂ ht e₁ _ ih₁ ih₂ =>
    have hq' := hq
    simp only [compile] at hq
    have h0 : q[base]? = some (.brLtR a b (base + 2)) := hq.head
    have hqb : SubAt (compile body (base + 2)) q (base + 2) :=
      hq.tail.tail.of_append_left.cast (by omega)
    have hj : q[base + 2 + codeSize body]? = some (.jump base) :=
      hq.tail.tail.of_append_right.cast (by rw [length_compile]) |>.head
    have hrun := (e₁.toExec.runsTo hqb).1
    have hback : SafeAlong q P (1 + k₂) { c₁ with pc := base + 2 + codeSize body } :=
      SafeAlong.cons (not_oor (d := { c₁ with pc := base + 2 + codeSize body }) hj trivial) (step_jump (c := { c₁ with pc := base + 2 + codeSize body }) hj) (ih₂ hq') |>.cast (by omega)
    exact (SafeAlong.cons (not_oor (d := { c with pc := base }) h0 trivial) (step_brLtR_true (c := { c with pc := base }) h0 ht)
      ((ih₁ hqb).trans hrun hback)).cast (by omega)

/-- **A read-safe execution from the initial configuration is a safe run** of the compiled
program followed by `halt` (guarded semantics, `SafeRun`). -/
public theorem safeRun_of_execS {s : Stmt} {c' : Config} {k : ℕ} (h : ExecS P W s initConfig c' k) :
    SafeRun (compile s 0 ++ [Instr.halt]) P W (k + 1) c'.output := by
  apply safeRun_of_runsWithin (runsWithin_of_exec h.toExec)
  have hsub : SubAt (compile s 0) (compile s 0 ++ [Instr.halt]) 0 := SubAt.append_left _ _
  have hsafe := h.safeAlong hsub
  have hrun := (h.toExec.runsTo hsub).1
  have hinit : ({ initConfig with pc := 0 } : Config) = initConfig := rfl
  rw [hinit] at hsafe hrun
  have hh : (compile s 0 ++ [Instr.halt])[codeSize s]? = some Instr.halt := by
    rw [show codeSize s = (compile s 0).length from (length_compile s 0).symm]
    exact List.getElem?_concat_length
  intro i d hd
  rcases Nat.lt_trichotomy i k with hi | rfl | hi
  · exact hsafe i hi d hd
  · rw [Nat.zero_add] at hrun
    rw [hrun] at hd; cases hd
    exact not_oor (d := { c' with pc := codeSize s }) hh trivial
  · rw [Nat.zero_add] at hrun
    have : AtHalt (compile s 0 ++ [Instr.halt]) { c' with pc := codeSize s } := hh
    rw [run_none_after_halt hrun this hi] at hd; cases hd

end safe

/-! ## Arithmetic steps for kernel-checked code sizes (`code_size`) -/

public theorem add_eq_lit {x y a b n : ℕ} (hx : x = a) (hy : y = b) (h : a + b = n) :
    x + y = n := by subst hx hy; exact h

public theorem add2_eq_lit {x y a b n : ℕ} (hx : x = a) (hy : y = b) (h : a + b + 2 = n) :
    x + y + 2 = n := by subst hx hy; exact h

public theorem add3_eq_lit {x a n : ℕ} (hx : x = a) (h : a + 3 = n) : x + 3 = n := by
  subst hx; exact h

/-! ## Static well-formedness of compiled code -/

/-- Every instruction of the statement is straight-line. -/
@[expose] public def AllStraight : Stmt → Prop
  | .skip => True
  | .instr i => i.isControl = false
  | .seq a b => AllStraight a ∧ AllStraight b
  | .ifLtN _ _ a b => AllStraight a ∧ AllStraight b
  | .ifLtR _ _ a b => AllStraight a ∧ AllStraight b
  | .whileLtN _ _ a => AllStraight a
  | .whileLtR _ _ a => AllStraight a

section wf

public theorem instrTargetsBelow_mono {m m' : ℕ} {ins : Instr} (h : instrTargetsBelow m ins = true)
    (hm : m ≤ m') : instrTargetsBelow m' ins = true := by
  cases ins <;> simp_all [instrTargetsBelow] <;> omega

/-- The guarded program of a `StmtOK` statement is straight-line. -/
public theorem allStraight_guard {t : ℕ} {s : Stmt} (h : StmtOK t s) : AllStraight (guard t s) := by
  induction h with
  | skip => trivial
  | @instr i hi =>
    simp only [instrOK, Bool.and_eq_true, Bool.not_eq_true'] at hi
    cases i <;> first | exact hi.1 | exact ⟨rfl, rfl, rfl⟩
  | seq _ _ ih₁ ih₂ => exact ⟨ih₁, ih₂⟩
  | ifLtN _ _ _ _ ih₁ ih₂ => exact ⟨ih₁, ih₂⟩
  | ifLtR _ _ ih₁ ih₂ => exact ⟨ih₁, ih₂⟩
  | whileLtN _ _ _ ih => exact ih
  | whileLtR _ ih => exact ih

/-- All jump/branch targets of compiled straight-line-based code lie in its range. -/
public theorem compile_targets {s : Stmt} (hs : AllStraight s) (base : ℕ) {ins : Instr}
    (h : ins ∈ compile s base) : instrTargetsBelow (base + codeSize s + 1) ins = true := by
  induction s generalizing base with
  | skip => simp [compile] at h
  | instr i =>
    simp only [compile, List.mem_singleton] at h
    subst h
    revert hs
    cases ins <;> simp [AllStraight, instrTargetsBelow, Instr.isControl]
  | seq a b iha ihb =>
    obtain ⟨ha, hb⟩ := hs
    simp only [compile, List.mem_append] at h
    rcases h with h | h
    · exact instrTargetsBelow_mono (iha ha base h) (by simp only [codeSize]; omega)
    · exact instrTargetsBelow_mono (ihb hb _ h) (by simp only [codeSize]; omega)
  | ifLtN x y a b iha ihb =>
    obtain ⟨ha, hb⟩ := hs
    simp only [compile, List.mem_cons, List.mem_append] at h
    rcases h with (rfl | h) | rfl | h
    · simp only [instrTargetsBelow, codeSize]; exact decide_eq_true (by omega)
    · exact instrTargetsBelow_mono (ihb hb _ h) (by simp only [codeSize]; omega)
    · simp only [instrTargetsBelow, codeSize]; exact decide_eq_true (by omega)
    · exact instrTargetsBelow_mono (iha ha _ h) (by simp only [codeSize]; omega)
  | ifLtR x y a b iha ihb =>
    obtain ⟨ha, hb⟩ := hs
    simp only [compile, List.mem_cons, List.mem_append] at h
    rcases h with (rfl | h) | rfl | h
    · simp only [instrTargetsBelow, codeSize]; exact decide_eq_true (by omega)
    · exact instrTargetsBelow_mono (ihb hb _ h) (by simp only [codeSize]; omega)
    · simp only [instrTargetsBelow, codeSize]; exact decide_eq_true (by omega)
    · exact instrTargetsBelow_mono (iha ha _ h) (by simp only [codeSize]; omega)
  | whileLtN x y a iha =>
    simp only [compile, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at h
    rcases h with (rfl | rfl | h) | rfl
    · simp only [instrTargetsBelow, codeSize]; exact decide_eq_true (by omega)
    · simp only [instrTargetsBelow, codeSize]; exact decide_eq_true (by omega)
    · exact instrTargetsBelow_mono (iha hs _ h) (by simp only [codeSize]; omega)
    · simp only [instrTargetsBelow, codeSize]; exact decide_eq_true (by omega)
  | whileLtR x y a iha =>
    simp only [compile, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at h
    rcases h with (rfl | rfl | h) | rfl
    · simp only [instrTargetsBelow, codeSize]; exact decide_eq_true (by omega)
    · simp only [instrTargetsBelow, codeSize]; exact decide_eq_true (by omega)
    · exact instrTargetsBelow_mono (iha hs _ h) (by simp only [codeSize]; omega)
    · simp only [instrTargetsBelow, codeSize]; exact decide_eq_true (by omega)

/-- **Static well-formedness** of a compiled straight-line-based statement followed by `halt`. -/
public theorem wellFormed_compile {s : Stmt} (hs : AllStraight s) :
    wellFormed (compile s 0 ++ [Instr.halt]) = true := by
  unfold wellFormed
  rw [Bool.and_eq_true, List.all_eq_true]
  refine ⟨fun ins h => ?_, by simp [instrNoFallThrough]⟩
  rw [List.length_append, length_compile, List.length_singleton]
  rw [List.mem_append, List.mem_singleton] at h
  rcases h with h | rfl
  · simpa using compile_targets hs 0 h
  · rfl

end wf

end Chazelle.Hardening.Program
