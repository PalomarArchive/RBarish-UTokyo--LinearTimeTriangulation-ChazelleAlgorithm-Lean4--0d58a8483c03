module

public import Chazelle.Programs.Tactics

/-!
# The lexicographically smallest vertex

A structured program `minVertexStmt` that scans the vertices of the input polygon and
leaves in natural register `0` the index of the lexicographically smallest vertex (smallest
abscissa, ties broken by smallest ordinate, further ties broken by smallest index).  No
simplicity assumption is made.

## Register allocation

| register | role                              |
|----------|-----------------------------------|
| `nreg 0` | `m`, the current minimiser (result) |
| `nreg 1` | `i`, the loop counter             |
| `nreg 2` | `n = P.n`                         |
| `nreg 3` | the constant `1`                  |
| `rreg 0` | `x_i`                             |
| `rreg 1` | `y_i`                             |
| `rreg 2` | `x_m`                             |
| `rreg 3` | `y_m`                             |

Natural registers `≥ 4`, real registers `≥ 4`, both memories and the output are untouched.

## Costs (exact, in executed machine instructions)

* initialisation: `4`;
* one loop iteration: reads `4`, update `≤ 6`, increment `1`, loop overhead `2`: `≤ 13`;
* loop exit: `2`.

Total: `≤ 13 * (P.n - 1) + 6` (the loop runs `P.n - 1` times), hence `≤ 13 * P.n + 6`.
The natural values manipulated are `0, 1, i ≤ max P.n 1, m < i` and `P.n`, so the word
bound `W` must satisfy `P.n ≤ W` and `1 ≤ W`; `W = P.n + 1` works.

## Main results

* `minVertex_exec`: the spec lemma (cost, result, frame).
* `minVertex_runsWithin`: the compiled program `minVertexProgram = compile minVertexStmt 0 ++
  [halt]` satisfies `RunsWithin minVertexProgram P (P.n + 1) (13 * P.n + 7) []`.
-/

namespace Chazelle

namespace Programs

open Machine Machine.Stmt

@[expose] public section

/-! ### The lexicographic order on points -/

/-- Lexicographic `≤` on points: smaller abscissa, or equal abscissa and `≤` ordinate. -/
def lexLE (p q : Point) : Prop := p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 ≤ q.2)

/-- Lexicographic `<` on points. -/
def lexLT (p q : Point) : Prop := p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 < q.2)

theorem lexLE_refl (p : Point) : lexLE p p := Or.inr ⟨rfl, le_rfl⟩

theorem lexLE_trans {p q r : Point} (h₁ : lexLE p q) (h₂ : lexLE q r) : lexLE p r := by
  rcases h₁ with h₁ | ⟨h₁, h₁'⟩ <;> rcases h₂ with h₂ | ⟨h₂, h₂'⟩
  · exact Or.inl (h₁.trans h₂)
  · exact Or.inl (h₂ ▸ h₁)
  · exact Or.inl (h₁ ▸ h₂)
  · exact Or.inr ⟨h₁.trans h₂, h₁'.trans h₂'⟩

theorem lexLE_of_lexLT {p q : Point} (h : lexLT p q) : lexLE p q := by
  rcases h with h | ⟨h, h'⟩
  · exact Or.inl h
  · exact Or.inr ⟨h, h'.le⟩

/-- Totality: if `p` is not lexicographically smaller than `q` then `q ≤ p`. -/
theorem lexLE_of_not_lexLT {p q : Point} (h : ¬ lexLT p q) : lexLE q p := by
  rcases lt_trichotomy p.1 q.1 with h₁ | h₁ | h₁
  · exact absurd (Or.inl h₁) h
  · rcases lt_or_ge p.2 q.2 with h₂ | h₂
    · exact absurd (Or.inr ⟨h₁, h₂⟩) h
    · exact Or.inr ⟨h₁.symm, h₂⟩
  · exact Or.inl h₁

/-- Two points that are lexicographically `≤` each other are equal. -/
theorem lexLE_antisymm {p q : Point} (h₁ : lexLE p q) (h₂ : lexLE q p) : p = q := by
  rcases h₁ with h₁ | ⟨h₁, h₁'⟩ <;> rcases h₂ with h₂ | ⟨h₂, h₂'⟩
  · exact absurd (h₁.trans h₂) (lt_irrefl _)
  · exact absurd (h₂ ▸ h₁) (lt_irrefl _)
  · exact absurd (h₁ ▸ h₂) (lt_irrefl _)
  · exact Prod.ext h₁ (le_antisymm h₁' h₂')

/-! ### The program -/

/-- `n := P.n; one := 1; m := 0; i := 1`. -/
def minVertexInit : Stmt := block [.inputSize 2, .constN 3 1, .constN 0 0, .constN 1 1]

/-- `x_i := X[i]; y_i := Y[i]; x_m := X[m]; y_m := Y[m]`. -/
def minVertexRead : Stmt := block [.readX 0 1, .readY 1 1, .readX 2 0, .readY 3 0]

/-- `if x_i < x_m then m := i else if x_m < x_i then skip else if y_i < y_m then m := i`. -/
def minVertexUpdate : Stmt :=
  .ifLtR 0 2 (.instr (.copyN 0 1))
    (.ifLtR 2 0 .skip (.ifLtR 1 3 (.instr (.copyN 0 1)) .skip))

/-- The loop body: read, update, `i := i + 1`. -/
def minVertexBody : Stmt := .seq (.seq minVertexRead minVertexUpdate) (.instr (.addN 1 1 3))

/-- `while i < n do body`. -/
def minVertexLoop : Stmt := .whileLtN 1 2 minVertexBody

/-- The whole program. -/
def minVertexStmt : Stmt := .seq minVertexInit minVertexLoop

/-- The compiled RAM program: `minVertexStmt` at address `0` followed by `halt`. -/
def minVertexProgram : Program := compile minVertexStmt 0 ++ [.halt]

/-! ### Spec lemmas for the pieces -/

section pieces
variable {P : Polygon} {W : ℕ}

/-- The update: cost `≤ 6`; `m` becomes `i` exactly when `(x_i, y_i) <ₗₑₓ (x_m, y_m)`;
nothing else changes. -/
theorem minVertexUpdate_exec (c : Config) (hc : WordsBounded W c) :
    ∃ c' k, Exec P W minVertexUpdate c c' k ∧ k ≤ 6 ∧
      (lexLT (c.rreg 0, c.rreg 1) (c.rreg 2, c.rreg 3) → c'.nreg 0 = c.nreg 1) ∧
      (¬ lexLT (c.rreg 0, c.rreg 1) (c.rreg 2, c.rreg 3) → c'.nreg 0 = c.nreg 0) ∧
      (∀ r, r ≠ 0 → c'.nreg r = c.nreg r) ∧ c'.rreg = c.rreg ∧ c'.nmem = c.nmem ∧
      c'.rmem = c.rmem ∧ c'.output = c.output := by
  unfold minVertexUpdate
  by_cases h₁ : c.rreg 0 < c.rreg 2
  · refine spec_ifLtR_true h₁ (spec_instr (Exec.copyN hc 0 1) fun _ => ?_)
    refine ⟨by omega, fun _ => by config_simp, fun h => absurd (Or.inl h₁) h, fun r hr => ?_,
      rfl, rfl, rfl, rfl⟩
    simp [hr]
  · refine spec_ifLtR_false h₁ ?_
    by_cases h₂ : c.rreg 2 < c.rreg 0
    · refine spec_ifLtR_true h₂ (spec_skip hc ?_)
      have hx : ¬ lexLT (c.rreg 0, c.rreg 1) (c.rreg 2, c.rreg 3) := by
        rintro (h | ⟨h, -⟩)
        · exact h₁ h
        · have h' : c.rreg 0 = c.rreg 2 := h
          rw [h'] at h₂
          exact lt_irrefl _ h₂
      exact ⟨by omega, fun h => absurd h hx, fun _ => rfl, fun _ _ => rfl, rfl, rfl, rfl, rfl⟩
    · refine spec_ifLtR_false h₂ ?_
      have hxeq : c.rreg 0 = c.rreg 2 := le_antisymm (not_lt.1 h₂) (not_lt.1 h₁)
      by_cases h₃ : c.rreg 1 < c.rreg 3
      · refine spec_ifLtR_true h₃ (spec_instr (Exec.copyN hc 0 1) fun _ => ?_)
        refine ⟨by omega, fun _ => by config_simp, fun h => absurd (Or.inr ⟨hxeq, h₃⟩) h,
          fun r hr => ?_, rfl, rfl, rfl, rfl⟩
        simp [hr]
      · refine spec_ifLtR_false h₃ (spec_skip hc ?_)
        have hx : ¬ lexLT (c.rreg 0, c.rreg 1) (c.rreg 2, c.rreg 3) := by
          rintro (h | ⟨-, h⟩)
          · exact h₁ h
          · exact h₃ h
        exact ⟨by omega, fun h => absurd h hx, fun _ => rfl, fun _ _ => rfl, rfl, rfl, rfl, rfl⟩

/-- The loop body: cost `≤ 11`; `m` becomes `i` exactly when vertex `i` is
lexicographically smaller than vertex `m`; `i` is incremented (by `nreg 3`); registers
`nreg ≥ 2` (other than `0, 1`), `rreg ≥ 4`, memory and output are unchanged. -/
theorem minVertexBody_exec (c : Config) (hc : WordsBounded W c)
    (hW : c.nreg 1 + c.nreg 3 ≤ W) :
    ∃ c' k, Exec P W minVertexBody c c' k ∧ k ≤ 11 ∧
      (lexLT (P.vtx (c.nreg 1)) (P.vtx (c.nreg 0)) → c'.nreg 0 = c.nreg 1) ∧
      (¬ lexLT (P.vtx (c.nreg 1)) (P.vtx (c.nreg 0)) → c'.nreg 0 = c.nreg 0) ∧
      c'.nreg 1 = c.nreg 1 + c.nreg 3 ∧
      (∀ r, r ≠ 0 → r ≠ 1 → c'.nreg r = c.nreg r) ∧ (∀ r, 4 ≤ r → c'.rreg r = c.rreg r) ∧
      c'.nmem = c.nmem ∧ c'.rmem = c.rmem ∧ c'.output = c.output := by
  unfold minVertexBody minVertexRead
  refine spec_seq (spec_seq ?_)
  exec_block
  refine spec_use (minVertexUpdate_exec _ ‹_›) ?_
  intro c₁ k₁ hk₁ hw₁ ⟨hlt, hnlt, hfr, hrr, hnm, hrm, hout⟩
  config_simp at hlt
  config_simp at hnlt
  config_simp at hfr
  config_simp at hrr
  config_simp at hnm
  config_simp at hrm
  config_simp at hout
  simp only [Prod.mk.eta] at hlt hnlt
  have hn1 : c₁.nreg 1 = c.nreg 1 := hfr 1 (by omega)
  have hn3 : c₁.nreg 3 = c.nreg 3 := hfr 3 (by omega)
  refine spec_instr (Exec.addN hw₁ 1 1 3 ?_) fun _ => ?_
  · rw [hn1, hn3]; exact hW
  · refine ⟨by omega, fun h => ?_, fun h => ?_, ?_, fun r hr0 hr1 => ?_, fun r hr => ?_,
      hnm, hrm, hout⟩
    · config_simp; exact hlt h
    · config_simp; exact hnlt h
    · config_simp; rw [hn1, hn3]
    · config_simp; rw [Machine.upd_other _ _ _ hr1]; exact hfr r hr0
    · config_simp; rw [hrr]; simp [show r ≠ 0 by omega, show r ≠ 1 by omega,
        show r ≠ 2 by omega, show r ≠ 3 by omega]

/-- The loop invariant, relative to the configuration `c₀` at loop entry: word bound,
`nreg 2 = n`, `nreg 3 = 1`, `m < i`, `i ≤ n` (or `i = 1` when `n = 0`), `m` is a
lexicographic minimiser among the indices `< i`, and the frame. -/
def MinVertexInv (P : Polygon) (W : ℕ) (c₀ c : Config) : Prop :=
  WordsBounded W c ∧ c.nreg 2 = P.n ∧ c.nreg 3 = 1 ∧ c.nreg 0 < c.nreg 1 ∧
    (c.nreg 1 ≤ P.n ∨ c.nreg 1 = 1) ∧
    (∀ j, j < c.nreg 1 → lexLE (P.vtx (c.nreg 0)) (P.vtx j)) ∧
    (∀ r, 4 ≤ r → c.nreg r = c₀.nreg r) ∧ (∀ r, 4 ≤ r → c.rreg r = c₀.rreg r) ∧
    c.nmem = c₀.nmem ∧ c.rmem = c₀.rmem ∧ c.output = c₀.output

/-- One iteration preserves the invariant, costs `≤ 11`, and decreases `n - i`. -/
theorem minVertexBody_inv (c₀ c : Config) (hI : MinVertexInv P W c₀ c)
    (ht : c.nreg 1 < c.nreg 2) :
    ∃ c' k, Exec P W minVertexBody c c' k ∧ MinVertexInv P W c₀ c' ∧ k ≤ 11 ∧
      P.n - c'.nreg 1 < P.n - c.nreg 1 := by
  obtain ⟨hw, hn, h1, hmi, hin, hmin, hfn, hfr, hnm, hrm, hout⟩ := hI
  have hnW : P.n ≤ W := hn ▸ hw.1 2
  obtain ⟨c', k, ex, hk, hlt, hnlt, hi, hfn', hfr', hnm', hrm', hout'⟩ :=
    minVertexBody_exec (P := P) c hw (by omega)
  refine ⟨c', k, ex, ?_, hk, by omega⟩
  refine ⟨ex.wb_right, by rw [hfn' 2 (by omega) (by omega), hn],
    by rw [hfn' 3 (by omega) (by omega), h1], ?_, by omega, ?_,
    fun r hr => by rw [hfn' r (by omega) (by omega), hfn r hr],
    fun r hr => by rw [hfr' r hr, hfr r hr], hnm'.trans hnm, hrm'.trans hrm, hout'.trans hout⟩
  · by_cases hl : lexLT (P.vtx (c.nreg 1)) (P.vtx (c.nreg 0))
    · rw [hlt hl]; omega
    · rw [hnlt hl]; omega
  · intro j hj
    rw [hi, h1] at hj
    by_cases hl : lexLT (P.vtx (c.nreg 1)) (P.vtx (c.nreg 0))
    · rw [hlt hl]
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
      · exact lexLE_trans (lexLE_of_lexLT hl) (hmin j hj)
      · exact lexLE_refl _
    · rw [hnlt hl]
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
      · exact hmin j hj
      · exact lexLE_of_not_lexLT hl

end pieces

/-! ### The main theorem -/

/-- **Spec lemma for `minVertexStmt`.**  From any word-bounded configuration, with
`P.n ≤ W` and `1 ≤ W`, the program executes with cost `≤ 13 * (P.n - 1) + 6` and ends with
`nreg 0` holding a lexicographic minimiser of the vertices (an index `< P.n` when `P.n ≥ 1`),
`nreg 2 = P.n`, `nreg 3 = 1`, `nreg 1 = P.n` when `P.n ≥ 1`; natural and real registers
`≥ 4`, both memories and the output are unchanged. -/
theorem minVertex_exec (P : Polygon) (W : ℕ) (hn : P.n ≤ W) (h1 : 1 ≤ W) (c : Config)
    (hc : WordsBounded W c) :
    ∃ c' k, Exec P W minVertexStmt c c' k ∧ k ≤ 13 * (P.n - 1) + 6 ∧
      (1 ≤ P.n → c'.nreg 0 < P.n) ∧
      (∀ i, i < P.n → lexLE (P.vtx (c'.nreg 0)) (P.vtx i)) ∧
      (1 ≤ P.n → c'.nreg 1 = P.n) ∧ c'.nreg 2 = P.n ∧ c'.nreg 3 = 1 ∧
      (∀ r, 4 ≤ r → c'.nreg r = c.nreg r) ∧ (∀ r, 4 ≤ r → c'.rreg r = c.rreg r) ∧
      c'.nmem = c.nmem ∧ c'.rmem = c.rmem ∧ c'.output = c.output := by
  unfold minVertexStmt minVertexInit minVertexLoop
  refine spec_seq ?_
  exec_block
  · -- `inputSize 2`: `P.n ≤ W`
    omega
  · -- `constN 3 1`: `1 ≤ W`
    omega
  · -- `constN 0 0`: `0 ≤ W`
    omega
  · -- `constN 1 1`: `1 ≤ W`
    omega
  -- the loop, from the explicit configuration after initialisation
  refine spec_imp (Exec.whileLtN_bounded (MinVertexInv P W c) (fun d => P.n - d.nreg 1) 11
    (fun _ h => h.1) (fun d hI ht => minVertexBody_inv (P := P) (W := W) c d hI ht) ?_) ?_
  · -- the invariant holds at entry (`m = 0`, `i = 1`)
    refine ⟨‹_›, rfl, rfl, Nat.zero_lt_one, Or.inr rfl, fun j hj => ?_, fun r hr => ?_,
      fun _ _ => rfl, rfl, rfl, rfl⟩
    · config_simp at hj
      obtain rfl : j = 0 := by omega
      exact lexLE_refl _
    · simp [show r ≠ 0 by omega, show r ≠ 1 by omega, show r ≠ 2 by omega,
        show r ≠ 3 by omega]
  · rintro c' k ⟨⟨hw, hn2, h13, hmi, hin, hmin, hfn, hfr, hnm, hrm, hout⟩, hexit, hk⟩
    config_simp at hk
    rw [hn2] at hexit
    have hi : 1 ≤ P.n → c'.nreg 1 = P.n := fun h => by omega
    refine ⟨by omega, fun h => by have := hi h; omega, fun i hi' => hmin i (by omega), hi, hn2,
      h13, hfn, hfr, hnm, hrm, hout⟩

/-- The cost bound of `minVertex_exec` in the simpler form `13 * P.n + 6`. -/
theorem minVertex_exec_le (P : Polygon) (W : ℕ) (hn : P.n ≤ W) (h1 : 1 ≤ W) (c : Config)
    (hc : WordsBounded W c) :
    ∃ c' k, Exec P W minVertexStmt c c' k ∧ k ≤ 13 * P.n + 6 ∧
      (1 ≤ P.n → c'.nreg 0 < P.n) ∧
      (∀ i, i < P.n → lexLE (P.vtx (c'.nreg 0)) (P.vtx i)) ∧ c'.output = c.output := by
  obtain ⟨c', k, ex, hk, hlt, hmin, -, -, -, -, -, -, -, hout⟩ := minVertex_exec P W hn h1 c hc
  exact ⟨c', k, ex, by omega, hlt, hmin, hout⟩

/-- **End to end.**  The compiled program halts on every input polygon within
`13 * P.n + 7` steps with words bounded by `P.n + 1` and empty output. -/
theorem minVertex_runsWithin (P : Polygon) :
    RunsWithin minVertexProgram P (P.n + 1) (13 * P.n + 7) [] := by
  obtain ⟨c', k, ex, hk, -, -, hout⟩ :=
    minVertex_exec_le P (P.n + 1) (by omega) (by omega) initConfig
      (wordsBounded_initConfig _)
  have h := runsWithin_of_exec_output ex (hout.trans rfl)
  exact Machine.RunsWithin.mono_steps h (by omega)

/-- The end-to-end statement in the `C * (P.n + 1)` form of the target. -/
theorem minVertex_runsWithin_linear (P : Polygon) :
    RunsWithin minVertexProgram P (P.n + 1) (20 * (P.n + 1)) [] :=
  Machine.RunsWithin.mono_steps (minVertex_runsWithin P) (by omega)

end

end Programs

end Chazelle
