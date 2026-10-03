module

public import Chazelle.Refinement.Hook

/-!
# Refinement, part 2: determinism

`Exec.det`: the big-step semantics `Exec` is deterministic (the final configuration and the
instruction count are functions of the statement and the initial configuration).
`ExecH.det`: so is the observed semantics `ExecH`, for a functional call relation, and the log
is unique too.  Together with `exec_fill_iff` this makes "the log of the run" of a filled template
well defined (`ExecH.det_fill`).
-/

namespace Chazelle.Refinement

open Chazelle.Machine Chazelle.Core

@[expose] public section

/-- **Determinism of `Exec`.** -/
theorem _root_.Chazelle.Machine.Exec.det {P : Polygon} {W : ℕ} {s : Stmt} {c c₁ c₂ : Config}
    {k₁ k₂ : ℕ} (e₁ : Exec P W s c c₁ k₁) (e₂ : Exec P W s c c₂ k₂) : c₁ = c₂ ∧ k₁ = k₂ := by
  induction e₁ generalizing c₂ k₂ with
  | skip _ => cases e₂; exact ⟨rfl, rfl⟩
  | instr _ he _ _ =>
    cases e₂ with
    | instr _ he' _ _ => rw [he] at he'; cases he'; exact ⟨rfl, rfl⟩
  | seq _ _ ih₁ ih₂ =>
    cases e₂ with
    | seq f₁ f₂ =>
      obtain ⟨rfl, rfl⟩ := ih₁ f₁
      obtain ⟨rfl, rfl⟩ := ih₂ f₂
      exact ⟨rfl, rfl⟩
  | ifLtN_true ht _ ih =>
    cases e₂ with
    | ifLtN_true _ f => obtain ⟨rfl, rfl⟩ := ih f; exact ⟨rfl, rfl⟩
    | ifLtN_false hf _ => exact absurd ht hf
  | ifLtN_false ht _ ih =>
    cases e₂ with
    | ifLtN_true hf _ => exact absurd hf ht
    | ifLtN_false _ f => obtain ⟨rfl, rfl⟩ := ih f; exact ⟨rfl, rfl⟩
  | ifLtR_true ht _ ih =>
    cases e₂ with
    | ifLtR_true _ f => obtain ⟨rfl, rfl⟩ := ih f; exact ⟨rfl, rfl⟩
    | ifLtR_false hf _ => exact absurd ht hf
  | ifLtR_false ht _ ih =>
    cases e₂ with
    | ifLtR_true hf _ => exact absurd hf ht
    | ifLtR_false _ f => obtain ⟨rfl, rfl⟩ := ih f; exact ⟨rfl, rfl⟩
  | whileLtN_false ht _ =>
    cases e₂ with
    | whileLtN_false _ _ => exact ⟨rfl, rfl⟩
    | whileLtN_true hf _ _ => exact absurd hf ht
  | whileLtN_true ht _ _ ih₁ ih₂ =>
    cases e₂ with
    | whileLtN_false hf _ => exact absurd ht hf
    | whileLtN_true _ f₁ f₂ =>
      obtain ⟨rfl, rfl⟩ := ih₁ f₁
      obtain ⟨rfl, rfl⟩ := ih₂ f₂
      exact ⟨rfl, rfl⟩
  | whileLtR_false ht _ =>
    cases e₂ with
    | whileLtR_false _ _ => exact ⟨rfl, rfl⟩
    | whileLtR_true hf _ _ => exact absurd hf ht
  | whileLtR_true ht _ _ ih₁ ih₂ =>
    cases e₂ with
    | whileLtR_false hf _ => exact absurd ht hf
    | whileLtR_true _ f₁ f₂ =>
      obtain ⟨rfl, rfl⟩ := ih₁ f₁
      obtain ⟨rfl, rfl⟩ := ih₂ f₂
      exact ⟨rfl, rfl⟩

/-- A call relation is **functional**: the exit configuration and the count are determined by
the entry configuration. -/
def CallFun (R : Config → Config → ℕ → Prop) : Prop :=
  ∀ c c₁ c₂ k₁ k₂, R c c₁ k₁ → R c c₂ k₂ → c₁ = c₂ ∧ k₁ = k₂

/-- The calls of a procedure form a functional relation. -/
theorem callFun_exec (P : Polygon) (W : ℕ) (h : Stmt) : CallFun (Exec P W h) :=
  fun _ _ _ _ _ e₁ e₂ => e₁.det e₂

/-- **Determinism of `ExecH`**: for a functional call relation, the final configuration, the
count and the log are determined. -/
theorem ExecH.det {P : Polygon} {W : ℕ} {R : Config → Config → ℕ → Prop} (hR : CallFun R)
    {s : Stmt} {c c₁ c₂ : Config} {k₁ k₂ : ℕ} {L₁ L₂ : List Call}
    (e₁ : ExecH P W R s c c₁ k₁ L₁) (e₂ : ExecH P W R s c c₂ k₂ L₂) :
    c₁ = c₂ ∧ k₁ = k₂ ∧ L₁ = L₂ := by
  induction e₁ generalizing c₂ k₂ L₂ with
  | skip _ => cases e₂; exact ⟨rfl, rfl, rfl⟩
  | instr hi _ he _ _ =>
    cases e₂ with
    | instr _ _ he' _ _ => rw [he] at he'; cases he'; exact ⟨rfl, rfl, rfl⟩
    | call _ _ _ => exact absurd hi (by decide)
  | call hc _ _ =>
    cases e₂ with
    | instr hi _ _ _ _ => exact absurd hi (by decide)
    | call hc' _ _ => obtain ⟨rfl, rfl⟩ := hR _ _ _ _ _ hc hc'; exact ⟨rfl, rfl, rfl⟩
  | seq _ _ ih₁ ih₂ =>
    cases e₂ with
    | seq f₁ f₂ =>
      obtain ⟨rfl, rfl, rfl⟩ := ih₁ f₁
      obtain ⟨rfl, rfl, rfl⟩ := ih₂ f₂
      exact ⟨rfl, rfl, rfl⟩
  | ifLtN_true ht _ ih =>
    cases e₂ with
    | ifLtN_true _ f => obtain ⟨rfl, rfl, rfl⟩ := ih f; exact ⟨rfl, rfl, rfl⟩
    | ifLtN_false hf _ => exact absurd ht hf
  | ifLtN_false ht _ ih =>
    cases e₂ with
    | ifLtN_true hf _ => exact absurd hf ht
    | ifLtN_false _ f => obtain ⟨rfl, rfl, rfl⟩ := ih f; exact ⟨rfl, rfl, rfl⟩
  | ifLtR_true ht _ ih =>
    cases e₂ with
    | ifLtR_true _ f => obtain ⟨rfl, rfl, rfl⟩ := ih f; exact ⟨rfl, rfl, rfl⟩
    | ifLtR_false hf _ => exact absurd ht hf
  | ifLtR_false ht _ ih =>
    cases e₂ with
    | ifLtR_true hf _ => exact absurd hf ht
    | ifLtR_false _ f => obtain ⟨rfl, rfl, rfl⟩ := ih f; exact ⟨rfl, rfl, rfl⟩
  | whileLtN_false ht _ =>
    cases e₂ with
    | whileLtN_false _ _ => exact ⟨rfl, rfl, rfl⟩
    | whileLtN_true hf _ _ => exact absurd hf ht
  | whileLtN_true ht _ _ ih₁ ih₂ =>
    cases e₂ with
    | whileLtN_false hf _ => exact absurd ht hf
    | whileLtN_true _ f₁ f₂ =>
      obtain ⟨rfl, rfl, rfl⟩ := ih₁ f₁
      obtain ⟨rfl, rfl, rfl⟩ := ih₂ f₂
      exact ⟨rfl, rfl, rfl⟩
  | whileLtR_false ht _ =>
    cases e₂ with
    | whileLtR_false _ _ => exact ⟨rfl, rfl, rfl⟩
    | whileLtR_true hf _ _ => exact absurd hf ht
  | whileLtR_true ht _ _ ih₁ ih₂ =>
    cases e₂ with
    | whileLtR_false hf _ => exact absurd ht hf
    | whileLtR_true _ f₁ f₂ =>
      obtain ⟨rfl, rfl, rfl⟩ := ih₁ f₁
      obtain ⟨rfl, rfl, rfl⟩ := ih₂ f₂
      exact ⟨rfl, rfl, rfl⟩

/-- **The log of the run of a filled template is unique.** -/
theorem ExecH.det_fill {P : Polygon} {W : ℕ} {h s : Stmt} {c c₁ c₂ : Config} {k₁ k₂ : ℕ}
    {L₁ L₂ : List Call} (e₁ : ExecH P W (Exec P W h) s c c₁ k₁ L₁)
    (e₂ : ExecH P W (Exec P W h) s c c₂ k₂ L₂) : c₁ = c₂ ∧ k₁ = k₂ ∧ L₁ = L₂ :=
  ExecH.det (callFun_exec P W h) e₁ e₂

/-- The observed run of a filled template is the run of the filled program: any execution of
`s.fill h` and any observed execution of `s` with calls of `h` from the same configuration end
in the same configuration with the same count. -/
theorem ExecH.agree_fill {P : Polygon} {W : ℕ} {h s : Stmt} {c c₁ c₂ : Config} {k₁ k₂ : ℕ}
    {L : List Call} (e₁ : Exec P W (s.fill h) c c₁ k₁) (e₂ : ExecH P W (Exec P W h) s c c₂ k₂ L) :
    c₁ = c₂ ∧ k₁ = k₂ :=
  e₁.det e₂.erase

end

end Chazelle.Refinement
