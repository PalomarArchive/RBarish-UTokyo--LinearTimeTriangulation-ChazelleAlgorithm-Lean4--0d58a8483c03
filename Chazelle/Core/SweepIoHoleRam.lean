module

public import Chazelle.Core.RestoreTHoleMath

/-!
# The sweep RAM (WP-D), answers: small register programs for the holes (copied from WP-E)

Register-only building blocks with exact effects (`Out`: only the listed registers change):
a conditional subtraction (`condSub`), the tour step of a tour position (`candS`, `candIdx`),
the wrap of a walk index (`nxtS`), and the lemma turning such an execution into a run step.
-/

namespace Chazelle.Core

namespace SweepIo

@[expose] public section

open Machine Machine.Stmt Programs SweepPrim SignK

variable {P : Polygon} {W : ℕ} {c : Config}

/-- **Only the registers `L` change** (and nothing else of the configuration). -/
def Out (c c' : Config) (L : List ℕ) : Prop :=
  (∀ r, r ∉ L → c'.nreg r = c.nreg r) ∧ c'.rreg = c.rreg ∧ c'.nmem = c.nmem ∧
    c'.rmem = c.rmem ∧ c'.output = c.output

theorem Out.refl (c : Config) (L : List ℕ) : Out c c L :=
  ⟨fun _ _ => rfl, rfl, rfl, rfl, rfl⟩

theorem Out.trans {c c₁ c₂ : Config} {L₁ L₂ : List ℕ} (h₁ : Out c c₁ L₁) (h₂ : Out c₁ c₂ L₂) :
    Out c c₂ (L₁ ++ L₂) :=
  ⟨fun r hr => by
    simp only [List.mem_append, not_or] at hr
    rw [h₂.1 r hr.2, h₁.1 r hr.1], h₂.2.1.trans h₁.2.1, h₂.2.2.1.trans h₁.2.2.1,
    h₂.2.2.2.1.trans h₁.2.2.2.1, h₂.2.2.2.2.trans h₁.2.2.2.2⟩

theorem Out.mono {c c' : Config} {L L' : List ℕ} (h : Out c c' L) (hL : ∀ r ∈ L, r ∈ L') :
    Out c c' L' := ⟨fun r hr => h.1 r (fun h' => hr (hL r h')), h.2⟩

/-- One register instruction. -/
theorem out_instr {i : Instr} {r v : ℕ}
    (hex : Exec P W (.instr i) c { c with nreg := upd c.nreg r v } 1) :
    ∃ c', Exec P W (.instr i) c c' 1 ∧ c'.nreg r = v ∧ Out c c' [r] :=
  ⟨_, hex, by simp, fun q hq => by simp only [List.mem_singleton] at hq; simp [upd, hq],
    rfl, rfl, rfl, rfl⟩

/-! ## A conditional subtraction -/

/-- `dst := a < b ? a : a - b`. -/
def condSub (dst a b : ℕ) : Stmt := .ifLtN a b (.instr (.copyN dst a)) (.instr (.subN dst a b))

theorem condSub_exec (hw : WordsBounded W c) (dst a b : ℕ) :
    ∃ c', ∃ k ≤ 3, Exec P W (condSub dst a b) c c' k ∧
      c'.nreg dst = (if c.nreg a < c.nreg b then c.nreg a else c.nreg a - c.nreg b) ∧
      Out c c' [dst] := by
  unfold condSub
  by_cases h : c.nreg a < c.nreg b
  · obtain ⟨c', e, v, o⟩ := out_instr (P := P) (Exec.copyN hw dst a)
    exact ⟨c', _, by omega, .ifLtN_true h e, by rw [v, ite_eq_left h], o⟩
  · obtain ⟨c', e, v, o⟩ := out_instr (P := P) (Exec.subN hw dst a b)
    exact ⟨c', _, by omega, .ifLtN_false h e, by rw [v, ite_eq_right h], o⟩

/-! ## The tour step of a tour position -/

/-- `dst := candIdx m S j` for `j` in `jr`, `S` in `sr`, `2m` in `mr` (`t` scratch). -/
def candS (dst jr sr mr : ℕ) : Stmt :=
  .ifLtN jr sr (.seq (.instr (.subN dst mr sr)) (.instr (.addN dst dst jr)))
    (.instr (.subN dst jr sr))

theorem candS_exec (hw : WordsBounded W c) {dst jr sr mr : ℕ} (hd1 : dst ≠ jr) (_hd2 : dst ≠ sr)
    (_hd3 : dst ≠ mr) {m S j : ℕ} (hj : c.nreg jr = j) (hs : c.nreg sr = S)
    (hm : c.nreg mr = 2 * m) (hS : S ≤ 2 * m) (hW : 2 * m ≤ W) (_hjm : j ≤ 2 * m) :
    ∃ c', ∃ k ≤ 4, Exec P W (candS dst jr sr mr) c c' k ∧ c'.nreg dst = candIdx m S j ∧
      Out c c' [dst] := by
  unfold candS
  by_cases h : c.nreg jr < c.nreg sr
  · obtain ⟨c₁, e₁, v₁, o₁⟩ := out_instr (P := P) (Exec.subN hw dst mr sr)
    obtain ⟨c₂, e₂, v₂, o₂⟩ := out_instr (P := P) (Exec.addN e₁.wb_right dst dst jr
      (by rw [v₁, o₁.1 jr (by simp [hd1.symm]), hm, hs, hj]; rw [hj, hs] at h; omega))
    refine ⟨c₂, _, by omega, .ifLtN_true h (.seq e₁ e₂), ?_, (o₁.trans o₂).mono (by simp)⟩
    rw [v₂, v₁, o₁.1 jr (by simp [hd1.symm]), hm, hs, hj]
    rw [hj, hs] at h
    unfold candIdx; rw [ite_eq_left h]; omega
  · obtain ⟨c₁, e₁, v₁, o₁⟩ := out_instr (P := P) (Exec.subN hw dst jr sr)
    refine ⟨c₁, _, by omega, .ifLtN_false h e₁, ?_, o₁⟩
    rw [v₁, hj, hs]
    rw [hj, hs] at h
    unfold candIdx; rw [ite_eq_right h]

/-! ## Wrapping a walk index -/

/-- `r := r < n ? r : 0` (`n` in `nr`). -/
def nxtS (r nr : ℕ) : Stmt := .ifLtN r nr .skip (.instr (.constN r 0))

theorem nxtS_exec (hw : WordsBounded W c) (r nr : ℕ) :
    ∃ c', ∃ k ≤ 3, Exec P W (nxtS r nr) c c' k ∧
      c'.nreg r = (if c.nreg r < c.nreg nr then c.nreg r else 0) ∧ Out c c' [r] := by
  unfold nxtS
  by_cases h : c.nreg r < c.nreg nr
  · exact ⟨c, _, by omega, .ifLtN_true h (.skip hw), by rw [ite_eq_left h], Out.refl _ _⟩
  · obtain ⟨c', e, v, o⟩ := out_instr (P := P) (Exec.constN hw r 0 (Nat.zero_le _))
    exact ⟨c', _, by omega, .ifLtN_false h e, by rw [v, ite_eq_right h], o⟩

/-- The wrap of `q + 1` below `n` is `(q + 1) % n`. -/
theorem wrap_succ {q n : ℕ} (hq : q < n) : (if q + 1 < n then q + 1 else 0) = (q + 1) % n := by
  split_ifs with h
  · exact (Nat.mod_eq_of_lt h).symm
  · rw [show q + 1 = n by omega, Nat.mod_self]

/-- Two conditional subtractions of `2m` compute the tour position. -/
theorem condSub2 {m S i : ℕ} (_hm : 0 < m) (hS : S ≤ 2 * m) (hi : i ≤ 2 * m) :
    (let t := S + i; let t' := if t < 2 * m then t else t - 2 * m;
      if t' < 2 * m then t' else t' - 2 * m) = (S + i) % (2 * m) := by
  simp only
  by_cases h1 : S + i < 2 * m
  · rw [ite_eq_left h1, ite_eq_left h1, Nat.mod_eq_of_lt h1]
  · rw [ite_eq_right h1]
    by_cases h2 : S + i - 2 * m < 2 * m
    · rw [ite_eq_left h2, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt h2]
    · rw [ite_eq_right h2]
      have e : S + i = 2 * m + 2 * m := by omega
      rw [e, Nat.add_mod_right, Nat.mod_self]; omega

end

end SweepIo

end Chazelle.Core
