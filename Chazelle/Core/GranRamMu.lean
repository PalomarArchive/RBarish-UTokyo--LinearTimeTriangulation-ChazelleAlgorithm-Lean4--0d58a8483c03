module

public import Chazelle.Core.GranRamBase
public import Chazelle.Core.SignKernelRam

/-!
# WP-F, RAM part 2: the integer weights on the RAM

Straight-line procedures (no stores) of band `bGran` (registers `90000 + i`):

* `cntInStmt`: `r102 := cntIn ch m r100 r101` (the counted edges of `[l, r)`);
* `gwStmt`: `r92 := gwt ch m n eg pz r90 r91` (the weight of the key interval between two ring
  positions), reading the arrays `eg`, `pz` of the state;
* `ddStmt`: `r89 := dd c r88` (does position `r88` die with the chord `c`);
* `jwStmt`: `r85 := jw c n` for the position `n` in `r86` with its death bit in `r87`.

Register map (band 9): constants `90014 γ`, `90015 n`, `90016 2m + 6`, `90017 ch`,
`90018 size`, `90019 = 1`, `90020 = 3`, `90021 = 2`, `90022 = 6`; bases `90030 … 90044`;
`90050` top, `90051` nlive; temporaries `90060 …`.
-/

namespace Chazelle.Core

namespace Gran

open Machine Machine.Stmt Programs SignK

@[expose] public section

/-- The temporaries `90060 … 90119`. -/
def Btmp (r : ℕ) : Bool := decide (90060 ≤ r ∧ r < 90120)

/-! ## Counting edges -/

/-- `r102 := cntIn ch m r100 r101`. -/
def cntInStmt : Stmt :=
  .ifLtN 90017 90019 (.instr (.subN 90102 90101 90100))
    (.seq (.ifLtN 90101 90016 (.instr (.copyN 90103 90101)) (.instr (.copyN 90103 90016)))
      (.seq (.ifLtN 90100 90022 (.instr (.copyN 90104 90022)) (.instr (.copyN 90104 90100)))
        (.instr (.subN 90102 90103 90104))))

theorem wr_cntInStmt : wr Btmp cntInStmt = true := by decide

/-- The bit of a Boolean. -/
def bit (b : Bool) : ℕ := if b then 1 else 0

theorem cntInStmt_exec {P : Polygon} {W : ℕ} (c : Config) (hw : WordsBounded W c) {ch : Bool}
    {m : ℕ} (h17 : c.nreg 90017 = bit ch) (h16 : c.nreg 90016 = 2 * m + 6)
    (h19 : c.nreg 90019 = 1) (h22 : c.nreg 90022 = 6) :
    ∃ c' k, Exec P W cntInStmt c c' k ∧ k ≤ 10 ∧
      c'.nreg 90102 = cntIn ch m (c.nreg 90100) (c.nreg 90101) ∧ FrameB Btmp c c' := by
  suffices h : ∃ c' k, Exec P W cntInStmt c c' k ∧ k ≤ 10 ∧
      c'.nreg 90102 = cntIn ch m (c.nreg 90100) (c.nreg 90101) by
    obtain ⟨c', k, e, hk, hr⟩ := h
    exact ⟨c', k, e, hk, hr, exec_frameB e wr_cntInStmt⟩
  unfold cntInStmt
  cases ch with
  | false =>
    refine spec_ifLtN_true (by rw [h17, h19]; decide)
      (spec_instr (Exec.subN hw _ _ _) fun _ => ⟨by omega, by config_simp; rfl⟩)
  | true =>
    refine spec_ifLtN_false (by rw [h17, h19]; decide) ?_
    have key : ∀ (c₁ : Config) (k₁ : ℕ), WordsBounded W c₁ → c₁.nreg 90103 = min (c.nreg 90101) (2 * m + 6) →
        (∀ r, r ≠ 90103 → c₁.nreg r = c.nreg r) → k₁ ≤ 3 →
        ∃ c' k₂, Exec P W (.seq (.ifLtN 90100 90022 (.instr (.copyN 90104 90022))
          (.instr (.copyN 90104 90100))) (.instr (.subN 90102 90103 90104))) c₁ c' k₂ ∧
          k₁ + k₂ + 2 ≤ 10 ∧ c'.nreg 90102 = cntIn true m (c.nreg 90100) (c.nreg 90101) := by
      intro c₁ k₁ hw₁ h103 hr hk₁
      have r100 := hr 90100 (by decide)
      have r22 := hr 90022 (by decide)
      by_cases hl : c.nreg 90100 < 6
      · refine spec_seq (spec_ifLtN_true (by rw [r100, r22, h22]; exact hl)
          (spec_instr (Exec.copyN hw₁ _ _) fun hw₂ => ?_))
        refine spec_instr (Exec.subN hw₂ _ _ _) fun _ => ⟨by omega, ?_⟩
        config_simp
        rw [h103, r22, h22]
        unfold cntIn; simp only [ite_true]
        rw [max_eq_right (show c.nreg 90100 ≤ 6 by omega)]
      · refine spec_seq (spec_ifLtN_false (by rw [r100, r22, h22]; exact hl)
          (spec_instr (Exec.copyN hw₁ _ _) fun hw₂ => ?_))
        refine spec_instr (Exec.subN hw₂ _ _ _) fun _ => ⟨by omega, ?_⟩
        config_simp
        rw [h103, r100]
        unfold cntIn; simp only [ite_true]
        rw [max_eq_left (show 6 ≤ c.nreg 90100 by omega)]
    by_cases hr : c.nreg 90101 < c.nreg 90016
    · have e1 := Exec.copyN (P := P) hw 90103 90101
      obtain ⟨c', k₂, e, hk, hres⟩ := key _ 2 e1.wb_right
        (by config_simp; rw [min_eq_left (show c.nreg 90101 ≤ 2 * m + 6 by rw [h16] at hr; omega)])
        (fun r hr' => by simp [upd, hr']) (by omega)
      exact ⟨_, _, .seq (Exec.ifLtN_true hr e1) e, by omega, hres⟩
    · have e1 := Exec.copyN (P := P) hw 90103 90016
      obtain ⟨c', k₂, e, hk, hres⟩ := key _ 3 e1.wb_right
        (by config_simp; rw [h16, min_eq_right (show 2 * m + 6 ≤ c.nreg 90101 by
          rw [h16] at hr; omega)])
        (fun r hr' => by simp [upd, hr']) (by omega)
      exact ⟨_, _, .seq (Exec.ifLtN_false hr e1) e, by omega, hres⟩

end

end Gran

end Chazelle.Core
