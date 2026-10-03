module

public import Chazelle.Core.FuseAsmList

/-!
# WP-F fusion assembly, part 4: collecting the answers of the sweep

`clLoop` scans a result list (four words per result: flag, `h`, `lp`, `rp`) and appends the
triple of every result with flag `1` at the allocator (`collect`).  Registers (band `bFuse`):

| register | content |
|---|---|
| `70111` | number of results |
| `70112` | loop index |
| `70113` | cursor in the result list |
| `70114`, `70119` | scratch |
| `70105`, `70108`, `70117`, `70118` | constants `1`, `0`, `4`, `2` |
-/

namespace Chazelle.Core

namespace FuseAsm

open Machine Machine.Stmt Programs SignK

@[expose] public section

/-- Copy the triple of the current result. -/
def clCopy : Stmt := block [.addN 70119 70113 70105, .loadN 70114 70119, .storeN ALLOC 70114,
  .addN ALLOC ALLOC 70105, .addN 70119 70119 70105, .loadN 70114 70119, .storeN ALLOC 70114,
  .addN ALLOC ALLOC 70105, .addN 70119 70119 70105, .loadN 70114 70119, .storeN ALLOC 70114,
  .addN ALLOC ALLOC 70105]

/-- One result. -/
def clBody : Stmt :=
  .seq (block [.loadN 70114 70113])
    (.seq (.ifLtN 70108 70114 (.ifLtN 70114 70118 clCopy .skip) .skip)
      (block [.addN 70113 70113 70117, .addN 70112 70112 70105]))

/-- The collection loop. -/
def clLoop : Stmt := .whileLtN 70112 70111 clBody

/-- `collect` of a list extended by one result. -/
theorem collect_append (R : List (ℕ × ℕ × ℕ × ℕ)) (r : ℕ × ℕ × ℕ × ℕ) :
    collect (R ++ [r]) = collect R ++ (if r.1 = 1 then [r.2] else []) := by
  unfold collect
  rw [List.filter_append, List.map_append]
  by_cases h : r.1 = 1 <;> simp [h]

theorem chordListAt_append {m : ℕ → ℕ} {A : ℕ} {L : List (ℕ × ℕ × ℕ)} (h : ChordListAt m A L)
    {x : ℕ × ℕ × ℕ} (h0 : m (A + 3 * L.length) = x.1) (h1 : m (A + 3 * L.length + 1) = x.2.1)
    (h2 : m (A + 3 * L.length + 2) = x.2.2) : ChordListAt m A (L ++ [x]) := by
  intro i hi
  rw [List.length_append, List.length_singleton] at hi
  rcases Nat.lt_or_ge i L.length with hlt | hge
  · have e : (L ++ [x]).getD i (0, 0, 0) = L.getD i (0, 0, 0) := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
    rw [e]; exact h i hlt
  · have hi' : i = L.length := by omega
    subst hi'
    have e : (L ++ [x]).getD L.length (0, 0, 0) = x := by
      simp [List.getD_eq_getElem?_getD]
    rw [e]
    exact ⟨h0, h1, h2⟩

set_option maxHeartbeats 4000000 in
theorem clCopy_exec {P : Polygon} {W : ℕ} (c : Config) (hw : WordsBounded W c) {s a : ℕ}
    (h13 : c.nreg 70113 = s) (hA : c.nreg ALLOC = a) (h05 : c.nreg 70105 = 1)
    (hs : s + 3 ≤ W) (ha : a + 3 ≤ W) (hsa : s + 3 < a) :
    ∃ c' k, Exec P W clCopy c c' k ∧ k = 12 ∧ c'.nreg ALLOC = a + 3 ∧
      (∀ x, (x < a ∨ a + 3 ≤ x) → c'.nmem x = c.nmem x) ∧
      c'.nmem a = c.nmem (s + 1) ∧ c'.nmem (a + 1) = c.nmem (s + 2) ∧
      c'.nmem (a + 2) = c.nmem (s + 3) ∧
      (∀ r, r ≠ 70114 → r ≠ 70119 → r ≠ ALLOC → c'.nreg r = c.nreg r) ∧
      c'.rreg = c.rreg ∧ c'.rmem = c.rmem ∧ c'.output = c.output := by
  unfold clCopy
  have hA' : c.nreg 9999 = a := hA
  exec_block
  all_goals try (simp (disch := omega) only [Config.nreg_mk, Config.nmem_mk, Machine.upd_same,
    Machine.upd_other, h13, hA', h05, ALLOC]; omega)
  refine ⟨rfl, ?_, fun x hx => ?_, ?_, ?_, ?_, fun r a1 a2 a3 => ?_, rfl, rfl, rfl⟩
  all_goals try (simp (disch := omega) only [Config.nreg_mk, Config.nmem_mk, Machine.upd_same,
    Machine.upd_other, h13, hA', h05, ALLOC])
  all_goals try omega
  · have a3' : r ≠ 9999 := a3
    simp (disch := omega) only [Config.nreg_mk, Machine.upd_other]

/-- The invariant of the collection loop. -/
structure CLI (W : ℕ) (R : List (ℕ × ℕ × ℕ × ℕ)) (RB LB : ℕ) (c₀ c : Config) : Prop where
  wb : WordsBounded W c
  i_le : c.nreg 70112 ≤ R.length
  cur : c.nreg 70113 = RB + 4 * c.nreg 70112
  alloc : c.nreg ALLOC = LB + 3 * (collect (R.take (c.nreg 70112))).length
  regs : ∀ r, r ≠ 70112 → r ≠ 70113 → r ≠ 70114 → r ≠ 70119 → r ≠ ALLOC → c.nreg r = c₀.nreg r
  low : ∀ a, a < LB → c.nmem a = c₀.nmem a
  list : ChordListAt c.nmem LB (collect (R.take (c.nreg 70112)))
  rr : c.rreg = c₀.rreg
  rm : c.rmem = c₀.rmem
  out : c.output = c₀.output

theorem collect_length_le (R : List (ℕ × ℕ × ℕ × ℕ)) : (collect R).length ≤ R.length := by
  unfold collect; rw [List.length_map]; exact List.length_filter_le _ _

set_option maxHeartbeats 4000000 in
theorem clBody_step {P : Polygon} {W : ℕ} {R : List (ℕ × ℕ × ℕ × ℕ)} {RB LB : ℕ} {c₀ c : Config}
    (hI : CLI W R RB LB c₀ c) (ht : c.nreg 70112 < R.length) (h05 : c₀.nreg 70105 = 1)
    (h08 : c₀.nreg 70108 = 0) (h17 : c₀.nreg 70117 = 4) (h18 : c₀.nreg 70118 = 2)
    (hR : ResultListAt c₀.nmem RB R) (hRB : RB + 4 * R.length ≤ LB)
    (hW : LB + 3 * R.length + 4 ≤ W) (hWK : R.length + 1 ≤ W) :
    ∃ c' k, Exec P W clBody c c' k ∧ CLI W R RB LB c₀ c' ∧ k ≤ 19 ∧
      c'.nreg 70112 = c.nreg 70112 + 1 := by
  obtain ⟨j, hj⟩ : ∃ j, c.nreg 70112 = j := ⟨_, rfl⟩
  rw [hj] at ht
  have hreg : ∀ r, r ≠ 70112 → r ≠ 70113 → r ≠ 70114 → r ≠ 70119 → r ≠ ALLOC →
      c.nreg r = c₀.nreg r := hI.regs
  have r05 : c.nreg 70105 = 1 := by rw [hreg _ (by decide) (by decide) (by decide) (by decide)
    (by decide), h05]
  have r08 : c.nreg 70108 = 0 := by rw [hreg _ (by decide) (by decide) (by decide) (by decide)
    (by decide), h08]
  have r17 : c.nreg 70117 = 4 := by rw [hreg _ (by decide) (by decide) (by decide) (by decide)
    (by decide), h17]
  have r18 : c.nreg 70118 = 2 := by rw [hreg _ (by decide) (by decide) (by decide) (by decide)
    (by decide), h18]
  have hcur : c.nreg 70113 = RB + 4 * j := by rw [hI.cur, hj]
  obtain ⟨q0, q1, q2, q3⟩ := hR j ht
  set r := R.getD j (0, 0, 0, 0) with hr
  have hmem : ∀ k, k < 4 → c.nmem (RB + 4 * j + k) = c₀.nmem (RB + 4 * j + k) :=
    fun k hk => hI.low _ (by omega)
  have hlenj : (collect (R.take j)).length ≤ j := (collect_length_le _).trans
    (by rw [List.length_take]; omega)
  have htake : R.take (j + 1) = R.take j ++ [r] := by
    rw [hr, getD_lt ht]; exact List.take_succ_eq_append_getElem ht
  -- the flag
  have e₁ := Exec.loadN (P := P) hI.wb 70114 70113
  set c₁ : Config := { c with nreg := upd c.nreg 70114 (c.nmem (c.nreg 70113)) } with hc₁
  have v14 : c₁.nreg 70114 = r.1 := by
    rw [hc₁]; simp only [upd_same]; rw [hcur]
    have := hmem 0 (by omega); simp only [add_zero] at this; rw [this]; exact q0
  have q₁ : ∀ x, x ≠ 70114 → c₁.nreg x = c.nreg x := fun x hx => by
    rw [hc₁]; simp [upd_other _ _ _ hx]
  have hw₁ : WordsBounded W c₁ := e₁.wb_right
  -- the copy (or not)
  obtain ⟨c₂, k₂, e₂, hk₂, a₂, m₂, l₂, q₂, rr₂, rm₂, o₂⟩ : ∃ c₂ k₂, Exec P W
      (.ifLtN 70108 70114 (.ifLtN 70114 70118 clCopy .skip) .skip) c₁ c₂ k₂ ∧ k₂ ≤ 14 ∧
      c₂.nreg ALLOC = LB + 3 * (collect (R.take (j + 1))).length ∧
      (∀ a, a < LB + 3 * (collect (R.take j)).length → c₂.nmem a = c.nmem a) ∧
      ChordListAt c₂.nmem LB (collect (R.take (j + 1))) ∧
      (∀ x, x ≠ 70114 → x ≠ 70119 → x ≠ ALLOC → c₂.nreg x = c.nreg x) ∧
      c₂.rreg = c.rreg ∧ c₂.rmem = c.rmem ∧ c₂.output = c.output := by
    have hc0 : collect (R.take (j + 1)) = collect (R.take j) ++
        (if r.1 = 1 then [r.2] else []) := by rw [htake, collect_append]
    by_cases hf : r.1 = 1
    · rw [if_pos hf] at hc0
      have hlt1 : c₁.nreg 70108 < c₁.nreg 70114 := by
        rw [v14, q₁ _ (by decide), r08, hf]; omega
      have hlt2 : c₁.nreg 70114 < c₁.nreg 70118 := by
        rw [v14, q₁ _ (by decide), r18, hf]; omega
      set a := LB + 3 * (collect (R.take j)).length
      obtain ⟨c₂, k₂, e₂, hk₂, a₂, mo, m0, m1, m2, R₂, rr₂, rm₂, o₂⟩ := clCopy_exec (P := P) c₁ hw₁
        (s := RB + 4 * j) (a := a) (by rw [q₁ _ (by decide), hcur])
        (by rw [q₁ _ (by decide), hI.alloc, hj]) (by rw [q₁ _ (by decide), r05]) (by omega)
        (by omega) (by omega)
      refine ⟨c₂, _, .ifLtN_true hlt1 (.ifLtN_true hlt2 e₂), by omega, ?_, fun x hx => ?_, ?_,
        fun x a1 a2 a3 => ?_, by rw [rr₂], by rw [rm₂], by rw [o₂]⟩
      · rw [a₂, hc0, List.length_append, List.length_singleton]; simp only [a]; ring
      · rw [mo x (Or.inl hx)]
      · rw [hc0]
        have hlist := hI.list
        rw [hj] at hlist
        have hl : ChordListAt c₂.nmem LB (collect (R.take j)) := fun i hi => by
          obtain ⟨b0, b1, b2⟩ := hlist i hi
          refine ⟨?_, ?_, ?_⟩
          · rw [mo _ (Or.inl (by omega))]; exact b0
          · rw [mo _ (Or.inl (by omega))]; exact b1
          · rw [mo _ (Or.inl (by omega))]; exact b2
        refine chordListAt_append hl ?_ ?_ ?_
        · rw [m0, show RB + 4 * j + 1 = RB + 4 * j + 1 from rfl, hmem 1 (by omega)]; exact q1
        · rw [m1, hmem 2 (by omega)]; exact q2
        · rw [m2, hmem 3 (by omega)]; exact q3
      · rw [R₂ x a1 a2 a3]
        exact q₁ x a1
    · rw [if_neg hf, List.append_nil] at hc0
      have hsk : Exec P W (.ifLtN 70108 70114 (.ifLtN 70114 70118 clCopy .skip) .skip) c₁ c₁
          (if c₁.nreg 70108 < c₁.nreg 70114 then 0 + 2 + 1 else 0 + 2) := by
        by_cases hlt1 : c₁.nreg 70108 < c₁.nreg 70114
        · rw [if_pos hlt1]
          have hlt2 : ¬ c₁.nreg 70114 < c₁.nreg 70118 := by
            rw [v14, q₁ _ (by decide), r18]
            rw [v14, q₁ _ (by decide), r08] at hlt1; omega
          exact .ifLtN_true hlt1 (.ifLtN_false hlt2 (.skip hw₁))
        · rw [if_neg hlt1]; exact .ifLtN_false hlt1 (.skip hw₁)
      refine ⟨c₁, _, hsk, by split_ifs <;> omega, ?_, fun x _ => rfl, ?_,
        fun x a1 _ _ => q₁ x a1, rfl, rfl, rfl⟩
      · rw [q₁ _ (by decide), hI.alloc, hj, hc0]
      · rw [hc0]; have := hI.list; rw [hj] at this; exact this
  have hw₂ := e₂.wb_right
  have c205 : c₂.nreg 70105 = 1 := (q₂ _ (by decide) (by decide) (by decide)).trans r05
  have c217 : c₂.nreg 70117 = 4 := (q₂ _ (by decide) (by decide) (by decide)).trans r17
  have r13 : c₂.nreg 70113 = RB + 4 * j := by
    rw [q₂ _ (by decide) (by decide) (by decide), hcur]
  have r12 : c₂.nreg 70112 = j := by rw [q₂ _ (by decide) (by decide) (by decide), hj]
  have e₃ := Exec.addN (P := P) hw₂ 70113 70113 70117 (by rw [r13, c217]; omega)
  have e₄ := Exec.addN (P := P) e₃.wb_right 70112 70112 70105 (by
    simp only [upd_other _ _ _ (show (70112 : ℕ) ≠ 70113 by decide),
      upd_other _ _ _ (show (70105 : ℕ) ≠ 70113 by decide)]
    rw [r12, c205]; omega)
  have ex : Exec P W clBody c _ ((1 + 0) + (k₂ + (1 + (1 + 0)))) :=
    .seq (.seq e₁ (.skip hw₁)) (.seq e₂ (.seq e₃ (.seq e₄ (.skip e₄.wb_right))))
  have v12 : (upd (upd c₂.nreg 70113 (c₂.nreg 70113 + c₂.nreg 70117)) 70112
      (upd c₂.nreg 70113 (c₂.nreg 70113 + c₂.nreg 70117) 70112 +
        upd c₂.nreg 70113 (c₂.nreg 70113 + c₂.nreg 70117) 70105)) 70112 = j + 1 := by
    simp only [upd_same, upd_other _ _ _ (show (70112 : ℕ) ≠ 70113 by decide),
      upd_other _ _ _ (show (70105 : ℕ) ≠ 70113 by decide)]
    rw [r12, c205]
  refine ⟨_, _, ex, ⟨e₄.wb_right, ?_, ?_, ?_, fun x a1 a2 a3 a4 a5 => ?_, fun a ha => ?_, ?_,
    by rw [rr₂, hI.rr], by rw [rm₂, hI.rm], by rw [o₂, hI.out]⟩, by omega, ?_⟩
  · simp only [Config.nreg_mk]; rw [v12]; omega
  · simp only [Config.nreg_mk]; rw [v12]
    simp only [upd_other _ _ _ (show (70113 : ℕ) ≠ 70112 by decide), upd_same]
    rw [r13, c217]; ring
  · simp only [Config.nreg_mk]; rw [v12]
    simp only [upd_other _ _ _ (show ALLOC ≠ 70112 by decide),
      upd_other _ _ _ (show ALLOC ≠ 70113 by decide)]
    exact a₂
  · simp only [upd_other _ _ _ a1, upd_other _ _ _ a2]
    rw [q₂ x a3 a4 a5, hreg x a1 a2 a3 a4 a5]
  · show c₂.nmem a = c₀.nmem a
    rw [m₂ a (by omega), hI.low a ha]
  · simp only [Config.nreg_mk, Config.nmem_mk]; rw [v12]; exact l₂
  · simp only [Config.nreg_mk]; rw [v12, hj]

/-- **The collection loop.** -/
theorem clLoop_exec {P : Polygon} {W : ℕ} {R : List (ℕ × ℕ × ℕ × ℕ)} {RB LB : ℕ} {c₀ : Config}
    (h05 : c₀.nreg 70105 = 1) (h08 : c₀.nreg 70108 = 0) (h17 : c₀.nreg 70117 = 4)
    (h18 : c₀.nreg 70118 = 2) (h11 : c₀.nreg 70111 = R.length)
    (hR : ResultListAt c₀.nmem RB R) (hRB : RB + 4 * R.length ≤ LB)
    (hW : LB + 3 * R.length + 4 ≤ W) (hWK : R.length + 1 ≤ W) :
    ∀ (n : ℕ) (c : Config), CLI W R RB LB c₀ c → c.nreg 70112 + n = R.length →
      ∃ c' k, Exec P W clLoop c c' k ∧ k ≤ 21 * n + 2 ∧ CLI W R RB LB c₀ c' ∧
        c'.nreg 70112 = R.length
  | 0, c, hI, hn => by
    have h11' : c.nreg 70111 = R.length := by
      rw [hI.regs 70111 (by decide) (by decide) (by decide) (by decide) (by decide), h11]
    exact ⟨c, 2, .whileLtN_false (by rw [h11']; omega) hI.wb, by omega, hI, by omega⟩
  | n + 1, c, hI, hn => by
    have ht : c.nreg 70112 < R.length := by omega
    obtain ⟨c', k, e, hI', hk, hc'⟩ := clBody_step (P := P) hI ht h05 h08 h17 h18 hR hRB hW hWK
    obtain ⟨c'', k₂, e₂, hk₂, hI'', hK⟩ := clLoop_exec h05 h08 h17 h18 h11 hR hRB hW hWK n c' hI'
      (by omega)
    have h11' : c.nreg 70111 = R.length := by
      rw [hI.regs 70111 (by decide) (by decide) (by decide) (by decide) (by decide), h11]
    exact ⟨c'', k + 2 + k₂, .whileLtN_true (by rw [h11']; exact ht) e e₂, by omega, hI'', hK⟩

end

end FuseAsm

end Chazelle.Core
