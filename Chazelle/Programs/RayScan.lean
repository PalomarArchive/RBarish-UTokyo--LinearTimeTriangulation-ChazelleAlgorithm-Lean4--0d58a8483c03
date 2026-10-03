module

public import Chazelle.Programs.EdgeHit

/-!
# Horizontal ray shooting by a linear scan

A structured program `rayScanStmt` that, for a query point `q = (rreg 9, rreg 10)`, scans all
edges `i = 0, …, n-1` of the input polygon, runs the hit kernel `edgeHitStmt` on each, and
records the *first* hit of the horizontal ray to the right from `q`: the smallest hit abscissa
`hitX q (vtx i) (vtx ((i+1) % n))` over all edges `i` with `HitsRight q (vtx i) (vtx ((i+1) % n))`
(half-open straddling rule, see `EdgeHit.lean`).  No simplicity assumption is made.

## Register allocation

| register  | role                                                          |
|-----------|---------------------------------------------------------------|
| `rreg 9`  | `qx` (input, unchanged)                                       |
| `rreg 10` | `qy` (input, unchanged)                                       |
| `rreg 11` | `best`, the smallest hit abscissa found so far (output)       |
| `nreg 4`  | `bestIdx`, the edge index of `best` (output)                  |
| `nreg 5`  | `found`, `1` iff some edge has been hit (output)              |
| `nreg 1`  | `i`, the loop counter                                         |
| `nreg 2`  | `n = P.n`                                                     |
| `nreg 3`  | the constant `1`                                              |
| `nreg 6`  | `j = (i + 1) % n`, the index of the second endpoint of edge `i` |
| `nreg 0`, `rreg 0 … 8` | the kernel's registers (`edgeHitStmt`)           |

Natural registers `≥ 7`, real registers `≥ 12`, both memories and the output are untouched.
`(i + 1) % n` is computed without division: `j := i + 1; if ¬ (j < n) then j := 0`.

## Costs (exact, in executed machine instructions)

* initialisation: `6`;
* one loop iteration: next index `≤ 4`, reads `6`, kernel `≤ 12`, record `≤ 8`,
  increment `1`, loop overhead `2`: `≤ 33`;
* loop exit: `2`.

Total: `≤ 33 * P.n + 8`.  The natural values manipulated are `0, 1, i ≤ n, j ≤ n, n` and the
kernel's flag, so the word bound `W` must satisfy `P.n + 1 ≤ W`.

## Main results

* `rayScan_exec`: the spec lemma (cost `≤ 33 * P.n + 8`, result, frame).
* `rayScan_runsWithin`: the compiled program with the query set from integer constants
  satisfies `RunsWithin (rayScanProgram zx zy) P (P.n + 1) (33 * P.n + 11) []`.
-/

namespace Chazelle

namespace Programs

open Machine Machine.Stmt

@[expose] public section

/-! ### Abbreviations for the edge hit predicates -/

/-- The horizontal ray to the right from `q` hits edge `i` of `P` (half-open rule). -/
def EdgeHit (P : Polygon) (q : Point) (i : ℕ) : Prop :=
  HitsRight q (P.vtx i) (P.vtx ((i + 1) % P.n))

/-- The abscissa at which the horizontal line through `q` meets the line of edge `i`. -/
noncomputable def edgeHitX (P : Polygon) (q : Point) (i : ℕ) : ℝ :=
  hitX q (P.vtx i) (P.vtx ((i + 1) % P.n))

theorem edgeHit_iff (P : Polygon) (q : Point) (i : ℕ) :
    EdgeHit P q i ↔ HitsRight q (P.vtx i) (P.vtx ((i + 1) % P.n)) := Iff.rfl

theorem edgeHitX_eq (P : Polygon) (q : Point) (i : ℕ) :
    edgeHitX P q i = hitX q (P.vtx i) (P.vtx ((i + 1) % P.n)) := rfl

/-- The successor index modulo `n`, division-free. -/
theorem succ_mod_eq_ite (i n : ℕ) (hi : i < n) :
    (i + 1) % n = if i + 1 < n then i + 1 else 0 := by
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · have : i + 1 = n := by omega
    rw [this, Nat.mod_self]

/-! ### The program -/

/-- `n := P.n; one := 1; i := 0; found := 0; bestIdx := 0; best := 0`. -/
def rayScanInit : Stmt :=
  block [.inputSize 2, .constN 3 1, .constN 1 0, .constN 5 0, .constN 4 0, .constR 11 0]

/-- `j := i + 1; if ¬ (j < n) then j := 0`. -/
def rayScanNext : Stmt :=
  .seq (.instr (.addN 6 1 3)) (.ifLtN 6 2 .skip (.instr (.constN 6 0)))

/-- Load the kernel's inputs: `r0 := qx; r1 := qy; r2 := X[i]; r3 := Y[i]; r4 := X[j]; r5 := Y[j]`. -/
def rayScanRead : Stmt :=
  block [.copyR 0 9, .copyR 1 10, .readX 2 1, .readY 3 1, .readX 4 6, .readY 5 6]

/-- `best := hitX; bestIdx := i; found := 1`. -/
def rayScanRecord : Stmt := block [.copyR 11 6, .copyN 4 1, .constN 5 1]

/-- `if found < 1 then record else if hitX < best then record`. -/
def rayScanUpdate : Stmt :=
  .ifLtN 5 3 rayScanRecord (.ifLtR 6 11 rayScanRecord .skip)

/-- `if flag < 1 then skip else update`. -/
def rayScanCheck : Stmt := .ifLtN 0 3 .skip rayScanUpdate

/-- The loop body: next index, reads, kernel, record, `i := i + 1`. -/
def rayScanBody : Stmt :=
  .seq rayScanNext (.seq rayScanRead (.seq edgeHitStmt (.seq rayScanCheck (.instr (.addN 1 1 3)))))

/-- `while i < n do body`. -/
def rayScanLoop : Stmt := .whileLtN 1 2 rayScanBody

/-- The whole program. -/
def rayScanStmt : Stmt := .seq rayScanInit rayScanLoop

/-- The compiled RAM program for an integer query point `(zx, zy)`: set the query registers,
run `rayScanStmt`, halt. -/
def rayScanProgram (zx zy : ℤ) : Program :=
  compile (.seq (block [.constR 9 zx, .constR 10 zy]) rayScanStmt) 0 ++ [.halt]

/-! ### Spec lemmas for the pieces -/

section pieces
variable {P : Polygon} {W : ℕ}

/-- Next index: cost `≤ 4`; `nreg 6` becomes `i + 1` if that is `< n`, else `0`; nothing else
changes.  Requires `i + 1 ≤ W`. -/
theorem rayScanNext_exec (c : Config) (hc : WordsBounded W c) (hW : c.nreg 1 + c.nreg 3 ≤ W) :
    ∃ c' k, Exec P W rayScanNext c c' k ∧ k ≤ 4 ∧
      c'.nreg 6 = (if c.nreg 1 + c.nreg 3 < c.nreg 2 then c.nreg 1 + c.nreg 3 else 0) ∧
      (∀ r, r ≠ 6 → c'.nreg r = c.nreg r) ∧ c'.rreg = c.rreg ∧ c'.nmem = c.nmem ∧
      c'.rmem = c.rmem ∧ c'.output = c.output := by
  unfold rayScanNext
  refine spec_seq (spec_instr (Exec.addN hc 6 1 3 hW) fun hw₁ => ?_)
  by_cases h : c.nreg 1 + c.nreg 3 < c.nreg 2
  · refine spec_ifLtN_true (by config_simp; exact h) (spec_skip hw₁ ?_)
    refine ⟨by omega, ?_, fun r hr => by simp [hr], rfl, rfl, rfl, rfl⟩
    config_simp; simp [h]
  · refine spec_ifLtN_false (by config_simp; exact h)
      (spec_instr (Exec.constN hw₁ 6 0 (Nat.zero_le _)) fun _ => ?_)
    refine ⟨by omega, ?_, fun r hr => by simp [hr], rfl, rfl, rfl, rfl⟩
    config_simp; simp [h]

/-- Record: cost `3`; `best := rreg 6`, `bestIdx := i`, `found := 1`. -/
theorem rayScanRecord_exec (c : Config) (hc : WordsBounded W c) (h1 : 1 ≤ W) :
    ∃ c' k, Exec P W rayScanRecord c c' k ∧ k ≤ 3 ∧
      c'.nreg 4 = c.nreg 1 ∧ c'.nreg 5 = 1 ∧ c'.rreg 11 = c.rreg 6 ∧
      (∀ r, r ≠ 4 → r ≠ 5 → c'.nreg r = c.nreg r) ∧ (∀ r, r ≠ 11 → c'.rreg r = c.rreg r) ∧
      c'.nmem = c.nmem ∧ c'.rmem = c.rmem ∧ c'.output = c.output := by
  unfold rayScanRecord
  exec_block
  · exact h1
  · refine ⟨by omega, by config_simp, by config_simp, by config_simp,
      fun r h4 h5 => by simp [h4, h5], fun r h => by simp [h], rfl, rfl, rfl⟩

/-- Update: cost `≤ 6`; records iff `found = 0` or `rreg 6 < best`.  Requires `nreg 3 = 1`. -/
theorem rayScanUpdate_exec (c : Config) (hc : WordsBounded W c) (h1 : 1 ≤ W)
    (h3 : c.nreg 3 = 1) :
    ∃ c' k, Exec P W rayScanUpdate c c' k ∧ k ≤ 6 ∧
      ((c.nreg 5 = 0 ∨ c.rreg 6 < c.rreg 11) →
        c'.nreg 4 = c.nreg 1 ∧ c'.nreg 5 = 1 ∧ c'.rreg 11 = c.rreg 6) ∧
      (¬ (c.nreg 5 = 0 ∨ c.rreg 6 < c.rreg 11) →
        c'.nreg 4 = c.nreg 4 ∧ c'.nreg 5 = c.nreg 5 ∧ c'.rreg 11 = c.rreg 11) ∧
      (∀ r, r ≠ 4 → r ≠ 5 → c'.nreg r = c.nreg r) ∧ (∀ r, r ≠ 11 → c'.rreg r = c.rreg r) ∧
      c'.nmem = c.nmem ∧ c'.rmem = c.rmem ∧ c'.output = c.output := by
  unfold rayScanUpdate
  by_cases h5 : c.nreg 5 < c.nreg 3
  · refine spec_ifLtN_true h5 (spec_use (rayScanRecord_exec c hc h1) ?_)
    intro c' k hk _ ⟨h4', h5', h11', hfn, hfr, hnm, hrm, hout⟩
    have h50 : c.nreg 5 = 0 := by omega
    exact ⟨by omega, fun _ => ⟨h4', h5', h11'⟩, fun h => absurd (Or.inl h50) h, hfn, hfr, hnm,
      hrm, hout⟩
  · refine spec_ifLtN_false h5 ?_
    have h50 : c.nreg 5 ≠ 0 := by omega
    by_cases h6 : c.rreg 6 < c.rreg 11
    · refine spec_ifLtR_true h6 (spec_use (rayScanRecord_exec c hc h1) ?_)
      intro c' k hk _ ⟨h4', h5', h11', hfn, hfr, hnm, hrm, hout⟩
      exact ⟨by omega, fun _ => ⟨h4', h5', h11'⟩, fun h => absurd (Or.inr h6) h, hfn, hfr, hnm,
        hrm, hout⟩
    · refine spec_ifLtR_false h6 (spec_skip hc ?_)
      refine ⟨by omega, fun h => absurd h ?_, fun _ => ⟨rfl, rfl, rfl⟩, fun _ _ _ => rfl,
        fun _ _ => rfl, rfl, rfl, rfl⟩
      rintro (h | h)
      · exact h50 h
      · exact h6 h

/-- Check and update: cost `≤ 8`; records iff the kernel's flag is set and (`found = 0` or
`rreg 6 < best`).  Requires `nreg 3 = 1`. -/
theorem rayScanCheck_exec (c : Config) (hc : WordsBounded W c) (h1 : 1 ≤ W)
    (h3 : c.nreg 3 = 1) :
    ∃ c' k, Exec P W rayScanCheck c c' k ∧ k ≤ 8 ∧
      ((c.nreg 0 ≠ 0 ∧ (c.nreg 5 = 0 ∨ c.rreg 6 < c.rreg 11)) →
        c'.nreg 4 = c.nreg 1 ∧ c'.nreg 5 = 1 ∧ c'.rreg 11 = c.rreg 6) ∧
      (¬ (c.nreg 0 ≠ 0 ∧ (c.nreg 5 = 0 ∨ c.rreg 6 < c.rreg 11)) →
        c'.nreg 4 = c.nreg 4 ∧ c'.nreg 5 = c.nreg 5 ∧ c'.rreg 11 = c.rreg 11) ∧
      (∀ r, r ≠ 4 → r ≠ 5 → c'.nreg r = c.nreg r) ∧ (∀ r, r ≠ 11 → c'.rreg r = c.rreg r) ∧
      c'.nmem = c.nmem ∧ c'.rmem = c.rmem ∧ c'.output = c.output := by
  unfold rayScanCheck
  by_cases h0 : c.nreg 0 < c.nreg 3
  · refine spec_ifLtN_true h0 (spec_skip hc ?_)
    have h00 : c.nreg 0 = 0 := by omega
    exact ⟨by omega, fun h => absurd h00 h.1, fun _ => ⟨rfl, rfl, rfl⟩, fun _ _ _ => rfl,
      fun _ _ => rfl, rfl, rfl, rfl⟩
  · refine spec_ifLtN_false h0 (spec_use (rayScanUpdate_exec c hc h1 h3) ?_)
    intro c' k hk _ ⟨hrec, hnrec, hfn, hfr, hnm, hrm, hout⟩
    have h00 : c.nreg 0 ≠ 0 := by omega
    exact ⟨by omega, fun h => hrec h.2, fun h => hnrec fun h' => h ⟨h00, h'⟩, hfn, hfr, hnm, hrm,
      hout⟩

/-- **The loop body.**  Cost `≤ 31`; `i` is incremented; with `q = (rreg 9, rreg 10)` and
`i = nreg 1`, if edge `i` is hit and (`found = 0` or its hit abscissa is `< best`) then
`bestIdx := i`, `found := 1`, `best := edgeHitX P q i`, otherwise these three are unchanged.
Natural registers `∉ {0, 1, 4, 5, 6}`, real registers `≥ 9` other than `11`, both memories and
the output are unchanged.  Requires `nreg 2 = P.n`, `nreg 3 = 1`, `i < P.n`, `i + 1 ≤ W`,
`1 ≤ W`. -/
theorem rayScanBody_exec (c : Config) (hc : WordsBounded W c) (h1 : 1 ≤ W)
    (hn2 : c.nreg 2 = P.n) (h3 : c.nreg 3 = 1) (hi : c.nreg 1 < P.n) (hW : c.nreg 1 + 1 ≤ W) :
    ∃ c' k, Exec P W rayScanBody c c' k ∧ k ≤ 31 ∧
      c'.nreg 1 = c.nreg 1 + 1 ∧
      ((EdgeHit P (c.rreg 9, c.rreg 10) (c.nreg 1) ∧
          (c.nreg 5 = 0 ∨ edgeHitX P (c.rreg 9, c.rreg 10) (c.nreg 1) < c.rreg 11)) →
        c'.nreg 4 = c.nreg 1 ∧ c'.nreg 5 = 1 ∧
          c'.rreg 11 = edgeHitX P (c.rreg 9, c.rreg 10) (c.nreg 1)) ∧
      (¬ (EdgeHit P (c.rreg 9, c.rreg 10) (c.nreg 1) ∧
          (c.nreg 5 = 0 ∨ edgeHitX P (c.rreg 9, c.rreg 10) (c.nreg 1) < c.rreg 11)) →
        c'.nreg 4 = c.nreg 4 ∧ c'.nreg 5 = c.nreg 5 ∧ c'.rreg 11 = c.rreg 11) ∧
      (∀ r, r ≠ 0 → r ≠ 1 → r ≠ 4 → r ≠ 5 → r ≠ 6 → c'.nreg r = c.nreg r) ∧
      (∀ r, 9 ≤ r → r ≠ 11 → c'.rreg r = c.rreg r) ∧
      c'.nmem = c.nmem ∧ c'.rmem = c.rmem ∧ c'.output = c.output := by
  unfold rayScanBody
  -- next index
  refine spec_seq (spec_use (rayScanNext_exec c hc (by omega)) ?_)
  intro c₁ k₁ hk₁ hw₁ ⟨h6, hfn₁, hfr₁, hnm₁, hrm₁, hout₁⟩
  have hn1 : c₁.nreg 1 = c.nreg 1 := hfn₁ 1 (by omega)
  have hn3 : c₁.nreg 3 = 1 := by rw [hfn₁ 3 (by omega), h3]
  have h6' : c₁.nreg 6 = (c.nreg 1 + 1) % P.n := by
    rw [h6, h3, hn2, succ_mod_eq_ite _ _ hi]
  -- reads
  refine spec_seq ?_
  unfold rayScanRead
  exec_block
  -- kernel
  refine spec_seq (spec_use (edgeHit_exec _ ‹_› h1) ?_)
  intro c₂ k₂ hk₂ hw₂ ⟨hflag, hflag01, hx6, hfn₂, hfr₂, hnm₂, hrm₂, hout₂⟩
  config_simp at hflag
  config_simp at hx6
  config_simp at hfn₂
  config_simp at hfr₂
  config_simp at hnm₂
  config_simp at hrm₂
  config_simp at hout₂
  simp only [Prod.mk.eta] at hflag hx6
  rw [hfr₁, hn1, h6'] at hflag hx6
  have e1 : c₂.nreg 1 = c.nreg 1 := by rw [hfn₂ 1 (by omega), hn1]
  have e3 : c₂.nreg 3 = 1 := by rw [hfn₂ 3 (by omega), hn3]
  have e4 : c₂.nreg 4 = c.nreg 4 := by rw [hfn₂ 4 (by omega), hfn₁ 4 (by omega)]
  have e5 : c₂.nreg 5 = c.nreg 5 := by rw [hfn₂ 5 (by omega), hfn₁ 5 (by omega)]
  have e11 : c₂.rreg 11 = c.rreg 11 := by
    rw [hfr₂ 11 (by omega) (by omega) (by omega), hfr₁]; simp
  have efr : ∀ r, 9 ≤ r → r ≠ 11 → c₂.rreg r = c.rreg r := by
    intro r hr _
    rw [hfr₂ r (by omega) (by omega) (by omega), hfr₁]
    simp [show r ≠ 0 by omega, show r ≠ 1 by omega, show r ≠ 2 by omega,
      show r ≠ 3 by omega, show r ≠ 4 by omega, show r ≠ 5 by omega]
  have efn : ∀ r, r ≠ 0 → r ≠ 6 → c₂.nreg r = c.nreg r := fun r h0 h6 => by
    rw [hfn₂ r h0, hfn₁ r h6]
  -- check / record
  refine spec_seq (spec_use (rayScanCheck_exec c₂ hw₂ h1 e3) ?_)
  intro c₃ k₃ hk₃ hw₃ ⟨hrec, hnrec, hfn₃, hfr₃, hnm₃, hrm₃, hout₃⟩
  have f1 : c₃.nreg 1 = c.nreg 1 := by rw [hfn₃ 1 (by omega) (by omega), e1]
  have f3 : c₃.nreg 3 = 1 := by rw [hfn₃ 3 (by omega) (by omega), e3]
  -- increment
  refine spec_instr (Exec.addN hw₃ 1 1 3 (by rw [f1, f3]; exact hW)) fun _ => ?_
  refine ⟨by omega, by config_simp; rw [f1, f3], ?_, ?_, ?_, ?_, hnm₃.trans (hnm₂.trans hnm₁),
    hrm₃.trans (hrm₂.trans hrm₁), hout₃.trans (hout₂.trans hout₁)⟩
  · rintro ⟨he, hor⟩
    have hflag1 : c₂.nreg 0 ≠ 0 := by rw [hflag.mpr he]; exact one_ne_zero
    obtain ⟨r4, r5, r11⟩ := hrec ⟨hflag1, by rw [e5, hx6 he.1, e11]; exact hor⟩
    refine ⟨?_, ?_, ?_⟩
    · config_simp; rw [r4, e1]
    · config_simp; exact r5
    · config_simp; rw [r11, hx6 he.1, edgeHitX_eq]
  · intro hne
    have hcond : ¬ (c₂.nreg 0 ≠ 0 ∧ (c₂.nreg 5 = 0 ∨ c₂.rreg 6 < c₂.rreg 11)) := by
      rintro ⟨hf, hor⟩
      have hf1 : c₂.nreg 0 = 1 := by
        rcases hflag01 with h | h
        · exact absurd h hf
        · exact h
      have he : EdgeHit P (c.rreg 9, c.rreg 10) (c.nreg 1) := hflag.mp hf1
      apply hne
      refine ⟨he, ?_⟩
      rw [e5, hx6 he.1, e11] at hor
      exact hor
    obtain ⟨r4, r5, r11⟩ := hnrec hcond
    refine ⟨?_, ?_, ?_⟩
    · config_simp; rw [r4, e4]
    · config_simp; rw [r5, e5]
    · config_simp; rw [r11, e11]
  · intro r h0 h1' h4 h5 h6
    config_simp
    rw [Machine.upd_other _ _ _ h1', hfn₃ r h4 h5, efn r h0 h6]
  · intro r hr h11
    config_simp
    rw [hfr₃ r h11, efr r hr h11]

/-- The loop invariant, relative to the configuration `c₀` before the program: word bound,
`nreg 2 = n`, `nreg 3 = 1`, `i ≤ n`, the query registers unchanged, `found ∈ {0, 1}`,
`found = 1` iff some edge `< i` is hit, and in that case `bestIdx < i` is a hit edge whose hit
abscissa `best` is minimal among the hit edges `< i`; and the frame. -/
def RayScanInv (P : Polygon) (W : ℕ) (c₀ c : Config) : Prop :=
  WordsBounded W c ∧ c.nreg 2 = P.n ∧ c.nreg 3 = 1 ∧ c.nreg 1 ≤ P.n ∧
    c.rreg 9 = c₀.rreg 9 ∧ c.rreg 10 = c₀.rreg 10 ∧
    (c.nreg 5 = 0 ∨ c.nreg 5 = 1) ∧
    (c.nreg 5 = 1 ↔ ∃ i, i < c.nreg 1 ∧ EdgeHit P (c₀.rreg 9, c₀.rreg 10) i) ∧
    (c.nreg 5 = 1 → c.nreg 4 < c.nreg 1 ∧ EdgeHit P (c₀.rreg 9, c₀.rreg 10) (c.nreg 4) ∧
      c.rreg 11 = edgeHitX P (c₀.rreg 9, c₀.rreg 10) (c.nreg 4) ∧
      ∀ i, i < c.nreg 1 → EdgeHit P (c₀.rreg 9, c₀.rreg 10) i →
        c.rreg 11 ≤ edgeHitX P (c₀.rreg 9, c₀.rreg 10) i) ∧
    (∀ r, 7 ≤ r → c.nreg r = c₀.nreg r) ∧ (∀ r, 12 ≤ r → c.rreg r = c₀.rreg r) ∧
    c.nmem = c₀.nmem ∧ c.rmem = c₀.rmem ∧ c.output = c₀.output

/-- One iteration preserves the invariant, costs `≤ 31`, and decreases `n - i`. -/
theorem rayScanBody_inv (hn : P.n + 1 ≤ W) (c₀ c : Config) (hI : RayScanInv P W c₀ c)
    (ht : c.nreg 1 < c.nreg 2) :
    ∃ c' k, Exec P W rayScanBody c c' k ∧ RayScanInv P W c₀ c' ∧ k ≤ 31 ∧
      P.n - c'.nreg 1 < P.n - c.nreg 1 := by
  obtain ⟨hw, hn2, h3, hin, h9, h10, h01, hiff, hfound, hfn, hfr, hnm, hrm, hout⟩ := hI
  rw [hn2] at ht
  obtain ⟨c', k, ex, hk, hi', hrec, hnrec, hfn', hfr', hnm', hrm', hout'⟩ :=
    rayScanBody_exec (P := P) c hw (by omega) hn2 h3 ht (by omega)
  rw [h9, h10] at hrec hnrec
  refine ⟨c', k, ex, ?_, hk, by omega⟩
  have h9' : c'.rreg 9 = c₀.rreg 9 := by rw [hfr' 9 (by omega) (by omega), h9]
  have h10' : c'.rreg 10 = c₀.rreg 10 := by rw [hfr' 10 (by omega) (by omega), h10]
  refine ⟨ex.wb_right, by rw [hfn' 2 (by omega) (by omega) (by omega) (by omega) (by omega), hn2],
    by rw [hfn' 3 (by omega) (by omega) (by omega) (by omega) (by omega), h3], by omega, h9', h10',
    ?_, ?_, ?_,
    fun r hr => by
      rw [hfn' r (by omega) (by omega) (by omega) (by omega) (by omega), hfn r hr],
    fun r hr => by rw [hfr' r (by omega) (by omega), hfr r hr],
    hnm'.trans hnm, hrm'.trans hrm, hout'.trans hout⟩
  · by_cases hc : EdgeHit P (c₀.rreg 9, c₀.rreg 10) (c.nreg 1) ∧
        (c.nreg 5 = 0 ∨ edgeHitX P (c₀.rreg 9, c₀.rreg 10) (c.nreg 1) < c.rreg 11)
    · exact Or.inr (hrec hc).2.1
    · rw [(hnrec hc).2.1]; exact h01
  · by_cases hc : EdgeHit P (c₀.rreg 9, c₀.rreg 10) (c.nreg 1) ∧
        (c.nreg 5 = 0 ∨ edgeHitX P (c₀.rreg 9, c₀.rreg 10) (c.nreg 1) < c.rreg 11)
    · obtain ⟨-, r5, -⟩ := hrec hc
      rw [r5, hi']
      exact ⟨fun _ => ⟨c.nreg 1, by omega, hc.1⟩, fun _ => rfl⟩
    · obtain ⟨-, r5, -⟩ := hnrec hc
      rw [r5, hi']
      constructor
      · intro h5
        obtain ⟨i, hi, he⟩ := hiff.mp h5
        exact ⟨i, by omega, he⟩
      · rintro ⟨i, hi, he⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
        · exact hiff.mpr ⟨i, hi, he⟩
        · -- edge `i` is hit but was not recorded: `found = 1` already
          rcases h01 with h50 | h51
          · exact absurd ⟨he, Or.inl h50⟩ hc
          · exact h51
  · by_cases hc : EdgeHit P (c₀.rreg 9, c₀.rreg 10) (c.nreg 1) ∧
        (c.nreg 5 = 0 ∨ edgeHitX P (c₀.rreg 9, c₀.rreg 10) (c.nreg 1) < c.rreg 11)
    · obtain ⟨r4, r5, r11⟩ := hrec hc
      intro _
      rw [r4, r11, hi']
      refine ⟨by omega, hc.1, rfl, ?_⟩
      intro i hi he
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
      · rcases h01 with h50 | h51
        · exact absurd (hiff.mpr ⟨i, hi, he⟩) (by omega)
        · rcases hc.2 with h50 | hlt
          · omega
          · exact hlt.le.trans ((hfound h51).2.2.2 i hi he)
      · exact le_rfl
    · obtain ⟨r4, r5, r11⟩ := hnrec hc
      intro h5
      rw [r5] at h5
      rw [r4, r11, hi']
      obtain ⟨hlt, he4, hx4, hmin⟩ := hfound h5
      refine ⟨by omega, he4, hx4, ?_⟩
      intro i hi he
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
      · exact hmin i hi he
      · by_contra hlt'
        exact hc ⟨he, Or.inr (not_le.1 hlt')⟩

end pieces

/-! ### The main theorem -/

/-- **Spec lemma for `rayScanStmt`.**  From any word-bounded configuration with
`P.n + 1 ≤ W`, with the query point `q = (rreg 9, rreg 10)`, the program executes with cost
`≤ 33 * P.n + 8` and ends with: `nreg 5 ∈ {0, 1}`; `nreg 5 = 1` iff the horizontal ray to the
right from `q` hits some edge `i < P.n` (half-open rule `HitsRight`); and when `nreg 5 = 1`,
`nreg 4 < P.n` is a hit edge whose hit abscissa `rreg 11 = hitX q (vtx (nreg 4)) (vtx ((nreg 4 + 1) % n))`
is minimal among all hit edges.  Also `nreg 2 = P.n`, `nreg 3 = 1`; the query registers
`rreg 9, 10`, natural registers `≥ 7`, real registers `≥ 12`, both memories and the output are
unchanged. -/
theorem rayScan_exec (P : Polygon) (W : ℕ) (hn : P.n + 1 ≤ W) (c : Config)
    (hc : WordsBounded W c) :
    ∃ c' k, Exec P W rayScanStmt c c' k ∧ k ≤ 33 * P.n + 8 ∧
      (c'.nreg 5 = 0 ∨ c'.nreg 5 = 1) ∧
      (c'.nreg 5 = 1 ↔ ∃ i, i < P.n ∧
        HitsRight (c.rreg 9, c.rreg 10) (P.vtx i) (P.vtx ((i + 1) % P.n))) ∧
      (c'.nreg 5 = 1 → c'.nreg 4 < P.n ∧
        HitsRight (c.rreg 9, c.rreg 10) (P.vtx (c'.nreg 4)) (P.vtx ((c'.nreg 4 + 1) % P.n)) ∧
        c'.rreg 11 = hitX (c.rreg 9, c.rreg 10) (P.vtx (c'.nreg 4)) (P.vtx ((c'.nreg 4 + 1) % P.n)) ∧
        ∀ i, i < P.n → HitsRight (c.rreg 9, c.rreg 10) (P.vtx i) (P.vtx ((i + 1) % P.n)) →
          c'.rreg 11 ≤ hitX (c.rreg 9, c.rreg 10) (P.vtx i) (P.vtx ((i + 1) % P.n))) ∧
      c'.nreg 1 = P.n ∧ c'.nreg 2 = P.n ∧ c'.nreg 3 = 1 ∧
      c'.rreg 9 = c.rreg 9 ∧ c'.rreg 10 = c.rreg 10 ∧
      (∀ r, 7 ≤ r → c'.nreg r = c.nreg r) ∧ (∀ r, 12 ≤ r → c'.rreg r = c.rreg r) ∧
      c'.nmem = c.nmem ∧ c'.rmem = c.rmem ∧ c'.output = c.output := by
  unfold rayScanStmt rayScanInit rayScanLoop
  refine spec_seq ?_
  exec_block
  · -- `inputSize 2`: `P.n ≤ W`
    omega
  · -- `constN 3 1`: `1 ≤ W`
    omega
  · -- `constN 1 0`
    omega
  · -- `constN 5 0`
    omega
  · -- `constN 4 0`
    omega
  -- the loop, from the explicit configuration after initialisation
  refine spec_imp (Exec.whileLtN_bounded (RayScanInv P W c) (fun d => P.n - d.nreg 1) 31
    (fun _ h => h.1) (fun d hI ht => rayScanBody_inv (P := P) (W := W) hn c d hI ht) ?_) ?_
  · -- the invariant holds at entry (`i = 0`, `found = 0`)
    refine ⟨‹_›, rfl, rfl, Nat.zero_le _, rfl, rfl, Or.inl rfl, ?_, ?_, fun r hr => ?_,
      fun r hr => ?_, rfl, rfl, rfl⟩
    · config_simp
      exact ⟨fun h => by simp at h, fun ⟨i, hi, _⟩ => by omega⟩
    · config_simp
      intro h; simp at h
    · simp [show r ≠ 2 by omega, show r ≠ 3 by omega, show r ≠ 1 by omega,
        show r ≠ 5 by omega, show r ≠ 4 by omega]
    · simp [show r ≠ 11 by omega]
  · rintro c' k ⟨⟨hw, hn2, h3, hin, h9, h10, h01, hiff, hfound, hfn, hfr, hnm, hrm, hout⟩,
      hexit, hk⟩
    config_simp at hk
    rw [hn2] at hexit
    have hi : c'.nreg 1 = P.n := by omega
    rw [hi] at hiff hfound
    refine ⟨by omega, h01, hiff, fun h5 => hfound h5, hi, hn2, h3, h9, h10, hfn, hfr, hnm,
      hrm, hout⟩

/-- **End to end.**  For every integer query point `(zx, zy)`, the compiled program
`rayScanProgram zx zy` halts on every input polygon within `33 * P.n + 11` steps with words
bounded by `P.n + 1` and empty output. -/
theorem rayScan_runsWithin (P : Polygon) (zx zy : ℤ) :
    RunsWithin (rayScanProgram zx zy) P (P.n + 1) (33 * P.n + 11) [] := by
  have hw : WordsBounded (P.n + 1) initConfig := wordsBounded_initConfig _
  have hex : ∃ c' k, Exec P (P.n + 1) (.seq (block [.constR 9 zx, .constR 10 zy]) rayScanStmt)
      initConfig c' k ∧ k ≤ 33 * P.n + 10 ∧ c'.output = [] := by
    refine spec_seq ?_
    exec_block
    refine spec_use (rayScan_exec P (P.n + 1) (by omega) _ ‹_›) ?_
    intro c' k hk _ hp
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hout⟩ := hp
    exact ⟨by omega, hout.trans rfl⟩
  obtain ⟨c', k, ex, hk, hout⟩ := hex
  have h := runsWithin_of_exec_output ex hout
  exact Machine.RunsWithin.mono_steps h (by omega)

end

end Programs

end Chazelle
