module

public import Chazelle.Mountain.BaseSign
public import Chazelle.EarClip.RamDet

/-!
# The monotone-mountain stack walk on the RAM, part 1: the program and the pop loop

This file writes the linear-time triangulation of a monotone mountain (`Chazelle.Mountain.walk`,
`Chazelle.Mountain.popLoop`) as a structured RAM program and verifies its pop loop.

## Register and memory layout

* natural memory `nmem 0 … nmem (top - 1)`: the stack of vertex indices, bottom first;
* natural registers: `nreg 1 = top` (the stack height), `nreg 2 = k` (the current vertex),
  `nreg 3 = n`, `nreg 4 = 1`, `nreg 5 = c` (top entry), `nreg 6 = b` (second entry),
  `nreg 7 = 2`, `nreg 8` the flag of the pop loop, `nreg 9 = 0`, `nreg 10` scratch (addresses);
* real registers: `rreg 1, 2` the coordinates of `vtx b`, `rreg 3, 4` of `vtx c`, `rreg 5, 6`
  of `vtx k`; `rreg 7` the determinant (`rreg 8, 9` scratch of `detInto`); `rreg 10 = σ`;
  `rreg 11 = σ * det`; `rreg 12 = 0`.

## The program

```
init:  n; 1; 2; 0; nmem 0 := 0; nmem 1 := 1; top := 2; k := 2        -- initBlock
       read v_{n-1}, v_0, v_1; D₀ := det; σ := if 0 < D₀ then 1 else -1  -- signStmt
while k < n:                                                           -- outerLoop
  flag := 1
  while 0 < flag:                                                      -- innerLoop
    if top < 2 then flag := 0
    else c := nmem (top-1); b := nmem (top-2); read b c k; D := det; t := σ * D   -- testStmt
         if 0 < t then (emit (b, c, k); top := top - 1) else flag := 0
  nmem top := k; top := top + 1; k := k + 1                            -- pushStmt
```

## Relation to the abstract algorithm

`stackOf c = stk c.nmem (c.nreg 1)` is the stack (top first) held by a configuration.
The pop loop's invariant `InnerInv` says: while the flag is `1`, the output followed by the
triangles still to be emitted by `popLoop P σ k (stackOf c)` is the final output `oF`, and that
call ends with the final stack `sF`; once the flag is `0`, the output is `oF` and the stack
is `sF`.  One iteration mirrors one unfolding of `popLoop_cons_cons`.

## Main results

* `testStmt_exec`: the corner test, cost `≤ 18`.
* `innerBody_inv`: one iteration of the pop loop preserves `InnerInv` and decreases the
  potential `innerPot` by at least its cost plus `2`.
* `innerLoop_exec`: the pop loop at vertex `k` from the stack `s` emits
  `(popLoop P σ k s).1`, leaves the stack `(popLoop P σ k s).2.1`, and costs
  `≤ 25 * ((popLoop P σ k s).1.length + 1) + 2`.
-/

namespace Chazelle.Mountain

open Machine Machine.Stmt Programs
open Chazelle.EarClip (detInto detInto_exec)

@[expose] public section

/-! ### The stack in natural memory -/

/-- The stack held in natural memory: `stk f t = [f (t - 1), …, f 1, f 0]` (top first). -/
def stk (f : ℕ → ℕ) : ℕ → List ℕ
  | 0 => []
  | t + 1 => f t :: stk f t

/-- The empty stack. -/
@[simp] theorem stk_zero (f : ℕ → ℕ) : stk f 0 = [] := rfl

/-- Unfolding the stack by one entry: the top is `f t`. -/
@[simp] theorem stk_succ (f : ℕ → ℕ) (t : ℕ) : stk f (t + 1) = f t :: stk f t := rfl

/-- The stack `stk f t` has `t` entries. -/
@[simp] theorem length_stk (f : ℕ → ℕ) (t : ℕ) : (stk f t).length = t := by
  induction t with
  | zero => rfl
  | succ t ih => simp [ih]

/-- The stack `stk f t` only depends on the entries of `f` below `t`. -/
theorem stk_congr {f g : ℕ → ℕ} {t : ℕ} (h : ∀ i, i < t → f i = g i) : stk f t = stk g t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [stk_succ, stk_succ, h t (by omega), ih (fun i hi => h i (by omega))]

/-- Writing at address `t` does not change the stack `stk f t`. -/
theorem stk_upd (f : ℕ → ℕ) (t v : ℕ) : stk (upd f t v) t = stk f t :=
  stk_congr (fun i hi => Machine.upd_other _ _ _ (by omega))

/-- **Push**: writing `v` at address `t` and taking `t + 1` entries pushes `v`. -/
theorem stk_push (f : ℕ → ℕ) (t v : ℕ) : stk (upd f t v) (t + 1) = v :: stk f t := by
  rw [stk_succ, Machine.upd_same, stk_upd]

/-- A stack with at least two entries: its top two entries are `f (t - 1)` and `f (t - 2)`. -/
theorem stk_two {f : ℕ → ℕ} {t : ℕ} (ht : 2 ≤ t) :
    stk f t = f (t - 1) :: f (t - 2) :: stk f (t - 2) := by
  obtain ⟨u, rfl⟩ : ∃ u, t = u + 2 := ⟨t - 2, by omega⟩
  simp

/-- **Pop**: dropping the top entry. -/
theorem stk_pop {f : ℕ → ℕ} {t : ℕ} (ht : 1 ≤ t) : stk f t = f (t - 1) :: stk f (t - 1) := by
  obtain ⟨u, rfl⟩ : ∃ u, t = u + 1 := ⟨t - 1, by omega⟩
  simp

/-- The stack of a configuration: `nmem (top - 1), …, nmem 0` with `top = nreg 1`
(top first). -/
def stackOf (c : Config) : List ℕ := stk c.nmem (c.nreg 1)

/-! ### The program -/

/-- The corner test, reading: `nreg 10 := top - 1; c := nmem (nreg 10); nreg 10 := top - 2;
b := nmem (nreg 10)`, then the coordinates of `vtx b`, `vtx c`, `vtx k` into
`rreg 1 … rreg 6`.  Exactly `10` instructions. -/
def readStmt : Stmt :=
  block [.subN 10 1 4, .loadN 5 10, .subN 10 1 7, .loadN 6 10, .readX 1 6, .readY 2 6,
    .readX 3 5, .readY 4 5, .readX 5 2, .readY 6 2]

/-- The corner test: `readStmt`, `rreg 7 := det (vtx b) (vtx c) (vtx k)`,
`rreg 11 := rreg 10 * rreg 7`.  Exactly `18` instructions. -/
def testStmt : Stmt :=
  .seq readStmt (.seq (detInto 7 8 9 1 2 3 4 5 6) (.instr (.mulR 11 10 7)))

/-- A pop: `emit (b, c, k); top := top - 1`. -/
def popStmt : Stmt := block [.emit 6 5 2, .subN 1 1 4]

/-- The body of the pop loop: `if top < 2 then flag := 0 else (test; if 0 < σ * D then pop
else flag := 0)`. -/
def innerBody : Stmt :=
  .ifLtN 1 7 (.instr (.constN 8 0))
    (.seq testStmt (.ifLtR 12 11 popStmt (.instr (.constN 8 0))))

/-- **The pop loop**: `while 0 < flag do innerBody`. -/
def innerLoop : Stmt := .whileLtN 9 8 innerBody

/-- The push: `nmem top := k; top := top + 1; k := k + 1`. -/
def pushStmt : Stmt := block [.storeN 1 2, .addN 1 1 4, .addN 2 2 4]

/-- The body of the walk: `flag := 1; innerLoop; pushStmt`. -/
def outerBody : Stmt := .seq (.instr (.constN 8 1)) (.seq innerLoop pushStmt)

/-- **The walk**: `while k < n do outerBody`. -/
def outerLoop : Stmt := .whileLtN 2 3 outerBody

/-- The initialisation: the constants, the stack `[1, 0]` (`nmem 0 := 0`, `nmem 1 := 1`,
`top := 2`), `k := 2`, and the coordinates of `v_{n-1}, v_0, v_1` into `rreg 1 … rreg 6`,
`rreg 12 := 0`.  Exactly `16` instructions. -/
def initBlock : Stmt :=
  block [.inputSize 3, .constN 4 1, .constN 7 2, .constN 9 0, .storeN 9 9, .storeN 4 4,
    .copyN 1 7, .copyN 2 7, .subN 10 3 4, .readX 1 10, .readY 2 10, .readX 3 9, .readY 4 9,
    .readX 5 4, .readY 6 4, .constR 12 0]

/-- The sign: `rreg 7 := D₀ = det v_{n-1} v_0 v_1; rreg 10 := if 0 < D₀ then 1 else -1`. -/
def signStmt : Stmt :=
  .seq (detInto 7 8 9 1 2 3 4 5 6) (.ifLtR 12 7 (.instr (.constR 10 1)) (.instr (.constR 10 (-1))))

/-- **The monotone-mountain triangulator.** -/
def mountainStmt : Stmt := .seq initBlock (.seq signStmt outerLoop)

/-! ### The constants -/

/-- The constant registers: `nreg 3 = n`, `nreg 4 = 1`, `nreg 7 = 2`, `nreg 9 = 0`,
`rreg 10 = σ`, `rreg 12 = 0`. -/
def MConsts (P : Polygon) (σ : ℝ) (c : Config) : Prop :=
  c.nreg 3 = P.n ∧ c.nreg 4 = 1 ∧ c.nreg 7 = 2 ∧ c.nreg 9 = 0 ∧ c.rreg 10 = σ ∧ c.rreg 12 = 0

/-! ### The corner test -/

section specs
variable {P : Polygon} {W : ℕ}

set_option linter.unusedSimpArgs false in
/-- **Spec lemma for `testStmt`.**  With `nreg 4 = 1` and `nreg 7 = 2`: cost `≤ 18`;
`nreg 5 = nmem (top - 1)` (the top entry `c`), `nreg 6 = nmem (top - 2)` (the entry `b` below),
`rreg 11 = rreg 10 * det (vtx b) (vtx c) (vtx k)`; natural registers other than `5, 6, 10`,
`rreg 10`, `rreg 12`, the natural memory and the output are unchanged. -/
theorem testStmt_exec (c : Config) (hc : WordsBounded W c) (h4 : c.nreg 4 = 1)
    (h7 : c.nreg 7 = 2) :
    ∃ c' k, Exec P W testStmt c c' k ∧ k ≤ 18 ∧
      c'.nreg 5 = c.nmem (c.nreg 1 - 1) ∧ c'.nreg 6 = c.nmem (c.nreg 1 - 2) ∧
      c'.rreg 11 = c.rreg 10 * det (P.vtx (c.nmem (c.nreg 1 - 2)))
        (P.vtx (c.nmem (c.nreg 1 - 1))) (P.vtx (c.nreg 2)) ∧
      (∀ r, r ≠ 5 → r ≠ 6 → r ≠ 10 → c'.nreg r = c.nreg r) ∧
      c'.rreg 10 = c.rreg 10 ∧ c'.rreg 12 = c.rreg 12 ∧
      c'.nmem = c.nmem ∧ c'.output = c.output := by
  unfold testStmt readStmt
  refine spec_seq ?_
  exec_block
  refine spec_seq (spec_use (detInto_exec (P := P) 7 8 9 1 2 3 4 5 6 (by decide) (by decide)
    (by decide) (fun r hr => by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
    _ ‹_›) ?_)
  rintro c₁ k₁ hk₁ hw₁ ⟨hdet, hfr, hn, hnm, -, hout⟩
  refine spec_instr (Exec.mulR hw₁ 11 10 7) fun hw₂ => ?_
  config_simp at hdet
  have e10 : c₁.rreg 10 = c.rreg 10 := by
    rw [hfr 10 (by decide) (by decide) (by decide)]; config_simp
  have e12 : c₁.rreg 12 = c.rreg 12 := by
    rw [hfr 12 (by decide) (by decide) (by decide)]; config_simp
  refine ⟨by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · config_simp; rw [hn]; config_simp; rw [h4]
  · config_simp; rw [hn]; config_simp; rw [h7]
  · config_simp; rw [hdet, e10, h4, h7]
  · intro r h5 h6 h10
    config_simp; rw [hn]; simp [h5, h6, h10]
  · config_simp; exact e10
  · config_simp; exact e12
  · config_simp; rw [hnm]
  · config_simp; rw [hout]

/-! ### The pop loop -/

/-- The potential of the pop loop at vertex `k`: `0` once the flag is `0`, otherwise
`25 * (p + 1)` with `p` the number of pops still to come. -/
noncomputable def innerPot (P : Polygon) (σ : ℝ) (k : ℕ) (c : Config) : ℕ :=
  if c.nreg 8 = 0 then 0 else 25 * ((popLoop P σ k (stackOf c)).1.length + 1)

/-- **The invariant of the pop loop** at vertex `k`, with target output `oF` and target stack
`sF`: the word bound, the constants, `nreg 2 = k`, `top ≤ k`, and either the flag is `1`, the
output followed by the triangles still to be emitted by `popLoop P σ k (stackOf c)` is `oF`,
and that call ends with the stack `sF`; or the flag is `0`, the output is `oF` and the stack
is `sF`. -/
def InnerInv (P : Polygon) (W : ℕ) (σ : ℝ) (k : ℕ) (oF : List Polygon.Triangle) (sF : List ℕ)
    (c : Config) : Prop :=
  WordsBounded W c ∧ MConsts P σ c ∧ c.nreg 2 = k ∧ c.nreg 1 ≤ k ∧
    ((c.nreg 8 = 1 ∧ c.output ++ (popLoop P σ k (stackOf c)).1 = oF ∧
        (popLoop P σ k (stackOf c)).2.1 = sF) ∨
      (c.nreg 8 = 0 ∧ c.output = oF ∧ stackOf c = sF))

/-- **A pop re-establishes the invariant** and decreases the potential by `25`.  `c` is the
configuration at the start of the iteration (flag `1`, `2 ≤ top`, a convex corner), `c'` the
one after the pop, described by the equations `e…`. -/
theorem innerInv_pop {σ : ℝ} {k : ℕ} {oF : List Polygon.Triangle} {sF : List ℕ}
    {c c' : Config} (hw' : WordsBounded W c') (hC' : MConsts P σ c') (h2 : c.nreg 2 = k)
    (htop : c.nreg 1 ≤ k) (hge : 2 ≤ c.nreg 1) (hf : c.nreg 8 = 1)
    (hconv : 0 < σ * det (P.vtx (c.nmem (c.nreg 1 - 2))) (P.vtx (c.nmem (c.nreg 1 - 1)))
      (P.vtx k))
    (hout : c.output ++ (popLoop P σ k (stackOf c)).1 = oF)
    (hst : (popLoop P σ k (stackOf c)).2.1 = sF)
    (e1 : c'.nreg 1 = c.nreg 1 - 1) (e2 : c'.nreg 2 = c.nreg 2) (e8 : c'.nreg 8 = 1)
    (enm : c'.nmem = c.nmem)
    (eout : c'.output = c.output ++ [(c.nmem (c.nreg 1 - 2), c.nmem (c.nreg 1 - 1), k)]) :
    InnerInv P W σ k oF sF c' ∧ innerPot P σ k c' + 25 ≤ innerPot P σ k c := by
  have hs : stackOf c = c.nmem (c.nreg 1 - 1) :: c.nmem (c.nreg 1 - 2) ::
      stk c.nmem (c.nreg 1 - 2) := stk_two hge
  have hs' : stackOf c' = c.nmem (c.nreg 1 - 2) :: stk c.nmem (c.nreg 1 - 2) := by
    unfold stackOf
    rw [e1, enm, stk_pop (f := c.nmem) (t := c.nreg 1 - 1) (by omega),
      show c.nreg 1 - 1 - 1 = c.nreg 1 - 2 by omega]
  have hpl : popLoop P σ k (stackOf c) =
      ((c.nmem (c.nreg 1 - 2), c.nmem (c.nreg 1 - 1), k) :: (popLoop P σ k (stackOf c')).1,
        (popLoop P σ k (stackOf c')).2.1, (popLoop P σ k (stackOf c')).2.2 + 1) := by
    rw [hs, hs', popLoop_cons_cons, ite_eq_left hconv]
  refine ⟨⟨hw', hC', by rw [e2, h2], by omega, Or.inl ⟨e8, ?_, ?_⟩⟩, ?_⟩
  · rw [eout, List.append_assoc, List.singleton_append, ← hout, hpl]
  · rw [← hst, hpl]
  · unfold innerPot
    rw [ite_eq_right (by omega), ite_eq_right (by omega), hpl, List.length_cons]
    omega

/-- **Stopping re-establishes the invariant** (flag `0`) when the pop loop emits nothing more
and keeps the stack. -/
theorem innerInv_stop {σ : ℝ} {k : ℕ} {oF : List Polygon.Triangle} {sF : List ℕ}
    {c c' : Config} (hw' : WordsBounded W c') (hC' : MConsts P σ c') (h2 : c.nreg 2 = k)
    (htop : c.nreg 1 ≤ k) (hpl : (popLoop P σ k (stackOf c)).1 = [])
    (hpl2 : (popLoop P σ k (stackOf c)).2.1 = stackOf c)
    (hout : c.output ++ (popLoop P σ k (stackOf c)).1 = oF)
    (hst : (popLoop P σ k (stackOf c)).2.1 = sF)
    (e1 : c'.nreg 1 = c.nreg 1) (e2 : c'.nreg 2 = c.nreg 2) (e8 : c'.nreg 8 = 0)
    (enm : c'.nmem = c.nmem) (eout : c'.output = c.output) :
    InnerInv P W σ k oF sF c' ∧ innerPot P σ k c' = 0 := by
  have hs' : stackOf c' = stackOf c := by unfold stackOf; rw [e1, enm]
  refine ⟨⟨hw', hC', by rw [e2, h2], by omega, Or.inr ⟨e8, ?_, ?_⟩⟩, ?_⟩
  · rw [eout, ← hout, hpl, List.append_nil]
  · rw [hs', ← hst, hpl2]
  · unfold innerPot; rw [ite_eq_left e8]

/-- **One iteration of the pop loop** preserves `InnerInv` and decreases the potential
`innerPot` by at least its cost plus `2`. -/
theorem innerBody_inv {σ : ℝ} {k : ℕ} {oF : List Polygon.Triangle} {sF : List ℕ}
    (c : Config) (hI : InnerInv P W σ k oF sF c) (ht : c.nreg 9 < c.nreg 8) :
    ∃ c' k', Exec P W innerBody c c' k' ∧ InnerInv P W σ k oF sF c' ∧
      innerPot P σ k c' + k' + 2 ≤ innerPot P σ k c := by
  obtain ⟨hw, hC, h2, htop, hflag⟩ := hI
  obtain ⟨h3, h4, h7, h9, h10, h12⟩ := hC
  obtain ⟨hf, hout, hst⟩ : c.nreg 8 = 1 ∧ c.output ++ (popLoop P σ k (stackOf c)).1 = oF ∧
      (popLoop P σ k (stackOf c)).2.1 = sF := by
    rcases hflag with h | h
    · exact h
    · omega
  have hpot : innerPot P σ k c = 25 * ((popLoop P σ k (stackOf c)).1.length + 1) := by
    unfold innerPot; rw [ite_eq_right (by omega)]
  unfold innerBody
  by_cases hlt : c.nreg 1 < 2
  · -- fewer than two entries: stop
    have hpl : popLoop P σ k (stackOf c) = ([], stackOf c, 0) := by
      unfold stackOf
      obtain h | h : c.nreg 1 = 0 ∨ c.nreg 1 = 1 := by omega
      · rw [h]; exact popLoop_nil P σ k
      · rw [h]; exact popLoop_singleton P σ k _
    refine spec_ifLtN_true (by rw [h7]; exact hlt)
      (spec_instr (Exec.constN hw 8 0 (Nat.zero_le _)) fun hw' => ?_)
    obtain ⟨hI', hp'⟩ := innerInv_stop (P := P) (W := W) hw'
      ⟨by config_simp; exact h3, by config_simp; exact h4, by config_simp; exact h7,
        by config_simp; exact h9, by config_simp; exact h10, by config_simp; exact h12⟩
      h2 htop (by rw [hpl]) (by rw [hpl]) hout hst (by config_simp) (by config_simp)
      (by config_simp) rfl rfl
    refine ⟨hI', ?_⟩
    rw [hp', hpot, hpl]
    simp
  · have hge : 2 ≤ c.nreg 1 := by omega
    refine spec_ifLtN_false (by rw [h7]; exact hlt) ?_
    refine spec_seq (spec_use (testStmt_exec (P := P) c hw h4 h7) ?_)
    rintro c₁ k₁ hk₁ hw₁ ⟨e5, e6, e11, efr, e10, e12, enm, eout⟩
    have n1 : c₁.nreg 1 = c.nreg 1 := efr 1 (by decide) (by decide) (by decide)
    have n2 : c₁.nreg 2 = c.nreg 2 := efr 2 (by decide) (by decide) (by decide)
    have n3 : c₁.nreg 3 = c.nreg 3 := efr 3 (by decide) (by decide) (by decide)
    have n4 : c₁.nreg 4 = c.nreg 4 := efr 4 (by decide) (by decide) (by decide)
    have n7 : c₁.nreg 7 = c.nreg 7 := efr 7 (by decide) (by decide) (by decide)
    have n8 : c₁.nreg 8 = c.nreg 8 := efr 8 (by decide) (by decide) (by decide)
    have n9 : c₁.nreg 9 = c.nreg 9 := efr 9 (by decide) (by decide) (by decide)
    rw [h2] at e11
    by_cases hconv : 0 < σ * det (P.vtx (c.nmem (c.nreg 1 - 2))) (P.vtx (c.nmem (c.nreg 1 - 1)))
        (P.vtx k)
    · -- a convex corner: pop
      refine spec_ifLtR_true (by rw [e11, e12, h10, h12]; exact hconv) ?_
      unfold popStmt
      exec_block
      obtain ⟨hI', hp'⟩ := innerInv_pop (P := P) (W := W) ‹WordsBounded _ _›
        ⟨by config_simp; rw [n3, h3], by config_simp; rw [n4, h4], by config_simp; rw [n7, h7],
          by config_simp; rw [n9, h9], by config_simp; rw [e10, h10],
          by config_simp; rw [e12, h12]⟩
        h2 htop hge hf hconv hout hst (by config_simp; rw [n1, n4, h4]) (by config_simp; rw [n2])
        (by config_simp; rw [n8, hf]) (by config_simp; rw [enm])
        (by config_simp; rw [eout, e6, e5, n2, h2])
      exact ⟨hI', by omega⟩
    · -- not convex: stop
      refine spec_ifLtR_false (by rw [e11, e12, h10, h12]; exact hconv)
        (spec_instr (Exec.constN hw₁ 8 0 (Nat.zero_le _)) fun hw' => ?_)
      have hpl : popLoop P σ k (stackOf c) = ([], stackOf c, 1) := by
        have hs : stackOf c = c.nmem (c.nreg 1 - 1) :: c.nmem (c.nreg 1 - 2) ::
            stk c.nmem (c.nreg 1 - 2) := stk_two hge
        rw [hs, popLoop_cons_cons, ite_eq_right hconv]
      obtain ⟨hI', hp'⟩ := innerInv_stop (P := P) (W := W) hw'
        ⟨by config_simp; rw [n3, h3], by config_simp; rw [n4, h4], by config_simp; rw [n7, h7],
          by config_simp; rw [n9, h9], by config_simp; rw [e10, h10],
          by config_simp; rw [e12, h12]⟩
        h2 htop (by rw [hpl]) (by rw [hpl]) hout hst (by config_simp; rw [n1])
        (by config_simp; rw [n2]) (by config_simp) (by config_simp; rw [enm])
        (by config_simp; rw [eout])
      refine ⟨hI', ?_⟩
      rw [hp', hpot, hpl]
      simp only [List.length_nil]
      omega

/-- **Spec lemma for the pop loop.**  From a configuration with the constants, `nreg 2 = k`,
`top ≤ k` and flag `1`, the pop loop emits `(popLoop P σ k s).1` (`s = stackOf c`), leaves
the stack `(popLoop P σ k s).2.1`, keeps the constants, `nreg 2 = k` and `top ≤ k`, and costs
`≤ 25 * ((popLoop P σ k s).1.length + 1) + 2`. -/
theorem innerLoop_exec {σ : ℝ} {k : ℕ} (c : Config) (hw : WordsBounded W c)
    (hC : MConsts P σ c) (h2 : c.nreg 2 = k) (htop : c.nreg 1 ≤ k) (hf : c.nreg 8 = 1) :
    ∃ c' k', Exec P W innerLoop c c' k' ∧
      k' ≤ 25 * ((popLoop P σ k (stackOf c)).1.length + 1) + 2 ∧
      MConsts P σ c' ∧ c'.nreg 2 = k ∧ c'.nreg 1 ≤ k ∧
      c'.output = c.output ++ (popLoop P σ k (stackOf c)).1 ∧
      stackOf c' = (popLoop P σ k (stackOf c)).2.1 := by
  have hI : InnerInv P W σ k (c.output ++ (popLoop P σ k (stackOf c)).1)
      (popLoop P σ k (stackOf c)).2.1 c :=
    ⟨hw, hC, h2, htop, Or.inl ⟨hf, rfl, rfl⟩⟩
  obtain ⟨c', k', ex, hI', hexit, hk⟩ := Exec.whileLtN_potential
    (InnerInv P W σ k (c.output ++ (popLoop P σ k (stackOf c)).1)
      (popLoop P σ k (stackOf c)).2.1)
    (innerPot P σ k) (fun _ h => h.1) (fun d hd ht => innerBody_inv d hd ht) hI
  obtain ⟨-, hC', h2', htop', hflag'⟩ := hI'
  have hpot : innerPot P σ k c = 25 * ((popLoop P σ k (stackOf c)).1.length + 1) := by
    unfold innerPot; rw [ite_eq_right (by omega)]
  rcases hflag' with ⟨hf', -, -⟩ | ⟨-, hout', hst'⟩
  · exfalso; apply hexit; rw [hf', hC'.2.2.2.1]; omega
  · exact ⟨c', k', ex, by rw [← hpot]; exact hk, hC', h2', htop', hout', hst'⟩

end specs

end

end Chazelle.Mountain
