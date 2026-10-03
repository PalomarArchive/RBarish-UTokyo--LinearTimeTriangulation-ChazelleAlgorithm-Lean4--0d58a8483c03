module

public import Chazelle.Hardening.Rational.Interp
public import Chazelle.Machine.Structured
public import Chazelle.Hardening.Program.Guard

/-!
# A structured-program interpreter over `ℚ`, cost-exact w.r.t. `Stmt.compile`

The flat program `Stmt.compile s 0 ++ [halt]` of a large structured program can be far too big
to materialise (every hook is inlined), although the `Stmt` term itself is a small DAG.  This
file interprets a `Stmt` directly, over exact rationals, and counts machine instructions
exactly as the big-step cost semantics `Machine.Exec` (and hence the compiled code,
`Machine.Exec.runsTo`) charges them:

| statement          | cost                                        |
|--------------------|---------------------------------------------|
| `skip`             | `0`                                         |
| `instr i`          | `1` (`i` must be straight-line; `divR` by `0` faults) |
| `seq s t`          | `k_s + k_t`                                 |
| `ifLt a b t e`     | test true: `k_t + 1`; false: `k_e + 2`      |
| `whileLt a b body` | exit: `2`; each iteration `k_body + 2`      |

* `qeffect size vtx ins c`: the rational `Instr.effect` (program counter untouched);
  `effect_toConfig`: `ins.effect P.toPolygon (toConfig c) = (qeffect … ins c).map toConfig`.
* `qexecS size vtx limit gt fuel s c k w : SOutcome`: run `gmap gt s` from `c`, having already
  executed `k` instructions with largest natural write `w`; `gmap none s = s` and
  `gmap (some t) s = Program.guard t s`, whose read guards are inserted on the fly (the guarded
  tree, which would unfold the sharing of the `Stmt` DAG, is never built).  `fuel` bounds the
  recursion depth plus the number of loop iterations, `limit` the number of executed
  instructions.  Outcomes: `ok c' k' w'`, `fault c k ins` (division by zero, or a control
  instruction inside `instr`), `budget c k` (fuel or instruction limit exhausted).
* `qexecStmt s P c limit` (unguarded) and `qexecStmtG t s P c limit` (guarded), with arrays for
  the input and `fuel = limit + 2^20`.
* **Simulation** `qexecS_ok_exec`, `qexecStmt_exec`, `qexecStmtG_exec`: an `ok c' k w` outcome
  from `c` gives `Exec P.toPolygon W (gmap gt s) (toConfig c) (toConfig c') k` for every
  `W ≥ w` with `c` `W`-bounded.
* `qexecStmt_runsWithin`, `qexecStmtG_runsWithin`: from `qinit`,
  `RunsWithin (Stmt.compile s' 0 ++ [halt]) P.toPolygon w (k + 1) c'.output` with `s' = s`
  resp. `s' = Program.guard t s` (via `Machine.runsWithin_of_exec`).
-/

namespace Chazelle

namespace Hardening

namespace Rational

open Std Exec Machine

@[expose] public section

/-! ## Instruction effects over `ℚ` -/

/-- The effect of a straight-line instruction on a rational configuration (program counter
untouched); `none` on a division by zero and on control instructions. -/
def qeffect (size : ℕ) (vtx : ℕ → ℚ × ℚ) : Instr → QConfig → Option QConfig
  | .inputSize r, c => some { c with nreg := c.nreg.insert r size }
  | .constN r k, c => some { c with nreg := c.nreg.insert r k }
  | .copyN r a, c => some { c with nreg := c.nreg.insert r (c.nr a) }
  | .addN r a b, c => some { c with nreg := c.nreg.insert r (c.nr a + c.nr b) }
  | .subN r a b, c => some { c with nreg := c.nreg.insert r (c.nr a - c.nr b) }
  | .loadN r a, c => some { c with nreg := c.nreg.insert r (c.nm (c.nr a)) }
  | .storeN a r, c => some { c with nmem := c.nmem.insert (c.nr a) (c.nr r) }
  | .constR r z, c => some { c with rreg := c.rreg.insert r (z : ℚ) }
  | .copyR r a, c => some { c with rreg := c.rreg.insert r (c.rr a) }
  | .addR r a b, c => some { c with rreg := c.rreg.insert r (c.rr a + c.rr b) }
  | .subR r a b, c => some { c with rreg := c.rreg.insert r (c.rr a - c.rr b) }
  | .mulR r a b, c => some { c with rreg := c.rreg.insert r (c.rr a * c.rr b) }
  | .divR r a b, c =>
      if c.rr b = 0 then none else some { c with rreg := c.rreg.insert r (c.rr a / c.rr b) }
  | .loadR r a, c => some { c with rreg := c.rreg.insert r (c.rm (c.nr a)) }
  | .storeR a r, c => some { c with rmem := c.rmem.insert (c.nr a) (c.rr r) }
  | .readX r a, c => some { c with rreg := c.rreg.insert r (vtx (c.nr a)).1 }
  | .readY r a, c => some { c with rreg := c.rreg.insert r (vtx (c.nr a)).2 }
  | .emit a b d, c => some { c with output := c.output ++ [(c.nr a, c.nr b, c.nr d)] }
  | .halt, _ => none
  | .jump _, _ => none
  | .brLtN _ _ _, _ => none
  | .brLtR _ _ _, _ => none

/-- The natural value an instruction writes (`0` if none). -/
def insWrite (size : ℕ) : Instr → QConfig → ℕ
  | .inputSize _, _ => size
  | .constN _ k, _ => k
  | .copyN _ a, c => c.nr a
  | .addN _ a b, c => c.nr a + c.nr b
  | .subN _ a b, c => c.nr a - c.nr b
  | .loadN _ a, c => c.nm (c.nr a)
  | .storeN _ r, c => c.nr r
  | _, _ => 0

/-- **Effect simulation.** -/
theorem effect_toConfig (P : QPolygon) (ins : Instr) (c : QConfig) :
    ins.effect P.toPolygon (toConfig c) =
      (qeffect P.vertices.length (listVtx P.vertices) ins c).map toConfig := by
  rw [QPolygon.toPolygon_eq_castPoly]
  unfold toConfig
  cases ins with
  | divR r a b =>
    by_cases hb : c.rr b = 0
    · have hb0 : c.rreg.getD b 0 = 0 := hb
      simp [Instr.effect, qeffect, castConfig, QConfig.rr, hb0]
    · have hb' : ((c.rreg.getD b 0 : ℚ) : ℝ) ≠ 0 := by simpa [QConfig.rr] using hb
      have := upd_rat c.rreg r (c.rr a / c.rr b)
      simp only [Rat.cast_div, QConfig.rr] at this
      simp only [QConfig.rr] at hb
      simp [Instr.effect, qeffect, castConfig, QConfig.nr, QConfig.rr, QConfig.nm, QConfig.rm,
        hb, hb', this]
  | _ =>
    simp [Instr.effect, qeffect, castConfig, QConfig.nr, QConfig.rr, QConfig.nm, QConfig.rm,
      castPt, upd_nat, ← upd_rat]

/-- A successful effect comes from a straight-line instruction. -/
theorem qeffect_isStraight {size : ℕ} {vtx : ℕ → ℚ × ℚ} {ins : Instr} {c c' : QConfig}
    (h : qeffect size vtx ins c = some c') : ins.IsStraight := by
  cases ins <;> simp_all [qeffect, Instr.IsStraight, Instr.isControl]

/-- An effect preserves a word bound that bounds the written value. -/
theorem qeffect_words {size : ℕ} {vtx : ℕ → ℚ × ℚ} {ins : Instr} {c c' : QConfig}
    (h : qeffect size vtx ins c = some c') {W : ℕ} (hc : QWordsBounded W c)
    (hw : insWrite size ins c ≤ W) : QWordsBounded W c' := by
  obtain ⟨hr, hm⟩ := hc
  have key : ∀ (m : HashMap ℕ ℕ) (i v j : ℕ), (∀ j, m.getD j 0 ≤ W) → v ≤ W →
      (m.insert i v).getD j 0 ≤ W := by
    intro m i v j hm hv
    rw [HashMap.getD_insert]
    split
    · exact hv
    · exact hm j
  cases ins <;> simp only [qeffect, insWrite, reduceCtorEq, Option.some.injEq] at h hw
  all_goals first
    | (subst h; exact ⟨hr, hm⟩)
    | (subst h; exact ⟨fun j => key _ _ _ j hr hw, hm⟩)
    | (subst h; exact ⟨hr, fun j => key _ _ _ j hm hw⟩)
    | skip
  split at h
  · cases h
  · cases h; exact ⟨hr, hm⟩

/-! ## The interpreter -/

/-- The outcome of interpreting a statement. -/
inductive SOutcome : Type
  /-- Completed in configuration `c`, `k` instructions executed in all, largest write `w`. -/
  | ok (c : QConfig) (k w : ℕ)
  /-- The instruction `ins` could not be executed in `c` (division by zero, or a control
  instruction inside `Stmt.instr`), after `k` instructions. -/
  | fault (c : QConfig) (k : ℕ) (ins : Instr)
  /-- Fuel or the instruction limit ran out in `c`, after `k` instructions. -/
  | budget (c : QConfig) (k : ℕ)

/-- The statement actually interpreted: `s` itself (`none`), or its read-guarded form
`Program.guard t s` (`some t`). -/
def gmap : Option ℕ → Stmt → Stmt
  | none, s => s
  | some t, s => Program.guard t s

/-- Interpret `gmap gt s` from `c`, having executed `k` instructions with largest natural write
`w`.  With `gt = some t` the read guards of `Program.guard t` are inserted on the fly (the
guarded statement is never built: it would unfold the sharing of the `Stmt` DAG). -/
def qexecS (size : ℕ) (vtx : ℕ → ℚ × ℚ) (limit : ℕ) (gt : Option ℕ) :
    ℕ → Stmt → QConfig → ℕ → ℕ → SOutcome
  | 0, _, c, k, _ => .budget c k
  | fuel + 1, s, c, k, w =>
    match s with
    | .skip => .ok c k w
    | .instr ins =>
      match gt with
      | some t => qexecS size vtx limit none fuel (Program.guardInstr t ins) c k w
      | none =>
        if k < limit then
          match qeffect size vtx ins c with
          | some c' => .ok c' (k + 1) (max w (insWrite size ins c))
          | none => .fault c k ins
        else .budget c k
    | .seq s t =>
      match qexecS size vtx limit gt fuel s c k w with
      | .ok c₁ k₁ w₁ => qexecS size vtx limit gt fuel t c₁ k₁ w₁
      | o => o
    | .ifLtN a b t e =>
      if c.nr a < c.nr b then qexecS size vtx limit gt fuel t c (k + 1) w
      else qexecS size vtx limit gt fuel e c (k + 2) w
    | .ifLtR a b t e =>
      if c.rr a < c.rr b then qexecS size vtx limit gt fuel t c (k + 1) w
      else qexecS size vtx limit gt fuel e c (k + 2) w
    | .whileLtN a b body =>
      if c.nr a < c.nr b then
        match qexecS size vtx limit gt fuel body c k w with
        | .ok c₁ k₁ w₁ => qexecS size vtx limit gt fuel (.whileLtN a b body) c₁ (k₁ + 2) w₁
        | o => o
      else .ok c (k + 2) w
    | .whileLtR a b body =>
      if c.rr a < c.rr b then
        match qexecS size vtx limit gt fuel body c k w with
        | .ok c₁ k₁ w₁ => qexecS size vtx limit gt fuel (.whileLtR a b body) c₁ (k₁ + 2) w₁
        | o => o
      else .ok c (k + 2) w

/-- Interpret `s` on `P` from `c` with at most `limit` executed instructions (the input is
looked up in an array). -/
def qexecStmt (s : Stmt) (P : QPolygon) (c : QConfig) (limit : ℕ) : SOutcome :=
  let PA := P.vertices.toArray
  qexecS PA.size (fun i => PA.getD i (0, 0)) limit none (limit + 2 ^ 20) s c 0 0

/-- Interpret the read-guarded statement `Program.guard t s` on `P` from `c` (guards inserted
on the fly). -/
def qexecStmtG (t : ℕ) (s : Stmt) (P : QPolygon) (c : QConfig) (limit : ℕ) : SOutcome :=
  let PA := P.vertices.toArray
  qexecS PA.size (fun i => PA.getD i (0, 0)) limit (some t) (limit + 2 ^ 20) s c 0 0

theorem qexecS_array_eq (P : QPolygon) :
    (fun i => P.vertices.toArray.getD i (0, 0)) = listVtx P.vertices := by
  funext i; simp [listVtx, Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD]

theorem qexecStmt_eq (s : Stmt) (P : QPolygon) (c : QConfig) (limit : ℕ) :
    qexecStmt s P c limit =
      qexecS P.vertices.length (listVtx P.vertices) limit none (limit + 2 ^ 20) s c 0 0 := by
  simp only [qexecStmt, List.size_toArray, qexecS_array_eq]

theorem qexecStmtG_eq (t : ℕ) (s : Stmt) (P : QPolygon) (c : QConfig) (limit : ℕ) :
    qexecStmtG t s P c limit =
      qexecS P.vertices.length (listVtx P.vertices) limit (some t) (limit + 2 ^ 20) s c 0 0 := by
  simp only [qexecStmtG, List.size_toArray, qexecS_array_eq]

theorem gmap_seq (gt : Option ℕ) (a b : Stmt) : gmap gt (.seq a b) = .seq (gmap gt a) (gmap gt b) := by
  cases gt <;> rfl
theorem gmap_ifLtN (gt : Option ℕ) (x y : ℕ) (a b : Stmt) :
    gmap gt (.ifLtN x y a b) = .ifLtN x y (gmap gt a) (gmap gt b) := by cases gt <;> rfl
theorem gmap_ifLtR (gt : Option ℕ) (x y : ℕ) (a b : Stmt) :
    gmap gt (.ifLtR x y a b) = .ifLtR x y (gmap gt a) (gmap gt b) := by cases gt <;> rfl
theorem gmap_whileLtN (gt : Option ℕ) (x y : ℕ) (a : Stmt) :
    gmap gt (.whileLtN x y a) = .whileLtN x y (gmap gt a) := by cases gt <;> rfl
theorem gmap_whileLtR (gt : Option ℕ) (x y : ℕ) (a : Stmt) :
    gmap gt (.whileLtR x y a) = .whileLtR x y (gmap gt a) := by cases gt <;> rfl
theorem gmap_skip (gt : Option ℕ) : gmap gt .skip = .skip := by cases gt <;> rfl

/-! ## Simulation -/

/-- **Simulation of the structured interpreter.**  An `ok` outcome is an `Exec` of the
embedded configurations with the counted number of instructions, for every word bound above
the largest write (given that the start configuration satisfies it). -/
theorem qexecS_ok_exec (P : QPolygon) (limit : ℕ) :
    ∀ (fuel : ℕ) (gt : Option ℕ) (s : Stmt) (c : QConfig) (k w : ℕ) (c' : QConfig) (k' w' : ℕ),
      qexecS P.vertices.length (listVtx P.vertices) limit gt fuel s c k w = .ok c' k' w' →
      ∃ j, k' = k + j ∧ w ≤ w' ∧
        ∀ W, w' ≤ W → QWordsBounded W c →
          Exec P.toPolygon W (gmap gt s) (toConfig c) (toConfig c') j := by
  intro fuel
  induction fuel with
  | zero => intro gt s c k w c' k' w' h; cases h
  | succ fu ih =>
    intro gt s c k w c' k' w' h
    cases s with
    | skip =>
      simp only [qexecS, SOutcome.ok.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      rw [gmap_skip]
      exact ⟨0, rfl, le_rfl, fun W _ hc => Exec.skip ((wordsBounded_toConfig W c).2 hc)⟩
    | instr ins =>
      cases gt with
      | some t =>
        simp only [qexecS] at h
        exact ih none _ c k w c' k' w' h
      | none =>
        simp only [qexecS] at h
        split at h
        · split at h
          · rename_i c₁ he
            simp only [SOutcome.ok.injEq] at h
            obtain ⟨rfl, rfl, rfl⟩ := h
            refine ⟨1, rfl, Nat.le_max_left _ _, fun W hW hc => ?_⟩
            have hw : insWrite P.vertices.length ins c ≤ W :=
              Nat.le_trans (Nat.le_max_right _ _) hW
            refine Exec.instr (qeffect_isStraight he) ?_ ((wordsBounded_toConfig W c).2 hc)
              ((wordsBounded_toConfig W _).2 (qeffect_words he hc hw))
            rw [effect_toConfig, he]; rfl
          · cases h
        · cases h
    | seq s t =>
      rw [gmap_seq]
      simp only [qexecS] at h
      split at h
      · rename_i c₁ k₁ w₁ hs
        obtain ⟨j₁, hk₁, hw₁, he₁⟩ := ih gt s c k w c₁ k₁ w₁ hs
        obtain ⟨j₂, hk₂, hw₂, he₂⟩ := ih gt t c₁ k₁ w₁ c' k' w' h
        refine ⟨j₁ + j₂, by omega, Nat.le_trans hw₁ hw₂, fun W hW hc => ?_⟩
        have e₁ := he₁ W (Nat.le_trans hw₂ hW) hc
        exact Exec.seq e₁ (he₂ W hW ((wordsBounded_toConfig W c₁).1 e₁.wb_right))
      · rename_i o ho
        exact absurd h (ho c' k' w')
    | ifLtN a b t e =>
      rw [gmap_ifLtN]
      simp only [qexecS] at h
      split at h
      · rename_i hlt
        obtain ⟨j, hk, hw, he⟩ := ih gt t c (k + 1) w c' k' w' h
        exact ⟨j + 1, by omega, hw, fun W hW hc => Exec.ifLtN_true hlt (he W hW hc)⟩
      · rename_i hlt
        obtain ⟨j, hk, hw, he⟩ := ih gt e c (k + 2) w c' k' w' h
        exact ⟨j + 2, by omega, hw, fun W hW hc => Exec.ifLtN_false hlt (he W hW hc)⟩
    | ifLtR a b t e =>
      rw [gmap_ifLtR]
      simp only [qexecS] at h
      split at h
      · rename_i hlt
        have hlt' : (toConfig c).rreg a < (toConfig c).rreg b := by
          simp only [toConfig_rreg]; exact_mod_cast hlt
        obtain ⟨j, hk, hw, he⟩ := ih gt t c (k + 1) w c' k' w' h
        exact ⟨j + 1, by omega, hw, fun W hW hc => Exec.ifLtR_true hlt' (he W hW hc)⟩
      · rename_i hlt
        have hlt' : ¬ (toConfig c).rreg a < (toConfig c).rreg b := by
          simp only [toConfig_rreg]; exact_mod_cast hlt
        obtain ⟨j, hk, hw, he⟩ := ih gt e c (k + 2) w c' k' w' h
        exact ⟨j + 2, by omega, hw, fun W hW hc => Exec.ifLtR_false hlt' (he W hW hc)⟩
    | whileLtN a b body =>
      rw [gmap_whileLtN]
      simp only [qexecS] at h
      split at h
      · rename_i hlt
        split at h
        · rename_i c₁ k₁ w₁ hs
          obtain ⟨j₁, hk₁, hw₁, he₁⟩ := ih gt body c k w c₁ k₁ w₁ hs
          obtain ⟨j₂, hk₂, hw₂, he₂⟩ := ih gt (.whileLtN a b body) c₁ (k₁ + 2) w₁ c' k' w' h
          simp only [gmap_whileLtN] at he₂
          refine ⟨j₁ + 2 + j₂, by omega, Nat.le_trans hw₁ hw₂, fun W hW hc => ?_⟩
          have e₁ := he₁ W (Nat.le_trans hw₂ hW) hc
          exact Exec.whileLtN_true hlt e₁ (he₂ W hW ((wordsBounded_toConfig W c₁).1 e₁.wb_right))
        · rename_i o ho
          exact absurd h (ho c' k' w')
      · rename_i hlt
        simp only [SOutcome.ok.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact ⟨2, rfl, le_rfl, fun W _ hc =>
          Exec.whileLtN_false hlt ((wordsBounded_toConfig W c).2 hc)⟩
    | whileLtR a b body =>
      rw [gmap_whileLtR]
      simp only [qexecS] at h
      split at h
      · rename_i hlt
        have hlt' : (toConfig c).rreg a < (toConfig c).rreg b := by
          simp only [toConfig_rreg]; exact_mod_cast hlt
        split at h
        · rename_i c₁ k₁ w₁ hs
          obtain ⟨j₁, hk₁, hw₁, he₁⟩ := ih gt body c k w c₁ k₁ w₁ hs
          obtain ⟨j₂, hk₂, hw₂, he₂⟩ := ih gt (.whileLtR a b body) c₁ (k₁ + 2) w₁ c' k' w' h
          simp only [gmap_whileLtR] at he₂
          refine ⟨j₁ + 2 + j₂, by omega, Nat.le_trans hw₁ hw₂, fun W hW hc => ?_⟩
          have e₁ := he₁ W (Nat.le_trans hw₂ hW) hc
          exact Exec.whileLtR_true hlt' e₁ (he₂ W hW ((wordsBounded_toConfig W c₁).1 e₁.wb_right))
        · rename_i o ho
          exact absurd h (ho c' k' w')
      · rename_i hlt
        have hlt' : ¬ (toConfig c).rreg a < (toConfig c).rreg b := by
          simp only [toConfig_rreg]; exact_mod_cast hlt
        simp only [SOutcome.ok.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact ⟨2, rfl, le_rfl, fun W _ hc =>
          Exec.whileLtR_false hlt' ((wordsBounded_toConfig W c).2 hc)⟩

/-- **Simulation, top-level form.** -/
theorem qexecStmt_exec {s : Stmt} {P : QPolygon} {c : QConfig} {limit : ℕ} {c' : QConfig}
    {k w : ℕ} (h : qexecStmt s P c limit = .ok c' k w) {W : ℕ} (hW : w ≤ W)
    (hc : QWordsBounded W c) : Exec P.toPolygon W s (toConfig c) (toConfig c') k := by
  rw [qexecStmt_eq] at h
  obtain ⟨j, hk, -, he⟩ := qexecS_ok_exec P limit _ none s c 0 0 c' k w h
  rw [hk, Nat.zero_add]
  exact he W hW hc

/-- **`RunsWithin` from the structured interpreter.**  A completed run of `s` from the initial
configuration, with `k` instructions and largest natural write `w`, gives `RunsWithin` for the
compiled program `Stmt.compile s 0 ++ [halt]`, with `k + 1` steps, word bound `w`, and the
same output. -/
theorem qexecStmt_runsWithin {s : Stmt} {P : QPolygon} {limit : ℕ} {c' : QConfig} {k w : ℕ}
    (h : qexecStmt s P qinit limit = .ok c' k w) :
    RunsWithin (Stmt.compile s 0 ++ [Instr.halt]) P.toPolygon w (k + 1) c'.output := by
  have he := qexecStmt_exec h le_rfl
    (by simp [qinit, initQConfig, QWordsBounded, QConfig.nr, QConfig.nm])
  rw [toConfig_qinit] at he
  exact runsWithin_of_exec he

/-- **Simulation of the guarded interpreter**: an `ok` outcome is an `Exec` of the guarded
statement `Program.guard t s`. -/
theorem qexecStmtG_exec {t : ℕ} {s : Stmt} {P : QPolygon} {c : QConfig} {limit : ℕ}
    {c' : QConfig} {k w : ℕ} (h : qexecStmtG t s P c limit = .ok c' k w) {W : ℕ} (hW : w ≤ W)
    (hc : QWordsBounded W c) :
    Exec P.toPolygon W (Program.guard t s) (toConfig c) (toConfig c') k := by
  rw [qexecStmtG_eq] at h
  obtain ⟨j, hk, -, he⟩ := qexecS_ok_exec P limit _ (some t) s c 0 0 c' k w h
  rw [hk, Nat.zero_add]
  exact he W hW hc

/-- **`RunsWithin` for the compiled guarded statement.** -/
theorem qexecStmtG_runsWithin {t : ℕ} {s : Stmt} {P : QPolygon} {limit : ℕ} {c' : QConfig}
    {k w : ℕ} (h : qexecStmtG t s P qinit limit = .ok c' k w) :
    RunsWithin (Stmt.compile (Program.guard t s) 0 ++ [Instr.halt]) P.toPolygon w (k + 1)
      c'.output := by
  have he := qexecStmtG_exec h le_rfl
    (by simp [qinit, initQConfig, QWordsBounded, QConfig.nr, QConfig.nm])
  rw [toConfig_qinit] at he
  exact runsWithin_of_exec he

end

end Rational

end Hardening

end Chazelle
