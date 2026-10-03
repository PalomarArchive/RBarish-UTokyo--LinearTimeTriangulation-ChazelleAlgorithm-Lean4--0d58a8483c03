module

public import Chazelle.Spec
public import Std.Data.HashMap

/-!
# An executable exact-rational interpreter for the RAM of `Chazelle/Spec.lean`

The machine semantics `Chazelle.step` / `Chazelle.run` works over `ℝ` and is therefore
noncomputable.  This file defines a computable interpreter with the *same* instruction
semantics over `ℚ`:

* `QPolygon := List (ℚ × ℚ)`: a polygon with rational vertices;
* `QConfig`: a configuration whose register files and memories are persistent hash maps with
  default value `0` (`Std.HashMap`), so that execution is fast;
* `stepWith fetch size vtx c`: one instruction, parametrised by how the program and the input
  are looked up; `stepQ prog Pq` is the instance for list-shaped programs and polygons;
* `runSteps`: exactly `k` instructions (the analogue of `Chazelle.run`);
* `runLoop` / `runQOutcome` / `runQ`: a fuel-bounded run until `halt`, a fault, or fuel
  exhaustion, reporting the final configuration and the number of executed instructions.
  `runQ` looks the program and the input up in arrays (constant-time access) and is proved
  equal to the list-based semantics in `runQ_eq`.

The simulation theorem relating all this to the real semantics is in
`Chazelle/Exec/Simulation.lean`.
-/

namespace Chazelle

namespace Exec

open Std

@[expose] public section

/-- A polygon with rational vertex coordinates, in boundary order. -/
abbrev QPolygon : Type := List (ℚ × ℚ)

/-- A machine configuration over `ℚ`.  Register files and memories are hash maps; an absent key
denotes the value `0`, exactly like the all-zero initial configuration of the specification. -/
structure QConfig where
  /-- The program counter. -/
  pc : ℕ
  /-- Natural registers (absent = `0`). -/
  nreg : HashMap ℕ ℕ
  /-- Rational registers (absent = `0`). -/
  rreg : HashMap ℕ ℚ
  /-- Natural memory (absent = `0`). -/
  nmem : HashMap ℕ ℕ
  /-- Rational memory (absent = `0`). -/
  rmem : HashMap ℕ ℚ
  /-- The triangles emitted so far, in order. -/
  output : List Polygon.Triangle

namespace QConfig

/-- Read natural register `r`. -/
def nr (c : QConfig) (r : ℕ) : ℕ := c.nreg.getD r 0

/-- Read rational register `r`. -/
def rr (c : QConfig) (r : ℕ) : ℚ := c.rreg.getD r 0

/-- Read natural memory cell `a`. -/
def nm (c : QConfig) (a : ℕ) : ℕ := c.nmem.getD a 0

/-- Read rational memory cell `a`. -/
def rm (c : QConfig) (a : ℕ) : ℚ := c.rmem.getD a 0

end QConfig

/-- The initial configuration: program counter `0`, everything zero, nothing emitted. -/
def initQConfig : QConfig :=
  { pc := 0, nreg := ∅, rreg := ∅, nmem := ∅, rmem := ∅, output := [] }

/-- One instruction, with the program given by `fetch` (instruction at an address, if any), the
input size by `size` and the vertex lookup by `vtx`.  This is `Chazelle.step` transcribed
verbatim to `ℚ`. -/
def stepWith (fetch : ℕ → Option Instr) (size : ℕ) (vtx : ℕ → ℚ × ℚ) (c : QConfig) :
    Option QConfig :=
  match fetch c.pc with
  | none => none
  | some ins =>
    match ins with
    | .halt => none
    | .inputSize r => some { c with pc := c.pc + 1, nreg := c.nreg.insert r size }
    | .constN r k => some { c with pc := c.pc + 1, nreg := c.nreg.insert r k }
    | .copyN r a => some { c with pc := c.pc + 1, nreg := c.nreg.insert r (c.nr a) }
    | .addN r a b => some { c with pc := c.pc + 1, nreg := c.nreg.insert r (c.nr a + c.nr b) }
    | .subN r a b => some { c with pc := c.pc + 1, nreg := c.nreg.insert r (c.nr a - c.nr b) }
    | .loadN r a => some { c with pc := c.pc + 1, nreg := c.nreg.insert r (c.nm (c.nr a)) }
    | .storeN a r => some { c with pc := c.pc + 1, nmem := c.nmem.insert (c.nr a) (c.nr r) }
    | .constR r z => some { c with pc := c.pc + 1, rreg := c.rreg.insert r (z : ℚ) }
    | .copyR r a => some { c with pc := c.pc + 1, rreg := c.rreg.insert r (c.rr a) }
    | .addR r a b => some { c with pc := c.pc + 1, rreg := c.rreg.insert r (c.rr a + c.rr b) }
    | .subR r a b => some { c with pc := c.pc + 1, rreg := c.rreg.insert r (c.rr a - c.rr b) }
    | .mulR r a b => some { c with pc := c.pc + 1, rreg := c.rreg.insert r (c.rr a * c.rr b) }
    | .divR r a b =>
        if c.rr b = 0 then none
        else some { c with pc := c.pc + 1, rreg := c.rreg.insert r (c.rr a / c.rr b) }
    | .loadR r a => some { c with pc := c.pc + 1, rreg := c.rreg.insert r (c.rm (c.nr a)) }
    | .storeR a r => some { c with pc := c.pc + 1, rmem := c.rmem.insert (c.nr a) (c.rr r) }
    | .readX r a => some { c with pc := c.pc + 1, rreg := c.rreg.insert r (vtx (c.nr a)).1 }
    | .readY r a => some { c with pc := c.pc + 1, rreg := c.rreg.insert r (vtx (c.nr a)).2 }
    | .jump l => some { c with pc := l }
    | .brLtN a b l => some { c with pc := if c.nr a < c.nr b then l else c.pc + 1 }
    | .brLtR a b l => some { c with pc := if c.rr a < c.rr b then l else c.pc + 1 }
    | .emit a b c' =>
        some { c with pc := c.pc + 1, output := c.output ++ [(c.nr a, c.nr b, c.nr c')] }

/-- Program lookup for a list-shaped program (as in `Chazelle.step`). -/
def listFetch (prog : Program) : ℕ → Option Instr := fun i => prog[i]?

/-- Vertex lookup for a list-shaped rational polygon (as in `Polygon.vtx`). -/
def listVtx (Pq : QPolygon) : ℕ → ℚ × ℚ := fun i => Pq.getD i (0, 0)

/-- One instruction of `prog` on the rational input `Pq`. -/
def stepQ (prog : Program) (Pq : QPolygon) (c : QConfig) : Option QConfig :=
  stepWith (listFetch prog) Pq.length (listVtx Pq) c

/-- Exactly `k` instructions, faulting if any step faults (the analogue of `Chazelle.run`). -/
def runSteps (fetch : ℕ → Option Instr) (size : ℕ) (vtx : ℕ → ℚ × ℚ) :
    ℕ → QConfig → Option QConfig
  | 0, c => some c
  | k + 1, c => (stepWith fetch size vtx c).bind (runSteps fetch size vtx k)

/-- `runSteps` for list-shaped programs and polygons. -/
def runStepsQ (prog : Program) (Pq : QPolygon) (k : ℕ) (c : QConfig) : Option QConfig :=
  runSteps (listFetch prog) Pq.length (listVtx Pq) k c

/-- Whether the current instruction is `halt`. -/
def isHaltAt (fetch : ℕ → Option Instr) (c : QConfig) : Bool :=
  match fetch c.pc with
  | some .halt => true
  | _ => false

/-- The value that the current instruction writes into a natural register or natural memory
cell (`0` if it writes none).  Tracking the maximum of these values along a run bounds every
natural word of every configuration (`WordsBounded`). -/
def nWrite (fetch : ℕ → Option Instr) (size : ℕ) (c : QConfig) : ℕ :=
  match fetch c.pc with
  | some (.inputSize _) => size
  | some (.constN _ k) => k
  | some (.copyN _ a) => c.nr a
  | some (.addN _ a b) => c.nr a + c.nr b
  | some (.subN _ a b) => c.nr a - c.nr b
  | some (.loadN _ a) => c.nm (c.nr a)
  | some (.storeN _ r) => c.nr r
  | _ => 0

/-- Every natural register and natural memory cell is at most `W` (the rational counterpart
of `Chazelle.WordsBounded`). -/
def QWordsBounded (W : ℕ) (c : QConfig) : Prop :=
  (∀ r, c.nr r ≤ W) ∧ (∀ a, c.nm a ≤ W)

/-- The result of a fuel-bounded run: the final configuration, the number of instructions
executed (a `halt` is not counted, matching `RunsWithin`, which charges `k + 1` steps), and the
largest natural word written along the way. -/
inductive Outcome : Type
  /-- The run reached a `halt` instruction after `steps` instructions. -/
  | halted (c : QConfig) (steps maxWord : ℕ)
  /-- The run faulted (bad program counter, or division by zero) after `steps` instructions. -/
  | fault (c : QConfig) (steps maxWord : ℕ)
  /-- The fuel ran out after `steps` instructions, not at a `halt`. -/
  | outOfFuel (c : QConfig) (steps maxWord : ℕ)

/-- Run for at most `fuel` instructions from `c`, having already executed `k` instructions
whose natural writes were all at most `w`. -/
def runLoop (fetch : ℕ → Option Instr) (size : ℕ) (vtx : ℕ → ℚ × ℚ) :
    ℕ → QConfig → ℕ → ℕ → Outcome
  | 0, c, k, w => if isHaltAt fetch c then .halted c k w else .outOfFuel c k w
  | f + 1, c, k, w =>
    match stepWith fetch size vtx c with
    | some c' => runLoop fetch size vtx f c' (k + 1) (max w (nWrite fetch size c))
    | none => if isHaltAt fetch c then .halted c k w else .fault c k w

/-- The fuel-bounded run of `prog` on `Pq` from the initial configuration.  The program and the
polygon are converted to arrays for constant-time lookup. -/
def runQOutcome (prog : Program) (Pq : QPolygon) (fuel : ℕ) : Outcome :=
  let progA := prog.toArray
  let PA := Pq.toArray
  runLoop (fun i => progA[i]?) PA.size (fun i => PA.getD i (0, 0)) fuel initQConfig 0 0

/-- `runQW prog Pq fuel = some (c, k, w)` when the run of `prog` on `Pq` reaches `halt` after
exactly `k ≤ fuel` executed instructions in configuration `c`, all natural words along the way
being at most `w`; `none` on a fault or when the fuel runs out. -/
def runQW (prog : Program) (Pq : QPolygon) (fuel : ℕ) : Option (QConfig × ℕ × ℕ) :=
  match runQOutcome prog Pq fuel with
  | .halted c k w => some (c, k, w)
  | _ => none

/-- `runQ prog Pq fuel = some (c, k)` when the run of `prog` on `Pq` reaches `halt` after
exactly `k ≤ fuel` executed instructions in configuration `c`; `none` on a fault or when the
fuel runs out. -/
def runQ (prog : Program) (Pq : QPolygon) (fuel : ℕ) : Option (QConfig × ℕ) :=
  (runQW prog Pq fuel).map fun r => (r.1, r.2.1)

/-! ## Basic facts -/

/-- The array lookups used by `runQOutcome` agree with the list lookups of the specification. -/
theorem runQOutcome_eq (prog : Program) (Pq : QPolygon) (fuel : ℕ) :
    runQOutcome prog Pq fuel =
      runLoop (listFetch prog) Pq.length (listVtx Pq) fuel initQConfig 0 0 := by
  have h1 : (fun i => prog.toArray[i]?) = listFetch prog := by
    funext i; simp [listFetch]
  have h2 : (fun i => Pq.toArray.getD i (0, 0)) = listVtx Pq := by
    funext i; simp [listVtx, Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD]
  simp only [runQOutcome, List.size_toArray, h1, h2]

/-- A step changes each natural register and memory cell at most to the value `nWrite`. -/
theorem stepWith_words {fetch : ℕ → Option Instr} {size : ℕ} {vtx : ℕ → ℚ × ℚ}
    {c c' : QConfig} (h : stepWith fetch size vtx c = some c') {W : ℕ}
    (hc : QWordsBounded W c) (hw : nWrite fetch size c ≤ W) : QWordsBounded W c' := by
  obtain ⟨hr, hm⟩ := hc
  unfold stepWith at h
  unfold nWrite at hw
  split at h
  · cases h
  · rename_i ins hf
    rw [hf] at hw
    have key : ∀ (m : HashMap ℕ ℕ) (i v j : ℕ), (∀ j, m.getD j 0 ≤ W) → v ≤ W →
        (m.insert i v).getD j 0 ≤ W := by
      intro m i v j hm hv
      rw [HashMap.getD_insert]
      split
      · exact hv
      · exact hm j
    cases ins <;> simp only [reduceCtorEq, Option.some.injEq] at h
    all_goals first
      | (subst h; exact ⟨hr, hm⟩)
      | (subst h; exact ⟨fun j => key _ _ _ j hr hw, hm⟩)
      | (subst h; exact ⟨hr, fun j => key _ _ _ j hm hw⟩)
      | skip
    -- division
    split at h
    · cases h
    · cases h; exact ⟨hr, hm⟩

/-- A run that halts at step `k'` from step count `k` executed exactly `k' - k` instructions
without faulting and stopped at a `halt` instruction; moreover, for every bound `W` above the
reported maximal word, every intermediate configuration has its words bounded by `W`
(provided the starting one does). -/
theorem runLoop_halted {fetch : ℕ → Option Instr} {size : ℕ} {vtx : ℕ → ℚ × ℚ} :
    ∀ (fuel : ℕ) (c : QConfig) (k w : ℕ) (c' : QConfig) (k' w' : ℕ),
      runLoop fetch size vtx fuel c k w = .halted c' k' w' →
      ∃ j, k' = k + j ∧ j ≤ fuel ∧ runSteps fetch size vtx j c = some c' ∧
        isHaltAt fetch c' = true ∧ w ≤ w' ∧
        ∀ W, w' ≤ W → QWordsBounded W c →
          ∀ i, i ≤ j → ∃ c'', runSteps fetch size vtx i c = some c'' ∧ QWordsBounded W c'' := by
  intro fuel
  induction fuel with
  | zero =>
    intro c k w c' k' w' h
    simp only [runLoop] at h
    split at h
    · cases h
      refine ⟨0, rfl, le_rfl, rfl, by assumption, le_rfl, ?_⟩
      intro W _ hc i hi
      obtain rfl : i = 0 := by omega
      exact ⟨c, rfl, hc⟩
    · cases h
  | succ f ih =>
    intro c k w c' k' w' h
    simp only [runLoop] at h
    split at h
    · rename_i c₁ hs
      obtain ⟨j, hk, hj, hr, hh, hww, hW⟩ := ih c₁ (k + 1) _ c' k' w' h
      refine ⟨j + 1, by omega, by omega, ?_, hh, Nat.le_trans (Nat.le_max_left _ _) hww, ?_⟩
      · simp [runSteps, hs, hr]
      · intro W hW' hc i hi
        cases i with
        | zero => exact ⟨c, rfl, hc⟩
        | succ i =>
          have hmax : max w (nWrite fetch size c) ≤ W := Nat.le_trans hww hW'
          have hc₁ := stepWith_words hs hc (Nat.le_trans (Nat.le_max_right _ _) hmax)
          obtain ⟨c'', h1, h2⟩ := hW W hW' hc₁ i (by omega)
          exact ⟨c'', by simp [runSteps, hs, h1], h2⟩
    · split at h
      · cases h
        refine ⟨0, rfl, Nat.zero_le _, rfl, by assumption, le_rfl, ?_⟩
        intro W _ hc i hi
        obtain rfl : i = 0 := by omega
        exact ⟨c, rfl, hc⟩
      · cases h

/-- The initial configuration has all natural words zero. -/
theorem qWordsBounded_init (W : ℕ) : QWordsBounded W initQConfig := by
  simp [QWordsBounded, initQConfig, QConfig.nr, QConfig.nm]

/-- If `runQW` halts with `(c, k, w)`, then the list-based semantics executes exactly `k`
instructions from the initial configuration, ends in `c`, `c` sits at a `halt`, and every
intermediate configuration has its natural words bounded by `w`. -/
theorem runQW_spec {prog : Program} {Pq : QPolygon} {fuel : ℕ} {c : QConfig} {k w : ℕ}
    (h : runQW prog Pq fuel = some (c, k, w)) :
    k ≤ fuel ∧ runStepsQ prog Pq k initQConfig = some c ∧ prog[c.pc]? = some .halt ∧
      ∀ i, i ≤ k → ∃ c'', runStepsQ prog Pq i initQConfig = some c'' ∧ QWordsBounded w c'' := by
  unfold runQW at h
  rw [runQOutcome_eq] at h
  split at h
  · rename_i c₀ k₀ w₀ hrun
    cases h
    obtain ⟨j, hk, hj, hr, hh, -, hW⟩ := runLoop_halted _ _ _ _ _ _ _ hrun
    subst hk
    refine ⟨by omega, by simpa [runStepsQ] using hr, ?_, ?_⟩
    · unfold isHaltAt listFetch at hh
      split at hh
      · assumption
      · cases hh
    · intro i hi
      simpa [runStepsQ] using hW _ le_rfl (qWordsBounded_init _) i (by omega)
  all_goals cases h

/-- If `runQ` halts with `(c, k)`, then the list-based semantics executes exactly `k`
instructions from the initial configuration, ends in `c`, and `c` sits at a `halt`. -/
theorem runQ_spec {prog : Program} {Pq : QPolygon} {fuel : ℕ} {c : QConfig} {k : ℕ}
    (h : runQ prog Pq fuel = some (c, k)) :
    k ≤ fuel ∧ runStepsQ prog Pq k initQConfig = some c ∧ prog[c.pc]? = some .halt := by
  unfold runQ at h
  cases hw : runQW prog Pq fuel with
  | none => simp [hw] at h
  | some r =>
    obtain ⟨c₀, k₀, w₀⟩ := r
    simp only [hw, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨h1, h2, h3, -⟩ := runQW_spec hw
    exact ⟨h1, h2, h3⟩

/-- **Completeness of the fuel-bounded loop.**  If exactly `j ≤ fuel` steps lead from `c` to a
configuration at `halt`, the loop reports that configuration as halted after `k + j` steps. -/
theorem runLoop_of_runSteps {fetch : ℕ → Option Instr} {size : ℕ} {vtx : ℕ → ℚ × ℚ} :
    ∀ (j fuel : ℕ) (c c' : QConfig) (k w : ℕ), j ≤ fuel →
      runSteps fetch size vtx j c = some c' → isHaltAt fetch c' = true →
      ∃ w', runLoop fetch size vtx fuel c k w = .halted c' (k + j) w' := by
  intro j
  induction j with
  | zero =>
    intro fuel c c' k w _ hr hh
    simp only [runSteps, Option.some.injEq] at hr
    subst hr
    cases fuel with
    | zero => exact ⟨w, by simp [runLoop, hh]⟩
    | succ f =>
      have hs : stepWith fetch size vtx c = none := by
        unfold isHaltAt at hh
        unfold stepWith
        split at hh
        · rename_i hf; rw [hf]
        · cases hh
      exact ⟨w, by simp [runLoop, hs, hh]⟩
  | succ j ih =>
    intro fuel c c' k w hj hr hh
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    simp only [runSteps] at hr
    cases hs : stepWith fetch size vtx c with
    | none => simp [hs] at hr
    | some c₁ =>
      simp only [hs, Option.bind_some] at hr
      obtain ⟨w', hw'⟩ := ih f c₁ c' (k + 1) (max w (nWrite fetch size c)) (by omega) hr hh
      refine ⟨w', ?_⟩
      simp only [runLoop, hs]
      rw [hw']
      congr 1
      omega

/-- **Completeness of `runQ`.**  If the list-based semantics reaches `halt` after exactly
`k ≤ fuel` instructions, then `runQ` reports exactly that configuration and step count. -/
theorem runQ_of_runStepsQ {prog : Program} {Pq : QPolygon} {fuel k : ℕ} {c : QConfig}
    (hk : k ≤ fuel) (hr : runStepsQ prog Pq k initQConfig = some c)
    (hh : prog[c.pc]? = some .halt) : runQ prog Pq fuel = some (c, k) := by
  have hh' : isHaltAt (listFetch prog) c = true := by
    simp [isHaltAt, listFetch, hh]
  obtain ⟨w', hw'⟩ := runLoop_of_runSteps k fuel initQConfig c 0 0 hk hr hh'
  simp [runQ, runQW, runQOutcome_eq, hw']

end

end Exec

end Chazelle
