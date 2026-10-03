module

public import Chazelle.Hardening.Machine.Trace
public import Mathlib.Data.Nat.Size

/-!
# Resource consequences of the word bound `K * (n + 1)`

The target keeps the linear natural-value bound `WordsBounded (K * (P.n + 1))` at every
configuration of the run.  This file proves what it buys, and what a fixed program can touch.

**Registers** (names are literals inside instructions):

* `instrNRegs`, `instrRRegs`: the natural/real register names occurring in an instruction;
  `progNRegs`, `progRRegs`: the (finite) lists for a program; `accessedNRegs_finite`,
  `accessedRRegs_finite`;
* never written ⇒ unchanged ⇒ zero: `run_nreg_eq_of_never_written`,
  `nreg_zero_of_never_written`, `nreg_zero_of_not_mem` (and the real versions);
* never named ⇒ never read: `step_upd_nreg`, `run_upd_nreg` (changing an unnamed register
  before the run only changes that register afterwards; likewise `step_upd_rreg`,
  `run_upd_rreg`);
* a static check `regsBelow R prog` with `not_mem_progNRegs_of_regsBelow`,
  `not_mem_progRRegs_of_regsBelow`.

**Memory** (addresses are taken from natural registers):

* `instrAddrReg`: the register holding the address of a load/store;
  `RunsWithin.wordsBounded_of_run`: every configuration reachable in a `RunsWithin` run is
  word-bounded; `RunsWithin.addr_le`, `RunsWithin.input_index_le`: every memory address and every
  input index used is `≤ W`;
* `RunsWithin.mem_zero_of_lt`: natural and real memory cells at addresses `> W` stay `0`
  throughout the run, so at most `W + 1` cells of each memory are ever nonzero.

**Input and output storage** (the input is not part of `Config`; the output is write-only):

* `step_eq_of_input_agree`: a step depends on the input only through `n` and the one coordinate
  named by a `readX`/`readY` at the program counter;
* `emitted`, `step_output_eq`, `step_setOutput`: the output is append-only and never read: the
  rest of the configuration evolves independently of it.

**Word size**: `size_le_of_le_mul` : `v ≤ K * (n + 1) → Nat.size v ≤ Nat.size K + Nat.size (n + 1)`,
i.e. natural words have `O(log n)` bits.
-/

namespace Chazelle

namespace Hardening

@[expose] public section

open Machine

/-! ### Register names -/

/-- The natural registers named (read or written) by an instruction. -/
def instrNRegs : Instr → List ℕ
  | .halt => []
  | .inputSize r => [r]
  | .constN r _ => [r]
  | .copyN r a => [r, a]
  | .addN r a b => [r, a, b]
  | .subN r a b => [r, a, b]
  | .loadN r a => [r, a]
  | .storeN a r => [a, r]
  | .constR _ _ => []
  | .copyR _ _ => []
  | .addR _ _ _ => []
  | .subR _ _ _ => []
  | .mulR _ _ _ => []
  | .divR _ _ _ => []
  | .loadR _ a => [a]
  | .storeR a _ => [a]
  | .readX _ a => [a]
  | .readY _ a => [a]
  | .jump _ => []
  | .brLtN a b _ => [a, b]
  | .brLtR _ _ _ => []
  | .emit a b c => [a, b, c]

/-- The real registers named (read or written) by an instruction. -/
def instrRRegs : Instr → List ℕ
  | .halt => []
  | .inputSize _ => []
  | .constN _ _ => []
  | .copyN _ _ => []
  | .addN _ _ _ => []
  | .subN _ _ _ => []
  | .loadN _ _ => []
  | .storeN _ _ => []
  | .constR r _ => [r]
  | .copyR r a => [r, a]
  | .addR r a b => [r, a, b]
  | .subR r a b => [r, a, b]
  | .mulR r a b => [r, a, b]
  | .divR r a b => [r, a, b]
  | .loadR r _ => [r]
  | .storeR _ r => [r]
  | .readX r _ => [r]
  | .readY r _ => [r]
  | .jump _ => []
  | .brLtN _ _ _ => []
  | .brLtR a b _ => [a, b]
  | .emit _ _ _ => []

/-- All natural register names occurring in a program. -/
def progNRegs (prog : Program) : List ℕ := prog.flatMap instrNRegs

/-- All real register names occurring in a program. -/
def progRRegs (prog : Program) : List ℕ := prog.flatMap instrRRegs

/-- Static register check: every register name of the program is below `R`. -/
def regsBelow (R : ℕ) (prog : Program) : Bool :=
  prog.all fun ins => (instrNRegs ins).all (· < R) && (instrRRegs ins).all (· < R)

section regs
variable {prog : Program} {P : Polygon}

theorem mem_progNRegs {j : ℕ} : j ∈ progNRegs prog ↔ ∃ ins ∈ prog, j ∈ instrNRegs ins := by
  simp [progNRegs]

theorem mem_progRRegs {j : ℕ} : j ∈ progRRegs prog ↔ ∃ ins ∈ prog, j ∈ instrRRegs ins := by
  simp [progRRegs]

/-- A fixed program names only finitely many natural registers. -/
theorem accessedNRegs_finite (prog : Program) :
    {j | ∃ ins ∈ prog, j ∈ instrNRegs ins}.Finite :=
  (progNRegs prog).finite_toSet.subset fun _ hj => mem_progNRegs.mpr hj

/-- A fixed program names only finitely many real registers. -/
theorem accessedRRegs_finite (prog : Program) :
    {j | ∃ ins ∈ prog, j ∈ instrRRegs ins}.Finite :=
  (progRRegs prog).finite_toSet.subset fun _ hj => mem_progRRegs.mpr hj

theorem not_mem_progNRegs_of_regsBelow {R j : ℕ} (h : regsBelow R prog = true) (hj : R ≤ j) :
    j ∉ progNRegs prog := by
  intro hm
  obtain ⟨ins, hins, hjm⟩ := mem_progNRegs.mp hm
  have := List.all_eq_true.mp h ins hins
  rw [Bool.and_eq_true, List.all_eq_true] at this
  have := this.1 j hjm
  simp at this; omega

theorem not_mem_progRRegs_of_regsBelow {R j : ℕ} (h : regsBelow R prog = true) (hj : R ≤ j) :
    j ∉ progRRegs prog := by
  intro hm
  obtain ⟨ins, hins, hjm⟩ := mem_progRRegs.mp hm
  have := List.all_eq_true.mp h ins hins
  rw [Bool.and_eq_true, List.all_eq_true, List.all_eq_true] at this
  have := this.2 j hjm
  simp at this; omega

theorem nDest_mem_instrNRegs {ins : Instr} {r : ℕ} (h : ins.nDest = some r) :
    r ∈ instrNRegs ins := by
  cases ins <;> simp_all [Instr.nDest, instrNRegs]

theorem rDest_mem_instrRRegs {ins : Instr} {r : ℕ} (h : ins.rDest = some r) :
    r ∈ instrRRegs ins := by
  cases ins <;> simp_all [Instr.rDest, instrRRegs]

theorem mem_of_fetch {c : Config} {ins : Instr} (h : prog[c.pc]? = some ins) : ins ∈ prog :=
  List.mem_of_getElem? h

/-- A natural register that no instruction of the program writes keeps its value. -/
theorem run_nreg_eq_of_never_written {j : ℕ} (hj : ∀ ins ∈ prog, ins.nDest ≠ some j) :
    ∀ {i : ℕ} {c c' : Config}, run prog P i c = some c' → c'.nreg j = c.nreg j
  | 0, c, c', h => by cases Option.some.inj h; rfl
  | i + 1, c, c', h => by
    rw [run_succ, Option.bind_eq_some_iff] at h
    obtain ⟨c₁, h1, h2⟩ := h
    rw [run_nreg_eq_of_never_written hj h2]
    rcases hp : prog[c.pc]? with _ | ins
    · rw [step_none_of_none hp] at h1; cases h1
    · exact step_nreg_frame hp h1 (hj ins (mem_of_fetch hp))

/-- A real register that no instruction of the program writes keeps its value. -/
theorem run_rreg_eq_of_never_written {j : ℕ} (hj : ∀ ins ∈ prog, ins.rDest ≠ some j) :
    ∀ {i : ℕ} {c c' : Config}, run prog P i c = some c' → c'.rreg j = c.rreg j
  | 0, c, c', h => by cases Option.some.inj h; rfl
  | i + 1, c, c', h => by
    rw [run_succ, Option.bind_eq_some_iff] at h
    obtain ⟨c₁, h1, h2⟩ := h
    rw [run_rreg_eq_of_never_written hj h2]
    rcases hp : prog[c.pc]? with _ | ins
    · rw [step_none_of_none hp] at h1; cases h1
    · exact step_rreg_frame hp h1 (hj ins (mem_of_fetch hp))

/-- **Registers never written stay `0`** (natural registers). -/
theorem nreg_zero_of_never_written {j i : ℕ} {c : Config}
    (hj : ∀ ins ∈ prog, ins.nDest ≠ some j) (h : run prog P i initConfig = some c) :
    c.nreg j = 0 :=
  run_nreg_eq_of_never_written hj h

/-- **Registers never written stay `0`** (real registers). -/
theorem rreg_zero_of_never_written {j i : ℕ} {c : Config}
    (hj : ∀ ins ∈ prog, ins.rDest ≠ some j) (h : run prog P i initConfig = some c) :
    c.rreg j = 0 :=
  run_rreg_eq_of_never_written hj h

/-- Natural registers not named by the program stay `0`. -/
theorem nreg_zero_of_not_mem {j i : ℕ} {c : Config} (hj : j ∉ progNRegs prog)
    (h : run prog P i initConfig = some c) : c.nreg j = 0 :=
  nreg_zero_of_never_written (fun ins hins hd =>
    hj (mem_progNRegs.mpr ⟨ins, hins, nDest_mem_instrNRegs hd⟩)) h

/-- Real registers not named by the program stay `0`. -/
theorem rreg_zero_of_not_mem {j i : ℕ} {c : Config} (hj : j ∉ progRRegs prog)
    (h : run prog P i initConfig = some c) : c.rreg j = 0 :=
  rreg_zero_of_never_written (fun ins hins hd =>
    hj (mem_progRRegs.mpr ⟨ins, hins, rDest_mem_instrRRegs hd⟩)) h

/-- **An unnamed natural register is never read**: changing it before a step changes nothing
else. -/
theorem step_upd_nreg {c : Config} {j : ℕ} {ins : Instr} (hp : prog[c.pc]? = some ins)
    (hj : j ∉ instrNRegs ins) (v : ℕ) :
    step prog P { c with nreg := upd c.nreg j v } =
      (step prog P c).map (fun c' => { c' with nreg := upd c'.nreg j v }) := by
  cases c with
  | mk pc nreg rreg nmem rmem output =>
  simp only at hp
  cases ins <;> simp only [instrNRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hj <;>
    simp only [step, hp, Option.map_some, Option.map_none]
  all_goals try simp only [@eq_comm _ j] at hj
  all_goals first
    | rfl
    | (split_ifs <;> simp_all)
    | simp_all [upd_upd_comm]

/-- **An unnamed real register is never read**: changing it before a step changes nothing
else. -/
theorem step_upd_rreg {c : Config} {j : ℕ} {ins : Instr} (hp : prog[c.pc]? = some ins)
    (hj : j ∉ instrRRegs ins) (v : ℝ) :
    step prog P { c with rreg := upd c.rreg j v } =
      (step prog P c).map (fun c' => { c' with rreg := upd c'.rreg j v }) := by
  cases c with
  | mk pc nreg rreg nmem rmem output =>
  simp only at hp
  cases ins <;> simp only [instrRRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hj <;>
    simp only [step, hp, Option.map_some, Option.map_none]
  all_goals try simp only [@eq_comm _ j] at hj
  all_goals first
    | rfl
    | (split_ifs <;> simp_all [upd_upd_comm])
    | simp_all [upd_upd_comm]

/-- Run-level non-interference for an unnamed natural register. -/
theorem run_upd_nreg {j : ℕ} (hj : j ∉ progNRegs prog) (v : ℕ) :
    ∀ (i : ℕ) (c : Config), run prog P i { c with nreg := upd c.nreg j v } =
      (run prog P i c).map (fun c' => { c' with nreg := upd c'.nreg j v })
  | 0, c => rfl
  | i + 1, c => by
    rw [run_succ, run_succ]
    rcases hp : prog[c.pc]? with _ | ins
    · rw [step_none_of_none hp, step_none_of_none (c := { c with nreg := upd c.nreg j v }) hp]
      rfl
    · have hj' : j ∉ instrNRegs ins := fun hm =>
        hj (mem_progNRegs.mpr ⟨ins, mem_of_fetch hp, hm⟩)
      rw [step_upd_nreg hp hj' v]
      rcases step prog P c with _ | c₁
      · rfl
      · exact run_upd_nreg hj v i c₁

/-- Run-level non-interference for an unnamed real register. -/
theorem run_upd_rreg {j : ℕ} (hj : j ∉ progRRegs prog) (v : ℝ) :
    ∀ (i : ℕ) (c : Config), run prog P i { c with rreg := upd c.rreg j v } =
      (run prog P i c).map (fun c' => { c' with rreg := upd c'.rreg j v })
  | 0, c => rfl
  | i + 1, c => by
    rw [run_succ, run_succ]
    rcases hp : prog[c.pc]? with _ | ins
    · rw [step_none_of_none hp, step_none_of_none (c := { c with rreg := upd c.rreg j v }) hp]
      rfl
    · have hj' : j ∉ instrRRegs ins := fun hm =>
        hj (mem_progRRegs.mpr ⟨ins, mem_of_fetch hp, hm⟩)
      rw [step_upd_rreg hp hj' v]
      rcases step prog P c with _ | c₁
      · rfl
      · exact run_upd_rreg hj v i c₁

end regs

/-! ### Memory addresses -/

/-- The natural register whose value is the memory address used by a load or store. -/
def instrAddrReg : Instr → Option ℕ
  | .loadN _ a => some a
  | .storeN a _ => some a
  | .loadR _ a => some a
  | .storeR a _ => some a
  | _ => none

/-- The natural register whose value is the input vertex number read by `readX`/`readY`. -/
def instrInputReg : Instr → Option ℕ
  | .readX _ a => some a
  | .readY _ a => some a
  | _ => none

section memory
variable {prog : Program} {P : Polygon} {W : ℕ}

/-- Every configuration reachable from `initConfig` in a run satisfying `RunsWithin` is
word-bounded (reachable configurations are exactly those of the run). -/
theorem RunsWithin.wordsBounded_of_run {steps : ℕ} {out : List Polygon.Triangle}
    (h : RunsWithin prog P W steps out) {i : ℕ} {c : Config}
    (hc : run prog P i initConfig = some c) : WordsBounded W c := by
  obtain ⟨k, -, hb, e, he, hh, -⟩ := h
  have hik : i ≤ k := by
    by_contra hik
    rw [run_none_after_halt he hh (by omega)] at hc; cases hc
  obtain ⟨c', hc', hw⟩ := hb i hik
  rw [hc] at hc'; cases Option.some.inj hc'
  exact hw

/-- **Every data-memory address accessed is `≤ W`.** -/
theorem RunsWithin.addr_le {steps : ℕ} {out : List Polygon.Triangle}
    (h : RunsWithin prog P W steps out) {i : ℕ} {c : Config}
    (hc : run prog P i initConfig = some c) {ins : Instr} (_hp : prog[c.pc]? = some ins) {a : ℕ}
    (_ha : instrAddrReg ins = some a) : c.nreg a ≤ W :=
  (RunsWithin.wordsBounded_of_run h hc).1 a

/-- Every input vertex number read is `≤ W`. -/
theorem RunsWithin.input_index_le {steps : ℕ} {out : List Polygon.Triangle}
    (h : RunsWithin prog P W steps out) {i : ℕ} {c : Config}
    (hc : run prog P i initConfig = some c) {ins : Instr} (_hp : prog[c.pc]? = some ins) {a : ℕ}
    (_ha : instrInputReg ins = some a) : c.nreg a ≤ W :=
  (RunsWithin.wordsBounded_of_run h hc).1 a

/-- A step from a word-bounded configuration does not touch memory cells above `W`. -/
theorem step_mem_of_lt {c c' : Config} (hw : WordsBounded W c) (h : step prog P c = some c')
    {a : ℕ} (ha : W < a) : c'.nmem a = c.nmem a ∧ c'.rmem a = c.rmem a := by
  rcases hp : prog[c.pc]? with _ | ins
  · rw [step_none_of_none hp] at h; cases h
  · cases ins <;> simp only [step, hp, Option.some.injEq] at h
    case storeN x r =>
      subst h
      have := hw.1 x
      exact ⟨upd_other _ _ _ (by omega), rfl⟩
    case storeR x r =>
      subst h
      have := hw.1 x
      exact ⟨rfl, upd_other _ _ _ (by omega)⟩
    all_goals first
      | (subst h; exact ⟨rfl, rfl⟩)
      | (split at h
         · cases h
         · cases h; exact ⟨rfl, rfl⟩)
      | (exfalso; revert h; simp)

/-- If every reachable configuration is word-bounded, memory cells above `W` stay `0`. -/
theorem mem_zero_of_lt (hwb : ∀ i c, run prog P i initConfig = some c → WordsBounded W c) :
    ∀ (i : ℕ) (c : Config), run prog P i initConfig = some c →
      ∀ a, W < a → c.nmem a = 0 ∧ c.rmem a = 0
  | 0, c, h, a, _ => by cases Option.some.inj h; exact ⟨rfl, rfl⟩
  | i + 1, c, h, a, ha => by
    rw [run_succ_right, Option.bind_eq_some_iff] at h
    obtain ⟨c₁, h1, h2⟩ := h
    obtain ⟨e1, e2⟩ := step_mem_of_lt (hwb i c₁ h1) h2 ha
    obtain ⟨z1, z2⟩ := mem_zero_of_lt hwb i c₁ h1 a ha
    exact ⟨e1.trans z1, e2.trans z2⟩

/-- **Memory outside `[0, W]` stays zero** throughout a run satisfying `RunsWithin … W …`. -/
theorem RunsWithin.mem_zero_of_lt {steps : ℕ} {out : List Polygon.Triangle}
    (h : RunsWithin prog P W steps out) {i : ℕ} {c : Config}
    (hc : run prog P i initConfig = some c) {a : ℕ} (ha : W < a) :
    c.nmem a = 0 ∧ c.rmem a = 0 :=
  Hardening.mem_zero_of_lt (fun _ _ hc' => RunsWithin.wordsBounded_of_run h hc') i c hc a ha

/-- Consequently, at most `W + 1` natural memory cells and `W + 1` real memory cells are ever
nonzero: their addresses lie in `Finset.range (W + 1)`. -/
theorem RunsWithin.mem_support_subset {steps : ℕ} {out : List Polygon.Triangle}
    (h : RunsWithin prog P W steps out) {i : ℕ} {c : Config}
    (hc : run prog P i initConfig = some c) :
    {a | c.nmem a ≠ 0} ⊆ ↑(Finset.range (W + 1)) ∧ {a | c.rmem a ≠ 0} ⊆ ↑(Finset.range (W + 1)) := by
  constructor
  · intro a ha
    simp only [Finset.coe_range, Set.mem_Iio]
    by_contra hlt
    exact ha (RunsWithin.mem_zero_of_lt h hc (by omega)).1
  · intro a ha
    simp only [Finset.coe_range, Set.mem_Iio]
    by_contra hlt
    exact ha (RunsWithin.mem_zero_of_lt h hc (by omega)).2

end memory

/-! ### Input and output storage -/

/-- The triangles appended to the output by the step at `c` (empty unless `emit`). -/
def emitted (prog : Program) (c : Config) : List Polygon.Triangle :=
  match prog[c.pc]? with
  | some (.emit a b d) => [(c.nreg a, c.nreg b, c.nreg d)]
  | _ => []

section io
variable {prog : Program}

/-- **Input access.**  A step depends on the input only through `n` and the single coordinate
named by a `readX`/`readY` at the program counter: the input is a read-only random-access
interface, not part of the configuration. -/
theorem step_eq_of_input_agree {P Q : Polygon} {c : Config} (hn : P.n = Q.n)
    (hx : ∀ r a, prog[c.pc]? = some (.readX r a) → (P.vtx (c.nreg a)).1 = (Q.vtx (c.nreg a)).1)
    (hy : ∀ r a, prog[c.pc]? = some (.readY r a) → (P.vtx (c.nreg a)).2 = (Q.vtx (c.nreg a)).2) :
    step prog P c = step prog Q c := by
  rcases hp : prog[c.pc]? with _ | ins
  · rw [step_none_of_none hp, step_none_of_none hp]
  · cases ins <;> simp only [step, hp]
    case inputSize r => rw [hn]
    case readX r a => rw [hx r a hp]
    case readY r a => rw [hy r a hp]

/-- **Output is append-only.** -/
theorem step_output_eq {P : Polygon} {c c' : Config} (h : step prog P c = some c') :
    c'.output = c.output ++ emitted prog c := by
  rcases hp : prog[c.pc]? with _ | ins
  · rw [step_none_of_none hp] at h; cases h
  · cases ins <;> simp only [step, hp, Option.some.injEq] at h <;> simp only [emitted, hp]
    all_goals first
      | (subst h; simp)
      | (split at h
         · cases h
         · cases h; simp)
      | (exfalso; revert h; simp)

/-- **Output is write-only**: the current output is never read; replacing it by `o` before a step
replaces it by `o ++ emitted prog c` afterwards and changes nothing else. -/
theorem step_setOutput {P : Polygon} (c : Config) (o : List Polygon.Triangle) :
    step prog P { c with output := o } =
      (step prog P c).map (fun c' => { c' with output := o ++ emitted prog c }) := by
  cases c with
  | mk pc nreg rreg nmem rmem output =>
  rcases hp : prog[pc]? with _ | ins
  · simp [step, hp]
  · cases ins <;> simp only [step, hp, emitted, Option.map_some, List.append_nil]
    all_goals first
      | rfl
      | (split_ifs <;> rfl)

end io

/-! ### Word size -/

/-- **Logarithmic word size.**  A natural value bounded by `K * (n + 1)` has bit length at most
`Nat.size K + Nat.size (n + 1)`; for fixed `K` this is `O(log n)`. -/
theorem size_le_of_le_mul {v K n : ℕ} (hv : v ≤ K * (n + 1)) :
    Nat.size v ≤ Nat.size K + Nat.size (n + 1) := by
  rw [Nat.size_le, pow_add]
  exact lt_of_le_of_lt hv (Nat.mul_lt_mul'' (Nat.lt_size_self K) (Nat.lt_size_self (n + 1)))

/-- Every natural register and memory value of a run within word budget `K * (n + 1)` has bit
length at most `Nat.size K + Nat.size (n + 1)`. -/
theorem RunsWithin.size_le {prog : Program} {P : Polygon} {K steps : ℕ}
    {out : List Polygon.Triangle} (h : RunsWithin prog P (K * (P.n + 1)) steps out) {i : ℕ}
    {c : Config} (hc : run prog P i initConfig = some c) :
    (∀ r, Nat.size (c.nreg r) ≤ Nat.size K + Nat.size (P.n + 1)) ∧
      (∀ a, Nat.size (c.nmem a) ≤ Nat.size K + Nat.size (P.n + 1)) := by
  have hw := RunsWithin.wordsBounded_of_run h hc
  exact ⟨fun r => size_le_of_le_mul (hw.1 r), fun a => size_le_of_le_mul (hw.2 a)⟩

end

end Hardening

end Chazelle
