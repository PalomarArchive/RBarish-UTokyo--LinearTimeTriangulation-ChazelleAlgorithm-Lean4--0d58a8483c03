module

public import Chazelle.Exec.Simulation

/-!
# An executable exact-rational interpreter with a simulation theorem

The real RAM of `Chazelle/Spec.lean` (`Chazelle.step`, `Chazelle.run`) works over `ℝ` and is
therefore noncomputable.  This file packages the computable exact-rational interpreter of
`Chazelle/Exec/Interp.lean` behind the interface described in
`docs/hardening/rational-interpreter.md`, and proves that it agrees *step for step* with the
real-machine semantics after embedding `ℚ ↪ ℝ`.

## Interface

* `QPolygon` (a structure with `vertices : List (ℚ × ℚ)`) and the embedding
  `QPolygon.toPolygon : QPolygon → Polygon` (coordinatewise cast to `ℝ`).
* `QConfig` (`= Chazelle.Exec.QConfig`): program counter, natural registers, rational registers,
  natural memory, rational memory (each a `Std.HashMap` whose absent keys read as `0`, looked up
  by `QConfig.nr`, `QConfig.rr`, `QConfig.nm`, `QConfig.rm`), and the output list.
  `toConfig : QConfig → Config` is the embedding (natural parts and output unchanged, rational
  parts cast to `ℝ`); `qinit` is the initial configuration.
* `qstep prog P c : Option QConfig`: one instruction; `none` exactly when `step` is `none`
  (program counter out of range, `halt`, division by zero).
* `qrun prog P k c`: exactly `k` instructions (the analogue of `Chazelle.run`); the program
  and the input are converted to arrays once, for constant-time lookups.
* `qexec prog P fuel : Option (ℕ × List Triangle)`: the fuel-bounded run from `qinit`;
  `some (k, out)` when the run reaches `halt` after exactly `k ≤ fuel` executed instructions,
  having emitted `out`; `none` on a fault or when `fuel` instructions did not reach `halt`.
* `qAtHalt prog c : Bool`: the current instruction is `halt`.

All of these are computable `def`s (`toPolygon` and `toConfig` are proof-level embeddings
into `ℝ` and are necessarily noncomputable).

## Simulation theorems

* `step_toConfig`: `step prog P.toPolygon (toConfig c) = (qstep prog P c).map toConfig`;
* `run_toConfig`: `run prog P.toPolygon k (toConfig c) = (qrun prog P k c).map toConfig`;
* `atHalt_toConfig`: `AtHalt prog (toConfig c) ↔ qAtHalt prog c = true`;
* `wordsBounded_toConfig`, `toConfig_nreg`, `toConfig_nmem`: the natural parts are identical,
  so word bounds are preserved and reflected;
* `qexec_sound`, `qexec_complete`, `qexec_eq_some_iff`, `qexec_eq_none_iff`: `qexec` reports
  exactly the halting real runs (instruction count and output) on the embedded polygon.

The native running time of this interpreter (hash-map operations, list appends, arbitrary
precision rational arithmetic) is **not** the real-RAM instruction count; the instruction count
is the number `k` that `qexec` returns.  See `docs/hardening/rational-interpreter.md`.
-/

namespace Chazelle

namespace Hardening

namespace Rational

open Std Exec

@[expose] public section

/-! ## Rational polygons -/

/-- A polygon with rational vertex coordinates, in boundary order. -/
structure QPolygon where
  /-- The vertex list `v₀, v₁, …, vₙ₋₁`. -/
  vertices : List (ℚ × ℚ)

namespace QPolygon

/-- The number of vertices. -/
def n (P : QPolygon) : ℕ := P.vertices.length

/-- Total vertex lookup (the origin out of range), as `Polygon.vtx`. -/
def vtx (P : QPolygon) (i : ℕ) : ℚ × ℚ := P.vertices.getD i (0, 0)

/-- The embedding into the real plane: every coordinate is cast `ℚ → ℝ`. -/
noncomputable def toPolygon (P : QPolygon) : Polygon :=
  ⟨P.vertices.map fun p => ((p.1 : ℝ), (p.2 : ℝ))⟩

theorem toPolygon_eq_castPoly (P : QPolygon) : P.toPolygon = castPoly P.vertices := rfl

@[simp] theorem toPolygon_n (P : QPolygon) : P.toPolygon.n = P.n := by
  simp [toPolygon, Polygon.n, n]

/-- Vertex lookup commutes with the embedding (including the out-of-range origin). -/
@[simp] theorem toPolygon_vtx (P : QPolygon) (i : ℕ) :
    P.toPolygon.vtx i = (((P.vtx i).1 : ℝ), ((P.vtx i).2 : ℝ)) := by
  rw [toPolygon_eq_castPoly, castPoly_vtx]; rfl

end QPolygon

/-! ## Rational configurations -/

/-- A rational machine configuration: `Chazelle.Exec.QConfig` (hash-map register files and
memories with default `0`, program counter, output list). -/
abbrev QConfig : Type := Exec.QConfig

/-- The initial rational configuration. -/
def qinit : QConfig := initQConfig

theorem qinit_eq : qinit = initQConfig := rfl

/-- The embedding of a rational configuration into a real one. -/
noncomputable def toConfig (c : QConfig) : Config := castConfig c

@[simp] theorem toConfig_pc (c : QConfig) : (toConfig c).pc = c.pc := rfl

@[simp] theorem toConfig_nreg (c : QConfig) (r : ℕ) : (toConfig c).nreg r = c.nr r := rfl

@[simp] theorem toConfig_nmem (c : QConfig) (a : ℕ) : (toConfig c).nmem a = c.nm a := rfl

@[simp] theorem toConfig_rreg (c : QConfig) (r : ℕ) : (toConfig c).rreg r = (c.rr r : ℝ) := rfl

@[simp] theorem toConfig_rmem (c : QConfig) (a : ℕ) : (toConfig c).rmem a = (c.rm a : ℝ) := rfl

@[simp] theorem toConfig_output (c : QConfig) : (toConfig c).output = c.output := rfl

/-- The initial configurations correspond. -/
@[simp] theorem toConfig_qinit : toConfig qinit = initConfig := castConfig_init

/-- The embedding is injective: a rational configuration is determined (up to the
representation of its hash maps) by its image.  Precisely, two rational configurations with
the same image agree on every lookup. -/
theorem toConfig_inj_lookup {c d : QConfig} (h : toConfig c = toConfig d) :
    c.pc = d.pc ∧ (∀ r, c.nr r = d.nr r) ∧ (∀ r, c.rr r = d.rr r) ∧ (∀ a, c.nm a = d.nm a) ∧
      (∀ a, c.rm a = d.rm a) ∧ c.output = d.output := by
  refine ⟨congrArg Config.pc h, fun r => congrFun (congrArg Config.nreg h) r, fun r => ?_,
    fun a => congrFun (congrArg Config.nmem h) a, fun a => ?_, congrArg Config.output h⟩
  · have := congrFun (congrArg Config.rreg h) r
    simp only [toConfig_rreg] at this
    exact_mod_cast this
  · have := congrFun (congrArg Config.rmem h) a
    simp only [toConfig_rmem] at this
    exact_mod_cast this

/-! ## The interpreter -/

/-- One instruction of `prog` on the rational input `P` (`none` on a fault or at `halt`,
exactly like `Chazelle.step`). -/
def qstep (prog : Program) (P : QPolygon) (c : QConfig) : Option QConfig :=
  stepQ prog P.vertices c

/-- Exactly `k` instructions (the analogue of `Chazelle.run`).  The program and the input are
converted to arrays once, for constant-time lookups. -/
def qrun (prog : Program) (P : QPolygon) (k : ℕ) (c : QConfig) : Option QConfig :=
  let progA := prog.toArray
  let PA := P.vertices.toArray
  runSteps (fun i => progA[i]?) PA.size (fun i => PA.getD i (0, 0)) k c

/-- Whether the current instruction of `c` is `halt`. -/
def qAtHalt (prog : Program) (c : QConfig) : Bool :=
  isHaltAt (listFetch prog) c

/-- The fuel-bounded run of `prog` on `P` from the initial configuration: `some (k, out)` when
it reaches `halt` after exactly `k ≤ fuel` executed instructions, having emitted `out`;
`none` on a fault or when the fuel runs out first.  (`RunsWithin` charges `k + 1` steps for
such a run: one per executed instruction plus one for the final `halt`.) -/
def qexec (prog : Program) (P : QPolygon) (fuel : ℕ) : Option (ℕ × List Polygon.Triangle) :=
  (runQ prog P.vertices fuel).map fun r => (r.2, r.1.output)

/-- The array-based `qrun` is the list-based `runStepsQ`. -/
theorem qrun_eq_runStepsQ (prog : Program) (P : QPolygon) (k : ℕ) (c : QConfig) :
    qrun prog P k c = runStepsQ prog P.vertices k c := by
  have h1 : (fun i => prog.toArray[i]?) = listFetch prog := by
    funext i; simp [listFetch]
  have h2 : (fun i => P.vertices.toArray.getD i (0, 0)) = listVtx P.vertices := by
    funext i; simp [listVtx, Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD]
  simp only [qrun, List.size_toArray, h1, h2, runStepsQ]

@[simp] theorem qrun_zero (prog : Program) (P : QPolygon) (c : QConfig) :
    qrun prog P 0 c = some c := by
  rw [qrun_eq_runStepsQ]; rfl

theorem qrun_succ (prog : Program) (P : QPolygon) (k : ℕ) (c : QConfig) :
    qrun prog P (k + 1) c = (qstep prog P c).bind (qrun prog P k) := by
  have : qrun prog P k = runStepsQ prog P.vertices k := by
    funext c; exact qrun_eq_runStepsQ prog P k c
  rw [qrun_eq_runStepsQ, this]; rfl

/-! ## Simulation -/

/-- **One-step simulation.**  On rational data the real machine step is the embedding of the
rational interpreter step, faults (bad program counter, `halt`, division by zero) included. -/
theorem step_toConfig (prog : Program) (P : QPolygon) (c : QConfig) :
    step prog P.toPolygon (toConfig c) = (qstep prog P c).map toConfig :=
  step_castConfig prog P.vertices c

/-- **Multi-step simulation.** -/
theorem run_toConfig (prog : Program) (P : QPolygon) (k : ℕ) (c : QConfig) :
    run prog P.toPolygon k (toConfig c) = (qrun prog P k c).map toConfig := by
  rw [qrun_eq_runStepsQ]; exact run_castConfig prog P.vertices k c

/-- Runs from the initial configuration correspond. -/
theorem run_init_toConfig (prog : Program) (P : QPolygon) (k : ℕ) :
    run prog P.toPolygon k initConfig = (qrun prog P k qinit).map toConfig := by
  rw [← toConfig_qinit, run_toConfig]

/-- A real run from an embedded configuration comes from a rational run. -/
theorem exists_qrun_of_run {prog : Program} {P : QPolygon} {k : ℕ} {c : QConfig} {c' : Config}
    (h : run prog P.toPolygon k (toConfig c) = some c') :
    ∃ cq, qrun prog P k c = some cq ∧ toConfig cq = c' := by
  rw [run_toConfig, Option.map_eq_some_iff] at h
  exact h

/-- Faults correspond: the real run faults (or stops at `halt`) exactly when the rational
one does. -/
theorem run_toConfig_eq_none_iff {prog : Program} {P : QPolygon} {k : ℕ} {c : QConfig} :
    run prog P.toPolygon k (toConfig c) = none ↔ qrun prog P k c = none := by
  rw [run_toConfig, Option.map_eq_none_iff]

/-- `AtHalt` is decided by `qAtHalt`. -/
theorem atHalt_toConfig (prog : Program) (c : QConfig) :
    AtHalt prog (toConfig c) ↔ qAtHalt prog c = true := by
  unfold AtHalt qAtHalt isHaltAt listFetch
  simp only [toConfig_pc]
  split <;> simp_all

/-- **Word bounds are preserved and reflected.**  The natural registers and natural memory
of `toConfig c` are those of `c`. -/
theorem wordsBounded_toConfig (W : ℕ) (c : QConfig) :
    WordsBounded W (toConfig c) ↔ QWordsBounded W c := Iff.rfl

/-! ## The fuel-bounded executor -/

/-- **Soundness of `qexec`.**  If `qexec prog P fuel = some (k, out)`, then the real machine on
`P.toPolygon` executes exactly `k ≤ fuel` instructions from `initConfig` without faulting, sits
at `halt`, and has emitted `out`. -/
theorem qexec_sound {prog : Program} {P : QPolygon} {fuel k : ℕ} {out : List Polygon.Triangle}
    (h : qexec prog P fuel = some (k, out)) :
    k ≤ fuel ∧ ∃ c, run prog P.toPolygon k initConfig = some c ∧ AtHalt prog c ∧
      c.output = out := by
  unfold qexec at h
  rw [Option.map_eq_some_iff] at h
  obtain ⟨⟨cq, k'⟩, hq, he⟩ := h
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  exact ⟨(runQ_spec hq).1, runQ_sound hq⟩

/-- **Completeness of `qexec`.**  If the real machine on `P.toPolygon` reaches `halt` after
exactly `k` instructions, then `qexec` with any fuel `≥ k` reports `(k, c.output)`. -/
theorem qexec_complete {prog : Program} {P : QPolygon} {fuel k : ℕ} {c : Config}
    (h : run prog P.toPolygon k initConfig = some c) (hh : AtHalt prog c) (hk : k ≤ fuel) :
    qexec prog P fuel = some (k, c.output) := by
  obtain ⟨cq, h1, h2⟩ := runQ_complete h hh hk
  simp [qexec, h1, ← h2]

/-- **`qexec` characterises halting real runs.** -/
theorem qexec_eq_some_iff {prog : Program} {P : QPolygon} {fuel k : ℕ}
    {out : List Polygon.Triangle} :
    qexec prog P fuel = some (k, out) ↔
      k ≤ fuel ∧ ∃ c, run prog P.toPolygon k initConfig = some c ∧ AtHalt prog c ∧
        c.output = out := by
  refine ⟨qexec_sound, ?_⟩
  rintro ⟨hk, c, h, hh, rfl⟩
  exact qexec_complete h hh hk

/-- `qexec` fails exactly when the real machine does not reach `halt` within `fuel`
instructions (it faults, or is still running). -/
theorem qexec_eq_none_iff {prog : Program} {P : QPolygon} {fuel : ℕ} :
    qexec prog P fuel = none ↔
      ∀ k, k ≤ fuel → ∀ c, run prog P.toPolygon k initConfig = some c → ¬ AtHalt prog c := by
  constructor
  · intro h k hk c hr hh
    rw [qexec_complete hr hh hk] at h
    cases h
  · intro h
    cases hq : qexec prog P fuel with
    | none => rfl
    | some r =>
      obtain ⟨k, out⟩ := r
      obtain ⟨hk, c, hr, hh, -⟩ := qexec_sound hq
      exact absurd hh (h k hk c hr)

/-- The step count reported by `qexec` does not depend on the fuel (once it suffices). -/
theorem qexec_mono {prog : Program} {P : QPolygon} {fuel fuel' k : ℕ}
    {out : List Polygon.Triangle} (h : qexec prog P fuel = some (k, out)) (hf : fuel ≤ fuel') :
    qexec prog P fuel' = some (k, out) := by
  obtain ⟨hk, c, hr, hh, rfl⟩ := qexec_sound h
  exact qexec_complete hr hh (Nat.le_trans hk hf)

/-- **`RunsWithin` from an executed run** (natural-word bound supplied separately): if
`qexec prog P fuel = some (k, out)` and every configuration of the rational run satisfies the
word bound `W`, then `RunsWithin prog P.toPolygon W (k + 1) out`. -/
theorem runsWithin_of_qexec {prog : Program} {P : QPolygon} {fuel k W : ℕ}
    {out : List Polygon.Triangle} (h : qexec prog P fuel = some (k, out))
    (hW : ∀ i, i ≤ k → ∃ c, qrun prog P i qinit = some c ∧ QWordsBounded W c) :
    RunsWithin prog P.toPolygon W (k + 1) out := by
  obtain ⟨-, c, hr, hh, ho⟩ := qexec_sound h
  refine ⟨k, le_rfl, fun i hi => ?_, c, hr, hh, ho⟩
  obtain ⟨cq, h1, h2⟩ := hW i hi
  exact ⟨toConfig cq, by rw [run_init_toConfig, h1]; rfl, (wordsBounded_toConfig W cq).2 h2⟩

end

end Rational

end Hardening

end Chazelle
