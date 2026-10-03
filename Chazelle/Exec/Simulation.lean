module

public import Chazelle.Exec.Interp
public import Chazelle.Machine.Basic

/-!
# The rational interpreter simulates the real RAM

`castPoly : QPolygon → Polygon` and `castConfig : QConfig → Config` embed rational data into the
real semantics of `Chazelle/Spec.lean` (through the ordered-field embedding `ℚ → ℝ`; natural
words and outputs are unchanged).  The main results:

* `step_castConfig`: `step prog (castPoly Pq) (castConfig c) = (stepQ prog Pq c).map castConfig`
  (real comparisons agree with rational ones since the cast is an order embedding, and
  division by zero faults in both);
* `run_castConfig`: the same for any number of steps;
* `runQ_sound`: if the executable run `runQ prog Pq fuel` halts with `(cq, k)`, then the real
  machine on `castPoly Pq` executes exactly `k` instructions, sits at `halt`, and has emitted
  `cq.output`;
* `runQ_runsWithin`: with the maximal natural word `W` recorded along the run (computed by
  `runQW`), a halting rational run yields `RunsWithin prog (castPoly Pq) W (k + 1) cq.output`.
-/

namespace Chazelle

namespace Exec

open Std

@[expose] public section

/-- Embed a rational point into the real plane. -/
noncomputable def castPt (p : ℚ × ℚ) : Point := ((p.1 : ℝ), (p.2 : ℝ))

/-- Embed a rational polygon into the real plane. -/
noncomputable def castPoly (Pq : QPolygon) : Polygon := ⟨Pq.map castPt⟩

/-- Embed a rational configuration into a real one (absent keys read as `0`). -/
noncomputable def castConfig (c : QConfig) : Config where
  pc := c.pc
  nreg := fun i => c.nr i
  rreg := fun i => (c.rr i : ℝ)
  nmem := fun i => c.nm i
  rmem := fun i => (c.rm i : ℝ)
  output := c.output

/-- The embedded polygon has the same number of vertices. -/
@[simp] theorem castPoly_n (Pq : QPolygon) : (castPoly Pq).n = Pq.length := by
  simp [castPoly, Polygon.n]

/-- Vertex lookup commutes with the embedding (including the out-of-range origin). -/
@[simp] theorem castPoly_vtx (Pq : QPolygon) (i : ℕ) :
    (castPoly Pq).vtx i = castPt (listVtx Pq i) := by
  simp only [castPoly, Polygon.vtx, listVtx, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases Pq[i]? <;> simp [castPt]

@[simp] theorem castConfig_pc (c : QConfig) : (castConfig c).pc = c.pc := rfl

@[simp] theorem castConfig_output (c : QConfig) : (castConfig c).output = c.output := rfl

/-- The initial configurations correspond. -/
theorem castConfig_init : castConfig initQConfig = initConfig := by
  simp [castConfig, initQConfig, initConfig, QConfig.nr, QConfig.rr, QConfig.nm, QConfig.rm]

/-- Updating a hash-map register file agrees with `upd` on its default-`d` reading. -/
theorem upd_getD_insert {β γ : Type} (f : β → γ) (m : HashMap ℕ β) (r : ℕ) (v d : β) :
    upd (fun i => f (m.getD i d)) r (f v) = fun i => f ((m.insert r v).getD i d) := by
  funext j
  by_cases h : j = r
  · subst h; simp [upd]
  · have h' : (r == j) = false := by simpa [beq_iff_eq] using Ne.symm h
    simp [upd, h, HashMap.getD_insert, h']

/-- Natural-register form of `upd_getD_insert`. -/
theorem upd_nat (m : HashMap ℕ ℕ) (r v : ℕ) :
    upd (fun i => m.getD i 0) r v = fun i => (m.insert r v).getD i 0 :=
  upd_getD_insert id m r v 0

/-- Rational-register form of `upd_getD_insert`. -/
theorem upd_rat (m : HashMap ℕ ℚ) (r : ℕ) (v : ℚ) :
    upd (fun i => ((m.getD i 0 : ℚ) : ℝ)) r (v : ℝ) = fun i => (((m.insert r v).getD i 0 : ℚ) : ℝ) :=
  upd_getD_insert (fun q : ℚ => (q : ℝ)) m r v 0

/-- **One-step simulation.**  On rational data, the real machine step is the embedding of the
rational interpreter step (including faults). -/
theorem step_castConfig (prog : Program) (Pq : QPolygon) (c : QConfig) :
    step prog (castPoly Pq) (castConfig c) = (stepQ prog Pq c).map castConfig := by
  unfold step stepQ stepWith
  simp only [castConfig_pc, listFetch]
  cases prog[c.pc]? with
  | none => rfl
  | some ins =>
    cases ins with
    | halt => rfl
    | divR r a b =>
      by_cases hb : c.rr b = 0
      · have hb0 : c.rreg.getD b 0 = 0 := hb
        simp [castConfig, QConfig.rr, hb0]
      · have hb' : ((c.rreg.getD b 0 : ℚ) : ℝ) ≠ 0 := by simpa [QConfig.rr] using hb
        have := upd_rat c.rreg r (c.rr a / c.rr b)
        simp only [Rat.cast_div, QConfig.rr] at this
        simp only [QConfig.rr] at hb
        simp [castConfig, QConfig.nr, QConfig.rr, QConfig.nm, QConfig.rm, hb, hb', this]
    | brLtN a b l =>
      simp only [castConfig, QConfig.nr, Option.map_some]
      exact congrArg some (by congr 1)
    | brLtR a b l =>
      simp only [castConfig, QConfig.rr, Option.map_some, Rat.cast_lt]
      exact congrArg some (by congr 1)
    | _ =>
      simp [castConfig, QConfig.nr, QConfig.rr, QConfig.nm, QConfig.rm, castPt,
        upd_nat, ← upd_rat]

/-- **Multi-step simulation.**  The real run of `k` instructions is the embedding of the
rational run of `k` instructions. -/
theorem run_castConfig (prog : Program) (Pq : QPolygon) :
    ∀ (k : ℕ) (c : QConfig),
      run prog (castPoly Pq) k (castConfig c) = (runStepsQ prog Pq k c).map castConfig := by
  intro k
  induction k with
  | zero => intro c; rfl
  | succ k ih =>
    intro c
    simp only [run, runStepsQ, runSteps, step_castConfig]
    cases h : stepQ prog Pq c with
    | none => simp [stepQ] at h; simp [h]
    | some c' =>
      simp only [stepQ] at h
      simp [h, ih, runStepsQ]

/-- **Soundness of the executable interpreter.**  If the fuel-bounded rational run of `prog` on
`Pq` halts after `k` instructions in configuration `cq`, then the real machine on the embedded
polygon executes exactly `k` instructions without faulting, sits at `halt`, and has emitted the
same triangles. -/
theorem runQ_sound {prog : Program} {Pq : QPolygon} {fuel : ℕ} {cq : QConfig} {k : ℕ}
    (h : runQ prog Pq fuel = some (cq, k)) :
    ∃ c, run prog (castPoly Pq) k initConfig = some c ∧ AtHalt prog c ∧ c.output = cq.output := by
  obtain ⟨-, hr, hh⟩ := runQ_spec h
  refine ⟨castConfig cq, ?_, hh, rfl⟩
  rw [← castConfig_init, run_castConfig, hr]
  rfl

/-- The rational word bound is the real one under the embedding. -/
theorem wordsBounded_castConfig (W : ℕ) (c : QConfig) :
    WordsBounded W (castConfig c) ↔ QWordsBounded W c := Iff.rfl

/-- **`RunsWithin` from an executed run.**  If `runQW prog Pq fuel` halts with `(cq, k, w)`,
then on the embedded polygon `prog` satisfies `RunsWithin` with any word bound `W ≥ w`, any
step budget `S ≥ k + 1`, and output `cq.output`. -/
theorem runQW_runsWithin {prog : Program} {Pq : QPolygon} {fuel : ℕ} {cq : QConfig} {k w : ℕ}
    (h : runQW prog Pq fuel = some (cq, k, w)) {W S : ℕ} (hW : w ≤ W) (hS : k + 1 ≤ S) :
    RunsWithin prog (castPoly Pq) W S cq.output := by
  obtain ⟨-, hr, hh, hb⟩ := runQW_spec h
  refine ⟨k, hS, fun i hi => ?_, castConfig cq, ?_, hh, rfl⟩
  · obtain ⟨c'', h1, h2⟩ := hb i hi
    refine ⟨castConfig c'', ?_, (wordsBounded_castConfig W c'').2 ⟨fun r => ?_, fun a => ?_⟩⟩
    · rw [← castConfig_init, run_castConfig, h1]; rfl
    · exact Nat.le_trans (h2.1 r) hW
    · exact Nat.le_trans (h2.2 a) hW
  · rw [← castConfig_init, run_castConfig, hr]; rfl

/-- A real run from an embedded configuration comes from a rational run. -/
theorem runStepsQ_of_run {prog : Program} {Pq : QPolygon} {k : ℕ} {c : QConfig} {c' : Config}
    (h : run prog (castPoly Pq) k (castConfig c) = some c') :
    ∃ cq, runStepsQ prog Pq k c = some cq ∧ castConfig cq = c' := by
  rw [run_castConfig, Option.map_eq_some_iff] at h
  exact h

/-- **Completeness of the executable interpreter.**  If the real machine on the embedded
polygon reaches `halt` after exactly `k ≤ fuel` instructions, then `runQ` reports a halted run
with the same step count whose embedding is the real final configuration. -/
theorem runQ_complete {prog : Program} {Pq : QPolygon} {fuel k : ℕ} {c : Config}
    (h : run prog (castPoly Pq) k initConfig = some c) (hh : AtHalt prog c) (hk : k ≤ fuel) :
    ∃ cq, runQ prog Pq fuel = some (cq, k) ∧ castConfig cq = c := by
  rw [← castConfig_init] at h
  obtain ⟨cq, h1, rfl⟩ := runStepsQ_of_run h
  exact ⟨cq, runQ_of_runStepsQ hk h1 hh, rfl⟩

/-- Runs of the real machine that stop at `halt` are unique: same number of steps and same
final configuration. -/
theorem run_halt_unique {prog : Program} {P : Polygon} {c₀ c c' : Config} {k k' : ℕ}
    (h : run prog P k c₀ = some c) (hh : AtHalt prog c)
    (h' : run prog P k' c₀ = some c') (hh' : AtHalt prog c') : k = k' ∧ c = c' := by
  have key : ∀ {a b : ℕ} {ca cb : Config}, a ≤ b → run prog P a c₀ = some ca → AtHalt prog ca →
      run prog P b c₀ = some cb → a = b ∧ ca = cb := by
    intro a b ca cb hab ha hha hb
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    rw [Machine.run_add_of_run ha] at hb
    cases d with
    | zero => simp only [run, Option.some.injEq] at hb; exact ⟨rfl, hb⟩
    | succ d =>
      rw [Machine.run_succ_of_step_none (Machine.step_halt hha)] at hb
      cases hb
  rcases le_total k k' with hkk | hkk
  · exact key hkk h hh h'
  · obtain ⟨e1, e2⟩ := key hkk h' hh' h
    exact ⟨e1.symm, e2.symm⟩

/-- A `RunsWithin` fact determines the output of every halting executed run: if `prog`
provably satisfies `RunsWithin` on the embedded polygon with output `out` and step budget `S`,
then any halting `runQ` run reports exactly `out`, after fewer than `S` instructions. -/
theorem runQ_eq_of_runsWithin {prog : Program} {Pq : QPolygon} {W S : ℕ}
    {out : List Polygon.Triangle} (hR : RunsWithin prog (castPoly Pq) W S out)
    {fuel : ℕ} {cq : QConfig} {k : ℕ} (h : runQ prog Pq fuel = some (cq, k)) :
    cq.output = out ∧ k + 1 ≤ S := by
  obtain ⟨k₀, hk₀, -, c₀, hr₀, hh₀, ho₀⟩ := hR
  obtain ⟨c, hr, hh, ho⟩ := runQ_sound h
  obtain ⟨e1, e2⟩ := run_halt_unique hr hh hr₀ hh₀
  subst e1 e2
  exact ⟨ho.symm.trans ho₀, hk₀⟩

/-- Conversely, a `RunsWithin` fact guarantees that `runQ` with fuel at least the step budget
halts, with the promised output. -/
theorem runQ_of_runsWithin {prog : Program} {Pq : QPolygon} {W S : ℕ}
    {out : List Polygon.Triangle} (hR : RunsWithin prog (castPoly Pq) W S out)
    {fuel : ℕ} (hf : S ≤ fuel) :
    ∃ cq k, runQ prog Pq fuel = some (cq, k) ∧ cq.output = out ∧ k + 1 ≤ S := by
  obtain ⟨k₀, hk₀, -, c₀, hr₀, hh₀, ho₀⟩ := hR
  obtain ⟨cq, h1, h2⟩ := runQ_complete hr₀ hh₀ (Nat.le_trans (Nat.le_of_succ_le hk₀) hf)
  refine ⟨cq, k₀, h1, ?_, hk₀⟩
  rw [← ho₀, ← h2]; rfl

end

end Exec

end Chazelle
