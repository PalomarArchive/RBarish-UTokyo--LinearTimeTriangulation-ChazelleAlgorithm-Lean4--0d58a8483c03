module

public import Chazelle.Hardening.Rational.Interp
public import Chazelle.Machine.Basic

/-!
# Exact natural-word tracking and a computable `RunsWithin` check

`qexecW prog P fuel` is `qexec` that also reports `w`, the largest value written to a natural
register or natural-memory cell during the run (`0` if none).  Since every configuration
starts from all-zero words and every natural write is visible in the configuration right after
it, `w` is *exactly* the smallest `W` such that every configuration of the run (every prefix,
including the final one) satisfies `WordsBounded W`:

* `qexecW_runsWithin`: `qexecW prog P fuel = some (k, out, w)` implies
  `RunsWithin prog P.toPolygon w (k + 1) out`;
* `qexecW_word_le`: conversely, if every configuration of that run is `W`-bounded, `w ≤ W`;
* `runsWithin_iff_qexecW`: `RunsWithin prog P.toPolygon W S out` holds iff
  `qexecW prog P S = some (k, out, w)` for some `k, w` with `k + 1 ≤ S` and `w ≤ W`;
* `checkRunsWithin` (computable `Bool`) with `checkRunsWithin_iff`: a decision procedure for
  `RunsWithin` on rational inputs.  (It is used for printing only; nothing is proved by
  evaluation.)
-/

namespace Chazelle

namespace Hardening

namespace Rational

open Std Exec

@[expose] public section

/-! ## The written value is visible after the step -/

/-- The natural value written by a successful step is held by the next configuration, so it is
bounded by any word bound of that configuration. -/
theorem nWrite_le_of_stepWith {fetch : ℕ → Option Instr} {size : ℕ} {vtx : ℕ → ℚ × ℚ}
    {c c' : Exec.QConfig} (h : stepWith fetch size vtx c = some c') {W : ℕ}
    (hW : QWordsBounded W c') : nWrite fetch size c ≤ W := by
  obtain ⟨hr, hm⟩ := hW
  have key : ∀ (m : HashMap ℕ ℕ) (i v : ℕ), (∀ j, (m.insert i v).getD j 0 ≤ W) → v ≤ W := by
    intro m i v hj
    have := hj i
    rwa [HashMap.getD_insert_self] at this
  unfold stepWith at h
  unfold nWrite
  cases hf : fetch c.pc with
  | none => rw [hf] at h; cases h
  | some ins =>
    rw [hf] at h
    cases ins <;> simp only [reduceCtorEq, Option.some.injEq] at h <;>
      first
      | exact Nat.zero_le _
      | (subst h; exact key _ _ _ hr)
      | (subst h; exact key _ _ _ hm)

/-- The largest word reported by a halted `runLoop` is at most any common word bound of the
configurations reachable from its start (given that the running maximum already is). -/
theorem runLoop_word_le {fetch : ℕ → Option Instr} {size : ℕ} {vtx : ℕ → ℚ × ℚ} {W : ℕ} :
    ∀ (fuel : ℕ) (c : Exec.QConfig) (k w : ℕ) (c' : Exec.QConfig) (k' w' : ℕ),
      runLoop fetch size vtx fuel c k w = .halted c' k' w' → w ≤ W →
      (∀ i c'', runSteps fetch size vtx i c = some c'' → QWordsBounded W c'') → w' ≤ W := by
  intro fuel
  induction fuel with
  | zero =>
    intro c k w c' k' w' h hw _
    simp only [runLoop] at h
    split at h
    · cases h; exact hw
    · cases h
  | succ f ih =>
    intro c k w c' k' w' h hw hall
    simp only [runLoop] at h
    split at h
    · rename_i c₁ hs
      refine ih c₁ (k + 1) _ c' k' w' h ?_ ?_
      · refine max_le hw (nWrite_le_of_stepWith hs (hall 1 c₁ ?_))
        simp [runSteps, hs]
      · intro i c'' hi
        exact hall (i + 1) c'' (by simp [runSteps, hs, hi])
    · split at h
      · cases h; exact hw
      · cases h

/-! ## `qexecW` -/

/-- `qexec` together with the largest natural word written along the run: `some (k, out, w)`
when the run reaches `halt` after exactly `k ≤ fuel` instructions with output `out`, every
natural word of every configuration along the way being at most `w` (and `w` is the least
such bound, `qexecW_word_le`). -/
def qexecW (prog : Program) (P : QPolygon) (fuel : ℕ) :
    Option (ℕ × List Polygon.Triangle × ℕ) :=
  (runQW prog P.vertices fuel).map fun r => (r.2.1, r.1.output, r.2.2)

/-- `qexecW` refines `qexec`. -/
theorem qexec_eq_map_qexecW (prog : Program) (P : QPolygon) (fuel : ℕ) :
    qexec prog P fuel = (qexecW prog P fuel).map fun r => (r.1, r.2.1) := by
  unfold qexec qexecW runQ
  cases runQW prog P.vertices fuel <;> rfl

/-- **Soundness of `qexecW`**: the reported run satisfies `RunsWithin` with word bound `w` and
step budget `k + 1`. -/
theorem qexecW_runsWithin {prog : Program} {P : QPolygon} {fuel k w : ℕ}
    {out : List Polygon.Triangle} (h : qexecW prog P fuel = some (k, out, w)) :
    RunsWithin prog P.toPolygon w (k + 1) out := by
  unfold qexecW at h
  rw [Option.map_eq_some_iff] at h
  obtain ⟨⟨cq, k', w'⟩, hq, he⟩ := h
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl, rfl⟩ := he
  exact runQW_runsWithin hq le_rfl le_rfl

/-- The step count reported by `qexecW` is at most the fuel. -/
theorem qexecW_le_fuel {prog : Program} {P : QPolygon} {fuel k w : ℕ}
    {out : List Polygon.Triangle} (h : qexecW prog P fuel = some (k, out, w)) : k ≤ fuel := by
  have : qexec prog P fuel = some (k, out) := by
    rw [qexec_eq_map_qexecW, h]; rfl
  exact (qexec_sound this).1

/-- After a run reaches `halt`, no longer run exists. -/
theorem run_eq_none_of_gt_halt {prog : Program} {P : Polygon} {k i : ℕ} {c : Config}
    (h : run prog P k initConfig = some c) (hh : AtHalt prog c) (hi : k < i) :
    run prog P i initConfig = none := by
  obtain ⟨d, rfl⟩ : ∃ d, i = k + (d + 1) := ⟨i - k - 1, by omega⟩
  rw [Machine.run_add_of_run h, Machine.run_succ_of_step_none (Machine.step_halt hh)]

/-- **Exactness of the reported word**: if every configuration of the halting run (prefixes
`0 … k`) is `W`-bounded, then the reported maximal word `w` is at most `W`. -/
theorem qexecW_word_le {prog : Program} {P : QPolygon} {fuel k w W : ℕ}
    {out : List Polygon.Triangle} (h : qexecW prog P fuel = some (k, out, w))
    (hW : ∀ i, i ≤ k → ∃ c, run prog P.toPolygon i initConfig = some c ∧ WordsBounded W c) :
    w ≤ W := by
  have hR := qexecW_runsWithin h
  obtain ⟨k₀, -, -, c₀, hr₀, hh₀, -⟩ := hR
  unfold qexecW at h
  rw [Option.map_eq_some_iff] at h
  obtain ⟨⟨cq, k', w'⟩, hq, he⟩ := h
  simp only [Prod.mk.injEq] at he
  obtain ⟨hk', -, hw'⟩ := he
  subst k' w'
  obtain ⟨-, hrq, hhq, -⟩ := runQW_spec hq
  -- the run of the specification halts after `k` steps
  have hrk : run prog P.toPolygon k initConfig = some (toConfig cq) := by
    rw [run_init_toConfig, qrun_eq_runStepsQ, qinit_eq, hrq]; rfl
  have hhk : AtHalt prog (toConfig cq) := hhq
  have hall : ∀ i c'', runSteps (listFetch prog) P.vertices.length (listVtx P.vertices) i
      initQConfig = some c'' → QWordsBounded W c'' := by
    intro i c'' hi
    have hrun : run prog P.toPolygon i initConfig = some (toConfig c'') := by
      rw [run_init_toConfig, qrun_eq_runStepsQ]
      simp only [runStepsQ]
      rw [show (qinit : Exec.QConfig) = initQConfig from rfl, hi]; rfl
    rcases Nat.lt_or_ge k i with hki | hik
    · rw [run_eq_none_of_gt_halt hrk hhk hki] at hrun; cases hrun
    · obtain ⟨c, hc, hb⟩ := hW i hik
      rw [hrun] at hc
      cases hc
      exact (wordsBounded_toConfig W c'').1 hb
  unfold runQW at hq
  rw [runQOutcome_eq] at hq
  split at hq
  · rename_i c₀' k₀' w₀' hrun
    cases hq
    exact runLoop_word_le _ _ _ _ _ _ _ hrun (Nat.zero_le _) hall
  all_goals cases hq

/-- `qexec` succeeds exactly when `qexecW` does. -/
theorem qexec_eq_some_iff_qexecW {prog : Program} {P : QPolygon} {fuel k : ℕ}
    {out : List Polygon.Triangle} :
    qexec prog P fuel = some (k, out) ↔ ∃ w, qexecW prog P fuel = some (k, out, w) := by
  rw [qexec_eq_map_qexecW]
  constructor
  · intro h
    rw [Option.map_eq_some_iff] at h
    obtain ⟨⟨k', out', w⟩, h1, h2⟩ := h
    simp only [Prod.mk.injEq] at h2
    obtain ⟨rfl, rfl⟩ := h2
    exact ⟨w, h1⟩
  · rintro ⟨w, h⟩
    rw [h]; rfl

/-- **`RunsWithin` on rational inputs is decided by `qexecW`.** -/
theorem runsWithin_iff_qexecW {prog : Program} {P : QPolygon} {W S : ℕ}
    {out : List Polygon.Triangle} :
    RunsWithin prog P.toPolygon W S out ↔
      ∃ k w, qexecW prog P S = some (k, out, w) ∧ k + 1 ≤ S ∧ w ≤ W := by
  constructor
  · rintro ⟨k, hkS, hb, c, hr, hh, ho⟩
    have hq : qexec prog P S = some (k, out) := by
      rw [← ho]; exact qexec_complete hr hh (by omega)
    obtain ⟨w, hw⟩ := qexec_eq_some_iff_qexecW.1 hq
    exact ⟨k, w, hw, hkS, qexecW_word_le hw hb⟩
  · rintro ⟨k, w, h, hkS, hwW⟩
    exact Machine.RunsWithin.mono (qexecW_runsWithin h) hwW hkS

/-- A computable check of `RunsWithin prog P.toPolygon W S out` on a rational input. -/
def checkRunsWithin (prog : Program) (P : QPolygon) (W S : ℕ) (out : List Polygon.Triangle) :
    Bool :=
  match qexecW prog P S with
  | some (k, out', w) => decide (out' = out) && decide (k + 1 ≤ S) && decide (w ≤ W)
  | none => false

/-- `checkRunsWithin` decides `RunsWithin` on rational inputs. -/
theorem checkRunsWithin_iff {prog : Program} {P : QPolygon} {W S : ℕ}
    {out : List Polygon.Triangle} :
    checkRunsWithin prog P W S out = true ↔ RunsWithin prog P.toPolygon W S out := by
  rw [runsWithin_iff_qexecW]
  unfold checkRunsWithin
  cases h : qexecW prog P S with
  | none => simp
  | some r =>
    obtain ⟨k, out', w⟩ := r
    simp only [Bool.and_eq_true, decide_eq_true_eq, Option.some.injEq, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨rfl, h1⟩, h2⟩
      exact ⟨k, w, ⟨rfl, rfl, rfl⟩, h1, h2⟩
    · rintro ⟨k', w', ⟨rfl, rfl, rfl⟩, h1, h2⟩
      exact ⟨⟨rfl, h1⟩, h2⟩

end

end Rational

end Hardening

end Chazelle
