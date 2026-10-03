module

public import Chazelle.Hardening.Rational.Words

/-!
# Certified execution of a program meeting the specification

For any program `prog` with constants `C`, `K` satisfying the body of
`Chazelle.LinearTimeTriangulation` (on every simple polygon it halts within `C (n+1)` steps
with natural words `≤ K (n+1)` and outputs a triangulation), the executable interpreter on a
rational polygon whose embedding is simple:

* `qexecW_of_spec`: with fuel `C (n+1)` halts, reporting `k` instructions with
  `k + 1 ≤ C (n+1)`, maximal word `w ≤ K (n+1)`, and an output that triangulates the polygon;
* `qexec_triangulates_of_spec`: *every* halting `qexec` run (any fuel) outputs a triangulation,
  within `C (n+1)` steps;
* `checkRunsWithin_of_spec`: the computable check `checkRunsWithin` with the proved bounds
  returns `true` on that output.

These apply verbatim to the named Chazelle program once its specification theorem is stated
in this form.
-/

namespace Chazelle

namespace Hardening

namespace Rational

@[expose] public section

/-- The body of `LinearTimeTriangulation` for a fixed program and fixed constants. -/
def MeetsSpec (prog : Program) (C K : ℕ) : Prop :=
  ∀ P : Polygon, P.Simple →
    ∃ out : List Polygon.Triangle,
      RunsWithin prog P (K * (P.n + 1)) (C * (P.n + 1)) out ∧ P.Triangulates out

/-- `MeetsSpec` for some program and positive constants is the target proposition. -/
theorem linearTimeTriangulation_iff_exists_meetsSpec :
    LinearTimeTriangulation ↔ ∃ (prog : Program) (C K : ℕ), 0 < C ∧ 0 < K ∧ MeetsSpec prog C K :=
  Iff.rfl

/-- On a rational polygon with simple embedding, a program meeting the specification is run by
`qexecW` with fuel `C (n+1)` to `halt`, within the proved step and word bounds, and its output
triangulates the polygon. -/
theorem qexecW_of_spec {prog : Program} {C K : ℕ} (h : MeetsSpec prog C K) (P : QPolygon)
    (hP : P.toPolygon.Simple) :
    ∃ k out w, qexecW prog P (C * (P.n + 1)) = some (k, out, w) ∧ k + 1 ≤ C * (P.n + 1) ∧
      w ≤ K * (P.n + 1) ∧ P.toPolygon.Triangulates out := by
  obtain ⟨out, hR, hT⟩ := h _ hP
  rw [QPolygon.toPolygon_n] at hR
  obtain ⟨k, w, hq, hk, hw⟩ := runsWithin_iff_qexecW.1 hR
  exact ⟨k, out, w, hq, hk, hw, hT⟩

/-- Every halting run of the interpreter (any fuel) of a program meeting the specification, on
a rational polygon with simple embedding, outputs a triangulation, within `C (n+1)` steps. -/
theorem qexec_triangulates_of_spec {prog : Program} {C K : ℕ} (h : MeetsSpec prog C K)
    {P : QPolygon} (hP : P.toPolygon.Simple) {fuel k : ℕ} {out : List Polygon.Triangle}
    (hq : qexec prog P fuel = some (k, out)) :
    P.toPolygon.Triangulates out ∧ k + 1 ≤ C * (P.n + 1) := by
  obtain ⟨k₀, out₀, w₀, hq₀, hk₀, -, hT⟩ := qexecW_of_spec h P hP
  have h₀ : qexec prog P (C * (P.n + 1)) = some (k₀, out₀) :=
    qexec_eq_some_iff_qexecW.2 ⟨w₀, hq₀⟩
  obtain ⟨-, c, hr, hh, rfl⟩ := qexec_sound hq
  obtain ⟨-, c₀, hr₀, hh₀, rfl⟩ := qexec_sound h₀
  obtain ⟨rfl, rfl⟩ := Exec.run_halt_unique hr hh hr₀ hh₀
  exact ⟨hT, hk₀⟩

/-- Two `RunsWithin` facts of the same program on the same polygon have the same output (and
the same number of executed instructions): halting runs are unique. -/
theorem runsWithin_output_unique {prog : Program} {P : Polygon} {W W' S S' : ℕ}
    {out out' : List Polygon.Triangle} (h : RunsWithin prog P W S out)
    (h' : RunsWithin prog P W' S' out') : out = out' := by
  obtain ⟨k, -, -, c, hr, hh, rfl⟩ := h
  obtain ⟨k', -, -, c', hr', hh', rfl⟩ := h'
  obtain ⟨rfl, rfl⟩ := Exec.run_halt_unique hr hh hr' hh'
  rfl

/-- **Any** halting run (any word bound, any step budget) of a program meeting the
specification, on a simple polygon, outputs a triangulation, and uses at most `C (n+1)` steps:
halting runs are unique. -/
theorem triangulates_of_runsWithin_of_spec {prog : Program} {C K : ℕ} (h : MeetsSpec prog C K)
    {P : Polygon} (hP : P.Simple) {W S : ℕ} {out : List Polygon.Triangle}
    (hR : RunsWithin prog P W S out) :
    P.Triangulates out ∧ RunsWithin prog P (max W (K * (P.n + 1))) (min S (C * (P.n + 1))) out := by
  obtain ⟨out₀, hR₀, hT⟩ := h P hP
  obtain ⟨k, hk, hb, c, hr, hh, rfl⟩ := hR
  obtain ⟨k₀, hk₀, hb₀, c₀, hr₀, hh₀, rfl⟩ := hR₀
  obtain ⟨rfl, rfl⟩ := Exec.run_halt_unique hr hh hr₀ hh₀
  exact ⟨hT, k, le_min hk hk₀, fun i hi => by
    obtain ⟨c', h1, h2⟩ := hb i hi
    exact ⟨c', h1, Machine.WordsBounded.mono h2 (le_max_left _ _)⟩, c, hr, hh, rfl⟩

/-- The computable `RunsWithin` check succeeds with the proved bounds. -/
theorem checkRunsWithin_of_spec {prog : Program} {C K : ℕ} (h : MeetsSpec prog C K)
    (P : QPolygon) (hP : P.toPolygon.Simple) :
    ∃ out, checkRunsWithin prog P (K * (P.n + 1)) (C * (P.n + 1)) out = true ∧
      P.toPolygon.Triangulates out := by
  obtain ⟨out, hR, hT⟩ := h _ hP
  rw [QPolygon.toPolygon_n] at hR
  exact ⟨out, checkRunsWithin_iff.2 hR, hT⟩

end

end Rational

end Hardening

end Chazelle
