module

public import Chazelle.Exec.Simulation
public import Chazelle.EarClip.Theorem
public import Chazelle.Mountain.RamTheorem

/-!
# Certified execution of the verified triangulators

Combining the simulation theorems of `Chazelle/Exec/Simulation.lean` with the end-to-end
correctness theorems of the verified programs:

* `earClip_runQ`: on a rational polygon whose embedding is simple, `runQ earClipProgram` with
  fuel `70 (n+1)^3` halts, within that many steps, and its output triangulates the polygon;
* `earClip_runQ_triangulates`: *every* halting `runQ` run of `earClipProgram` (any fuel) on such
  a polygon outputs a triangulation, within `70 (n+1)^3` steps;
* `mountain_runQ`, `mountain_runQ_triangulates`: the same for `mountainProgram` on monotone
  mountains, with the linear bound `58 (n+1)`.

So the outputs printed by `Checks/Demo.lean` are, for simple inputs, provably triangulations.
-/

namespace Chazelle

namespace Exec

open EarClip Mountain

public section

/-- On a rational polygon whose embedding is simple, the executable run of the ear-clipping
program with fuel `70 (n+1)^3` halts within that many steps and outputs a triangulation. -/
theorem earClip_runQ (Pq : QPolygon) (hP : (castPoly Pq).Simple) :
    ∃ cq k, runQ earClipProgram Pq (70 * (Pq.length + 1) ^ 3) = some (cq, k) ∧
      k + 1 ≤ 70 * (Pq.length + 1) ^ 3 ∧ (castPoly Pq).Triangulates cq.output := by
  obtain ⟨hR, hT⟩ := earClipProgram_triangulates (castPoly Pq) hP
  rw [castPoly_n] at hR
  obtain ⟨cq, k, h1, h2, h3⟩ := runQ_of_runsWithin hR le_rfl
  exact ⟨cq, k, h1, h3, h2 ▸ hT⟩

/-- Every halting executable run of the ear-clipping program on a rational polygon whose
embedding is simple outputs a triangulation, after fewer than `70 (n+1)^3` steps. -/
theorem earClip_runQ_triangulates {Pq : QPolygon} (hP : (castPoly Pq).Simple) {fuel : ℕ}
    {cq : QConfig} {k : ℕ} (h : runQ earClipProgram Pq fuel = some (cq, k)) :
    (castPoly Pq).Triangulates cq.output ∧ k + 1 ≤ 70 * (Pq.length + 1) ^ 3 := by
  obtain ⟨hR, hT⟩ := earClipProgram_triangulates (castPoly Pq) hP
  rw [castPoly_n] at hR
  obtain ⟨h1, h2⟩ := runQ_eq_of_runsWithin hR h
  exact ⟨h1 ▸ hT, h2⟩

/-- On a rational monotone mountain, the executable run of the mountain program with fuel
`58 (n+1)` halts within that many steps and outputs a triangulation. -/
theorem mountain_runQ (Pq : QPolygon) (hM : IsMountain (castPoly Pq)) :
    ∃ cq k, runQ mountainProgram Pq (58 * (Pq.length + 1)) = some (cq, k) ∧
      k + 1 ≤ 58 * (Pq.length + 1) ∧ (castPoly Pq).Triangulates cq.output := by
  obtain ⟨out, hR, hT⟩ := mountainProgram_triangulates (castPoly Pq) hM
  rw [castPoly_n] at hR
  obtain ⟨cq, k, h1, h2, h3⟩ := runQ_of_runsWithin hR le_rfl
  exact ⟨cq, k, h1, h3, h2 ▸ hT⟩

/-- Every halting executable run of the mountain program on a rational monotone mountain
outputs a triangulation, after fewer than `58 (n+1)` steps. -/
theorem mountain_runQ_triangulates {Pq : QPolygon} (hM : IsMountain (castPoly Pq)) {fuel : ℕ}
    {cq : QConfig} {k : ℕ} (h : runQ mountainProgram Pq fuel = some (cq, k)) :
    (castPoly Pq).Triangulates cq.output ∧ k + 1 ≤ 58 * (Pq.length + 1) := by
  obtain ⟨out, hR, hT⟩ := mountainProgram_triangulates (castPoly Pq) hM
  rw [castPoly_n] at hR
  obtain ⟨h1, h2⟩ := runQ_eq_of_runsWithin hR h
  exact ⟨h1 ▸ hT, h2⟩

end

end Exec

end Chazelle
