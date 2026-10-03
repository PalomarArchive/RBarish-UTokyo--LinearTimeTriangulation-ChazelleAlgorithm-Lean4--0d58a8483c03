module

public import Chazelle.Mountain.RamStack

/-!
# The monotone-mountain stack walk on the RAM, part 2: the walk and the whole program

This file completes the verification of `mountainStmt` (`RamStack.lean`): the walk
`outerLoop` mirrors `Chazelle.Mountain.walk`, the initialisation sets up the stack `[1, 0]`
at `k = 2`, and the sign `σ = mountainSign P = if 0 < D₀ then 1 else -1` of
`D₀ = det v_{n-1} v₀ v₁` is computed once.

## Costs

* pop loop at vertex `k` with `p` pops: `≤ 25 * (p + 1) + 2` (`innerLoop_exec`);
* one iteration of the walk: `≤ 25 * p + 31`, plus `2` of loop overhead;
* the walk from vertex `k` with stack `s`: `≤ 25 * (walk P σ k s).1.length + 33 * (n - k) + 2`
  (`outerLoop_exec`, potential `outerPot`);
* initialisation `16`, sign `≤ 10`.

Total (`mountainStmt_exec_sign`): `≤ 25 * (mountainTriangulation P σ).length + 33 * (n - 2) + 28`;
for a mountain the triangulation has `n - 2` triangles, whence `≤ 58 * n`
(`mountainStmt_exec`), and the program `mountainProgram = compile mountainStmt 0 ++ [halt]`
runs within `58 * (n + 1)` steps with words bounded by `n + 1`
(`mountainProgram_triangulates`).
-/

namespace Chazelle.Mountain

open Machine Machine.Stmt Programs
open Chazelle.EarClip (detInto detInto_exec)

@[expose] public section

section walkLoop
variable {P : Polygon} {W : ℕ}

/-! ### The walk -/

/-- The potential of the walk: `25` per triangle still to be emitted plus `33` per vertex
still to be processed. -/
noncomputable def outerPot (P : Polygon) (σ : ℝ) (c : Config) : ℕ :=
  25 * (walk P σ (c.nreg 2) (stackOf c)).1.length + 33 * (P.n - c.nreg 2)

/-- **The invariant of the walk**, relative to the final output `out`: the word bound, the
constants, `top ≤ k`, and the output followed by the triangles still to be emitted by
`walk P σ k (stackOf c)` is `out`. -/
def OuterInv (P : Polygon) (W : ℕ) (σ : ℝ) (out : List Polygon.Triangle) (c : Config) : Prop :=
  WordsBounded W c ∧ MConsts P σ c ∧ c.nreg 1 ≤ c.nreg 2 ∧
    c.output ++ (walk P σ (c.nreg 2) (stackOf c)).1 = out

/-- **The push re-establishes the invariant of the walk.**  `c` is the configuration at the
start of the iteration (`k = nreg 2 < n`), `c₂` the one after the pop loop, `c'` the one
after the push, described by the equations `e…`. -/
theorem outerInv_push {σ : ℝ} {out : List Polygon.Triangle} {c c₂ c' : Config}
    (hw' : WordsBounded W c') (hC' : MConsts P σ c') (hk : c.nreg 2 < P.n)
    (htop₂ : c₂.nreg 1 ≤ c.nreg 2)
    (hout : c.output ++ (walk P σ (c.nreg 2) (stackOf c)).1 = out)
    (hout₂ : c₂.output = c.output ++ (popLoop P σ (c.nreg 2) (stackOf c)).1)
    (hst₂ : stackOf c₂ = (popLoop P σ (c.nreg 2) (stackOf c)).2.1)
    (e1 : c'.nreg 1 = c₂.nreg 1 + 1) (e2 : c'.nreg 2 = c.nreg 2 + 1)
    (enm : c'.nmem = upd c₂.nmem (c₂.nreg 1) (c.nreg 2)) (eout : c'.output = c₂.output) :
    OuterInv P W σ out c' ∧
      outerPot P σ c' + 25 * (popLoop P σ (c.nreg 2) (stackOf c)).1.length + 33 ≤
        outerPot P σ c := by
  have hs' : stackOf c' = c.nreg 2 :: (popLoop P σ (c.nreg 2) (stackOf c)).2.1 := by
    show stk c'.nmem (c'.nreg 1) = _
    rw [e1, enm, stk_push]
    exact congrArg _ hst₂
  have hwalk := walk_of_lt P σ hk (stackOf c)
  refine ⟨⟨hw', hC', by omega, ?_⟩, ?_⟩
  · rw [e2, hs', eout, hout₂, List.append_assoc, ← hout, hwalk]
  · unfold outerPot
    rw [e2, hs', hwalk, List.length_append]
    have : P.n - c.nreg 2 = P.n - (c.nreg 2 + 1) + 1 := by omega
    rw [this]
    ring_nf
    omega

/-- **One iteration of the walk** (`k < n`) preserves `OuterInv` and decreases the potential
`outerPot` by at least its cost plus `2`. -/
theorem outerBody_inv {σ : ℝ} {out : List Polygon.Triangle} (hW : P.n + 1 ≤ W) (c : Config)
    (hI : OuterInv P W σ out c) (ht : c.nreg 2 < c.nreg 3) :
    ∃ c' k', Exec P W outerBody c c' k' ∧ OuterInv P W σ out c' ∧
      outerPot P σ c' + k' + 2 ≤ outerPot P σ c := by
  obtain ⟨hw, hC, htop, hout⟩ := hI
  obtain ⟨h3, h4, h7, h9, h10, h12⟩ := hC
  have hk : c.nreg 2 < P.n := by rw [h3] at ht; exact ht
  unfold outerBody
  refine spec_seq (spec_instr (Exec.constN hw 8 1 (by omega)) fun hw₁ => ?_)
  have hs₁ : stackOf { c with nreg := upd c.nreg 8 1 } = stackOf c := by
    unfold stackOf; config_simp
  refine spec_seq (spec_use (innerLoop_exec (P := P) (σ := σ) (k := c.nreg 2) _ hw₁
    ⟨by config_simp; exact h3, by config_simp; exact h4, by config_simp; exact h7,
      by config_simp; exact h9, by config_simp; exact h10, by config_simp; exact h12⟩
    (by config_simp) (by config_simp; exact htop) (by config_simp)) ?_)
  rintro c₂ k₂ hk₂ hw₂ ⟨hC₂, h2₂, htop₂, hout₂, hst₂⟩
  rw [hs₁] at hk₂ hout₂ hst₂
  config_simp at hout₂
  obtain ⟨g3, g4, g7, g9, g10, g12⟩ := hC₂
  unfold pushStmt
  exec_block
  · -- `addN 1 1 4`: `top + 1 ≤ W`
    config_simp; rw [g4]; omega
  · -- `addN 2 2 4`: `k + 1 ≤ W`
    config_simp; rw [g4, h2₂]; omega
  · obtain ⟨hI', hp'⟩ := outerInv_push (P := P) (W := W) ‹WordsBounded _ _›
      ⟨by config_simp; exact g3, by config_simp; exact g4, by config_simp; exact g7,
        by config_simp; exact g9, by config_simp; exact g10, by config_simp; exact g12⟩
      hk htop₂ hout hout₂ hst₂ (by config_simp; rw [g4]) (by config_simp; rw [g4, h2₂])
      (by config_simp; rw [h2₂]) (by config_simp)
    exact ⟨hI', by omega⟩

/-- **Spec lemma for the walk.**  From a configuration with the constants and `top ≤ k`
(`k = nreg 2`), the walk appends `(walk P σ k (stackOf c)).1` to the output and costs
`≤ outerPot P σ c + 2 = 25 * (walk P σ k (stackOf c)).1.length + 33 * (n - k) + 2`. -/
theorem outerLoop_exec {σ : ℝ} (hW : P.n + 1 ≤ W) (c : Config) (hw : WordsBounded W c)
    (hC : MConsts P σ c) (htop : c.nreg 1 ≤ c.nreg 2) :
    ∃ c' k', Exec P W outerLoop c c' k' ∧ k' ≤ outerPot P σ c + 2 ∧
      c'.output = c.output ++ (walk P σ (c.nreg 2) (stackOf c)).1 := by
  obtain ⟨c', k', ex, ⟨-, hC', -, hout'⟩, hexit, hk⟩ := Exec.whileLtN_potential
    (OuterInv P W σ (c.output ++ (walk P σ (c.nreg 2) (stackOf c)).1)) (outerPot P σ)
    (fun _ h => h.1) (fun d hd ht => outerBody_inv hW d hd ht) ⟨hw, hC, htop, rfl⟩
  have hkn : P.n ≤ c'.nreg 2 := by rw [hC'.1] at hexit; omega
  rw [walk_of_le P σ hkn, List.append_nil] at hout'
  exact ⟨c', k', ex, hk, hout'⟩

end walkLoop

/-! ### Initialisation and the sign -/

/-- The sign computed by the program: `1` if `0 < det v_{n-1} v₀ v₁`, else `-1`. -/
noncomputable def mountainSign (P : Polygon) : ℝ :=
  if 0 < det (P.vtx (P.n - 1)) (P.vtx 0) (P.vtx 1) then 1 else -1

/-- **The computed sign is a valid orientation sign for a mountain**: `σ = ±1` and
`0 < σ * det v_{n-1} v₀ v₁` (the determinant is nonzero by `mountain_orient_det`). -/
theorem mountainSign_spec (P : Polygon) (hM : IsMountain P) :
    (mountainSign P = 1 ∨ mountainSign P = -1) ∧
      0 < mountainSign P * det (P.vtx (P.n - 1)) (P.vtx 0) (P.vtx 1) := by
  have h := mountain_orient_det P hM
  have hne : det (P.vtx (P.n - 1)) (P.vtx 0) (P.vtx 1) ≠ 0 := by
    intro h0; rw [h0, mul_zero] at h; exact lt_irrefl _ h
  unfold mountainSign
  split_ifs with hpos
  · exact ⟨Or.inl rfl, by linarith⟩
  · have hneg : det (P.vtx (P.n - 1)) (P.vtx 0) (P.vtx 1) < 0 :=
      lt_of_le_of_ne (not_lt.1 hpos) hne
    exact ⟨Or.inr rfl, by linarith⟩

section init
variable {P : Polygon} {W : ℕ}

/-- **Spec lemma for `initBlock`.**  With `3 ≤ n` and `n + 1 ≤ W`: cost `≤ 16` (exactly `16`);
`top = 2`, `k = 2`, the constants `nreg 3 = n`, `nreg 4 = 1`, `nreg 7 = 2`, `nreg 9 = 0`,
the stack `[1, 0]`, the coordinates of `v_{n-1}, v₀, v₁` in `rreg 1 … rreg 6`,
`rreg 12 = 0`, and the output unchanged. -/
theorem initBlock_exec (h3 : 3 ≤ P.n) (hW : P.n + 1 ≤ W) (c : Config) (hc : WordsBounded W c) :
    ∃ c' k, Exec P W initBlock c c' k ∧ k ≤ 16 ∧
      c'.nreg 1 = 2 ∧ c'.nreg 2 = 2 ∧ c'.nreg 3 = P.n ∧ c'.nreg 4 = 1 ∧ c'.nreg 7 = 2 ∧
      c'.nreg 9 = 0 ∧ stackOf c' = [1, 0] ∧
      c'.rreg 1 = (P.vtx (P.n - 1)).1 ∧ c'.rreg 2 = (P.vtx (P.n - 1)).2 ∧
      c'.rreg 3 = (P.vtx 0).1 ∧ c'.rreg 4 = (P.vtx 0).2 ∧
      c'.rreg 5 = (P.vtx 1).1 ∧ c'.rreg 6 = (P.vtx 1).2 ∧ c'.rreg 12 = 0 ∧
      c'.output = c.output := by
  unfold initBlock
  exec_block
  · omega
  · omega
  · omega
  · omega
  · refine ⟨by omega, by config_simp, by config_simp, by config_simp, by config_simp,
      by config_simp, by config_simp, ?_, by config_simp, by config_simp, by config_simp,
      by config_simp, by config_simp, by config_simp, by config_simp; norm_num, rfl⟩
    show stk _ 2 = _
    simp [stk, upd]

set_option linter.unusedSimpArgs false in
/-- **Spec lemma for `signStmt`.**  With `rreg 12 = 0`: cost `≤ 10`;
`rreg 10 = if 0 < det (rreg 1, rreg 2) (rreg 3, rreg 4) (rreg 5, rreg 6) then 1 else -1`;
`rreg 12`, the natural registers, the natural memory and the output are unchanged. -/
theorem signStmt_exec (c : Config) (hc : WordsBounded W c) (h12 : c.rreg 12 = 0) :
    ∃ c' k, Exec P W signStmt c c' k ∧ k ≤ 10 ∧
      c'.rreg 10 = (if 0 < det (c.rreg 1, c.rreg 2) (c.rreg 3, c.rreg 4) (c.rreg 5, c.rreg 6)
        then 1 else -1) ∧
      c'.rreg 12 = c.rreg 12 ∧ c'.nreg = c.nreg ∧ c'.nmem = c.nmem ∧ c'.output = c.output := by
  unfold signStmt
  refine spec_seq (spec_use (detInto_exec (P := P) 7 8 9 1 2 3 4 5 6 (by decide) (by decide)
    (by decide) (fun r hr => by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
    c hc) ?_)
  rintro c₁ k₁ hk₁ hw₁ ⟨hdet, hfr, hn, hnm, -, hout⟩
  have e12 : c₁.rreg 12 = c.rreg 12 := hfr 12 (by decide) (by decide) (by decide)
  by_cases hpos : 0 < det (c.rreg 1, c.rreg 2) (c.rreg 3, c.rreg 4) (c.rreg 5, c.rreg 6)
  · refine spec_ifLtR_true (by rw [e12, h12, hdet]; exact hpos)
      (spec_instr (Exec.constR hw₁ 10 1) fun hw₂ => ?_)
    refine ⟨by omega, ?_, by config_simp; exact e12, by config_simp; exact hn,
      by config_simp; exact hnm, by config_simp; exact hout⟩
    config_simp
    rw [ite_eq_left hpos]
    norm_num
  · refine spec_ifLtR_false (by rw [e12, h12, hdet]; exact hpos)
      (spec_instr (Exec.constR hw₁ 10 (-1)) fun hw₂ => ?_)
    refine ⟨by omega, ?_, by config_simp; exact e12, by config_simp; exact hn,
      by config_simp; exact hnm, by config_simp; exact hout⟩
    config_simp
    rw [ite_eq_right hpos]
    norm_num

end init

/-! ### The whole program -/

section main
variable {P : Polygon} {W : ℕ}

/-- **Spec lemma for `mountainStmt`, with the computed sign.**  For `3 ≤ n` and `n + 1 ≤ W`,
from any word-bounded configuration the program appends
`mountainTriangulation P (mountainSign P)` to the output, with cost
`≤ 25 * (mountainTriangulation P (mountainSign P)).length + 33 * (n - 2) + 28`. -/
theorem mountainStmt_exec_sign (h3 : 3 ≤ P.n) (hW : P.n + 1 ≤ W) (c : Config)
    (hc : WordsBounded W c) :
    ∃ c' k, Exec P W mountainStmt c c' k ∧
      k ≤ 25 * (mountainTriangulation P (mountainSign P)).length + 33 * (P.n - 2) + 28 ∧
      c'.output = c.output ++ mountainTriangulation P (mountainSign P) := by
  unfold mountainStmt
  refine spec_seq (spec_use (initBlock_exec h3 hW c hc) ?_)
  rintro c₁ k₁ hk₁ hw₁ ⟨n1, n2, n3, n4, n7, n9, hs₁, r1, r2, r3, r4, r5, r6, r12, hout₁⟩
  refine spec_seq (spec_use (signStmt_exec (P := P) c₁ hw₁ r12) ?_)
  rintro c₂ k₂ hk₂ hw₂ ⟨e10, e12, hn, hnm, hout₂⟩
  have hsig : c₂.rreg 10 = mountainSign P := by
    rw [e10, r1, r2, r3, r4, r5, r6]
    rfl
  have hC : MConsts P (mountainSign P) c₂ :=
    ⟨by rw [hn, n3], by rw [hn, n4], by rw [hn, n7], by rw [hn, n9], hsig, by rw [e12, r12]⟩
  have hs₂ : stackOf c₂ = [1, 0] := by
    show stk c₂.nmem (c₂.nreg 1) = _
    rw [hn, hnm]; exact hs₁
  have h2 : c₂.nreg 2 = 2 := by rw [hn, n2]
  refine spec_use (outerLoop_exec (P := P) hW c₂ hw₂ hC (by rw [hn, n1, n2])) ?_
  rintro c₃ k₃ hk₃ hw₃ hout₃
  unfold outerPot at hk₃
  rw [h2, hs₂] at hk₃
  refine ⟨?_, ?_⟩
  · unfold mountainTriangulation; omega
  · rw [hout₃, h2, hs₂, hout₂, hout₁]; rfl

/-- **Spec lemma for `mountainStmt`** on a monotone mountain `P` with `n + 1 ≤ W`: from any
word-bounded configuration, with cost `≤ 58 * n`, the program appends
`mountainTriangulation P σ` to the output, for a sign `σ = ±1` with
`0 < σ * det v_{n-1} v₀ v₁` (so that `mountain_triangulates_of_sign` applies). -/
theorem mountainStmt_exec (hM : IsMountain P) (hW : P.n + 1 ≤ W) (c : Config)
    (hc : WordsBounded W c) :
    ∃ c' k σ, Exec P W mountainStmt c c' k ∧ (σ = 1 ∨ σ = -1) ∧
      0 < σ * det (P.vtx (P.n - 1)) (P.vtx 0) (P.vtx 1) ∧ k ≤ 58 * P.n ∧
      c'.output = c.output ++ mountainTriangulation P σ := by
  have h3 : 3 ≤ P.n := hM.1.1
  obtain ⟨hσ, hpos⟩ := mountainSign_spec P hM
  obtain ⟨c', k, ex, hk, hout⟩ := mountainStmt_exec_sign h3 hW c hc
  have hlen := (mountain_triangulates_of_sign P hM hσ hpos).1.2.1
  exact ⟨c', k, mountainSign P, ex, hσ, hpos, by omega, hout⟩

end main

/-- **The monotone-mountain triangulator**, as a machine program. -/
def mountainProgram : Program := compile mountainStmt 0 ++ [.halt]

/-- **Running time and word bound.**  On a monotone mountain `P`, `mountainProgram` halts
within `58 * (n + 1)` steps with natural words bounded by `n + 1`, and outputs
`mountainTriangulation P σ` for a sign `σ = ±1` with `0 < σ * det v_{n-1} v₀ v₁`. -/
theorem mountainProgram_runsWithin (P : Polygon) (hM : IsMountain P) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ 0 < σ * det (P.vtx (P.n - 1)) (P.vtx 0) (P.vtx 1) ∧
      RunsWithin mountainProgram P (P.n + 1) (58 * (P.n + 1)) (mountainTriangulation P σ) := by
  obtain ⟨c', k, σ, ex, hσ, hpos, hk, hout⟩ :=
    mountainStmt_exec hM (W := P.n + 1) le_rfl initConfig (wordsBounded_initConfig _)
  refine ⟨σ, hσ, hpos, ?_⟩
  have h := runsWithin_of_exec_output (out := mountainTriangulation P σ) ex
    (by simp [hout, initConfig])
  exact Machine.RunsWithin.mono_steps h (by omega)

/-- **The end-to-end theorem for monotone mountains**: `mountainProgram` runs within
`58 * (n + 1)` steps with natural words bounded by `n + 1`, and its output triangulates `P`. -/
theorem mountainProgram_triangulates (P : Polygon) (hM : IsMountain P) :
    ∃ out, RunsWithin mountainProgram P (P.n + 1) (58 * (P.n + 1)) out ∧ P.Triangulates out := by
  obtain ⟨σ, hσ, hpos, h⟩ := mountainProgram_runsWithin P hM
  exact ⟨_, h, (mountain_triangulates_of_sign P hM hσ hpos).1⟩

end

end Chazelle.Mountain
