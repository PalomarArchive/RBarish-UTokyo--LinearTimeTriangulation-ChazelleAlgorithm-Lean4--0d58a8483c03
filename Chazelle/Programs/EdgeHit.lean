module

public import Chazelle.Programs.Tactics
public import Chazelle.Geometry.Basic

/-!
# Horizontal ray versus edge: the hit kernel

Given a query point `q = (qx, qy)` and an edge from `u = (ux, uy)` to `v = (vx, vy)`, the
horizontal ray to the right from `q` hits the edge when the edge *straddles* the ordinate of
`q` with the half-open rule

  `StraddlesY q u v := (uy ≤ qy ∧ qy < vy) ∨ (vy ≤ qy ∧ qy < uy)`

(exactly one endpoint has ordinate `≤ qy`; a horizontal edge never straddles — this is the
mirror image of `Chazelle.Jordan.straddles`, which straddles in `x`), and the hit abscissa

  `hitX q u v := ux + (qy - uy) * (vx - ux) / (vy - uy)`

satisfies `qx < hitX q u v`.  Straddling guarantees `vy - uy ≠ 0`, and the program only
divides in that case.

## The kernel `edgeHitStmt`

| register | role                                              |
|----------|---------------------------------------------------|
| `rreg 0` | `qx` (input)                                      |
| `rreg 1` | `qy` (input)                                      |
| `rreg 2` | `ux` (input)                                      |
| `rreg 3` | `uy` (input)                                      |
| `rreg 4` | `vx` (input)                                      |
| `rreg 5` | `vy` (input)                                      |
| `nreg 0` | output flag: `1` = hit, `0` = no hit              |
| `rreg 6` | output: `hitX q u v` (written whenever the edge straddles) |
| `rreg 7`, `rreg 8` | scratch (written whenever the edge straddles) |

Everything else (natural registers `≠ 0`, real registers `∉ {6, 7, 8}`, both memories, the
output list) is unchanged.  Cost `≤ 12` machine instructions; word bound: `1 ≤ W`.

## Main results

* `edgeHit_exec`: the spec lemma.
* `hitX_mem_segment`: `(hitX q u v, qy) ∈ segment u v` when the edge straddles.
* `hitsRight_iff`, `straddlesY_iff_not_iff`, `hitX_comm`: characterisations.
-/

namespace Chazelle

namespace Programs

open Machine Machine.Stmt

@[expose] public section

/-! ### The mathematics -/

/-- The edge `u v` straddles the ordinate of `q` (half-open rule): exactly one endpoint has
ordinate `≤ q.2`.  Mirror image of `Chazelle.Jordan.straddles`. -/
def StraddlesY (q u v : Point) : Prop :=
  (u.2 ≤ q.2 ∧ q.2 < v.2) ∨ (v.2 ≤ q.2 ∧ q.2 < u.2)

/-- The abscissa at which the horizontal line through `q` meets the line through `u` and `v`
(meaningful when `v.2 ≠ u.2`). -/
noncomputable def hitX (q u v : Point) : ℝ :=
  u.1 + (q.2 - u.2) * (v.1 - u.1) / (v.2 - u.2)

/-- The horizontal ray to the right from `q` hits the edge `u v`: the edge straddles the
ordinate of `q` and the hit abscissa is strictly to the right of `q`. -/
def HitsRight (q u v : Point) : Prop := StraddlesY q u v ∧ q.1 < hitX q u v

theorem hitX_mk (qx qy ux uy vx vy : ℝ) :
    hitX (qx, qy) (ux, uy) (vx, vy) = ux + (qy - uy) * (vx - ux) / (vy - uy) := rfl

/-- The half-open rule as an exclusive-or of the two endpoint tests. -/
theorem straddlesY_iff_not_iff {q u v : Point} :
    StraddlesY q u v ↔ ¬ (u.2 ≤ q.2 ↔ v.2 ≤ q.2) := by
  unfold StraddlesY
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) h
    · exact absurd (h.1 h1) (not_le.2 h2)
    · exact absurd (h.2 h1) (not_le.2 h2)
  · intro h
    by_cases hu : u.2 ≤ q.2
    · have hv : ¬ v.2 ≤ q.2 := fun hv => h ⟨fun _ => hv, fun _ => hu⟩
      exact Or.inl ⟨hu, not_le.1 hv⟩
    · have hv : v.2 ≤ q.2 := by
        by_contra hv
        exact h ⟨fun h' => absurd h' hu, fun h' => absurd h' hv⟩
      exact Or.inr ⟨hv, not_le.1 hu⟩

theorem straddlesY_comm {q u v : Point} : StraddlesY q u v ↔ StraddlesY q v u := Or.comm

/-- A straddling edge is not horizontal. -/
theorem StraddlesY.sub_ne_zero {q u v : Point} (h : StraddlesY q u v) : v.2 - u.2 ≠ 0 := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ne_of_gt (by linarith)
  · exact ne_of_lt (by linarith)

/-- The hit abscissa does not depend on the orientation of a non-horizontal edge. -/
theorem hitX_comm {q u v : Point} (h : v.2 - u.2 ≠ 0) : hitX q u v = hitX q v u := by
  unfold hitX
  have h' : u.2 - v.2 ≠ 0 := fun h0 => h (by linarith)
  field_simp
  ring

/-- **The hit point lies on the edge.**  When the edge straddles the ordinate of `q`, the point
`(hitX q u v, q.2)` is on the closed segment `u v`, with parameter
`t = (q.2 - u.2) / (v.2 - u.2)`. -/
theorem hitX_mem_segment {q u v : Point} (h : StraddlesY q u v) :
    (hitX q u v, q.2) ∈ Chazelle.segment u v := by
  have hd : v.2 - u.2 ≠ 0 := h.sub_ne_zero
  refine ⟨(q.2 - u.2) / (v.2 - u.2), ?_, ?_, ?_⟩
  · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact div_nonneg (by linarith) (by linarith)
    · exact div_nonneg_of_nonpos (by linarith) (by linarith)
  · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [div_le_one (by linarith)]; linarith
    · rw [div_le_one_of_neg (by linarith)]; linarith
  · refine Prod.ext ?_ ?_
    · show hitX q u v = u.1 + (q.2 - u.2) / (v.2 - u.2) * (v.1 - u.1)
      unfold hitX; ring
    · show q.2 = u.2 + (q.2 - u.2) / (v.2 - u.2) * (v.2 - u.2)
      rw [div_mul_cancel₀ _ hd]; ring

/-- The hit point via `Geometry.lerp`. -/
theorem hitX_eq_lerp {q u v : Point} (h : StraddlesY q u v) :
    (hitX q u v, q.2) = Geometry.lerp u v ((q.2 - u.2) / (v.2 - u.2)) := by
  have hd : v.2 - u.2 ≠ 0 := h.sub_ne_zero
  refine Prod.ext ?_ ?_
  · show hitX q u v = u.1 + (q.2 - u.2) / (v.2 - u.2) * (v.1 - u.1)
    unfold hitX; ring
  · show q.2 = u.2 + (q.2 - u.2) / (v.2 - u.2) * (v.2 - u.2)
    rw [div_mul_cancel₀ _ hd]; ring

/-- `HitsRight` unfolded. -/
theorem hitsRight_iff {q u v : Point} :
    HitsRight q u v ↔ StraddlesY q u v ∧ q.1 < hitX q u v := Iff.rfl

/-! ### The program -/

/-- The arithmetic kernel, run only when the edge straddles:
`r7 := qy - uy; r8 := vx - ux; r7 := r7 * r8; r8 := vy - uy; r7 := r7 / r8; r6 := ux + r7;
if qx < r6 then flag := 1`. -/
def edgeHitKernel : Stmt :=
  .seq (block [.subR 7 1 3, .subR 8 4 2, .mulR 7 7 8, .subR 8 5 3, .divR 7 7 8, .addR 6 2 7])
    (.ifLtR 0 6 (.instr (.constN 0 1)) .skip)

/-- `flag := 0; if qy < uy then (if qy < vy then skip else kernel)
else (if qy < vy then kernel else skip)`. -/
def edgeHitStmt : Stmt :=
  .seq (.instr (.constN 0 0))
    (.ifLtR 1 3 (.ifLtR 1 5 .skip edgeHitKernel) (.ifLtR 1 5 edgeHitKernel .skip))

/-! ### Verification -/

section verification
variable {P : Polygon} {W : ℕ}

/-- The kernel: cost `≤ 8`; `rreg 6` receives the hit abscissa; the flag is set to `1` when
`qx < hitX` and left alone otherwise; only `nreg 0` and `rreg 6, 7, 8` are written.  Requires
`vy - uy ≠ 0` (the divisor) and `1 ≤ W` (the flag value). -/
theorem edgeHitKernel_exec (c : Config) (hc : WordsBounded W c) (h1 : 1 ≤ W)
    (hd : c.rreg 5 - c.rreg 3 ≠ 0) :
    ∃ c' k, Exec P W edgeHitKernel c c' k ∧ k ≤ 8 ∧
      c'.rreg 6 = hitX (c.rreg 0, c.rreg 1) (c.rreg 2, c.rreg 3) (c.rreg 4, c.rreg 5) ∧
      (c.rreg 0 < hitX (c.rreg 0, c.rreg 1) (c.rreg 2, c.rreg 3) (c.rreg 4, c.rreg 5) →
        c'.nreg 0 = 1) ∧
      (¬ c.rreg 0 < hitX (c.rreg 0, c.rreg 1) (c.rreg 2, c.rreg 3) (c.rreg 4, c.rreg 5) →
        c'.nreg 0 = c.nreg 0) ∧
      (∀ r, r ≠ 0 → c'.nreg r = c.nreg r) ∧
      (∀ r, r ≠ 6 → r ≠ 7 → r ≠ 8 → c'.rreg r = c.rreg r) ∧
      c'.nmem = c.nmem ∧ c'.rmem = c.rmem ∧ c'.output = c.output := by
  unfold edgeHitKernel
  refine spec_seq ?_
  exec_block
  · -- the divisor `rreg 8 = vy - uy` is nonzero
    config_simp; exact hd
  rw [hitX_mk]
  by_cases hlt :
      c.rreg 0 < c.rreg 2 + (c.rreg 1 - c.rreg 3) * (c.rreg 4 - c.rreg 2) / (c.rreg 5 - c.rreg 3)
  · refine spec_ifLtR_true (by config_simp; exact hlt)
      (spec_instr (Exec.constN ‹_› 0 1 h1) fun _ => ?_)
    refine ⟨by omega, by config_simp, fun _ => by config_simp, fun h => absurd hlt h,
      fun r hr => ?_, fun r h6 h7 h8 => ?_, rfl, rfl, rfl⟩
    · simp [hr]
    · simp [h6, h7, h8]
  · refine spec_ifLtR_false (by config_simp; exact hlt) (spec_skip ‹_› ?_)
    refine ⟨by omega, by config_simp, fun h => absurd h hlt, fun _ => by config_simp,
      fun _ _ => rfl, fun r h6 h7 h8 => ?_, rfl, rfl, rfl⟩
    simp [h6, h7, h8]

/-- The postcondition of `edgeHitStmt` relative to the start configuration `c`. -/
def EdgeHitPost (c c' : Config) : Prop :=
  (c'.nreg 0 = 1 ↔ HitsRight (c.rreg 0, c.rreg 1) (c.rreg 2, c.rreg 3) (c.rreg 4, c.rreg 5)) ∧
  (c'.nreg 0 = 0 ∨ c'.nreg 0 = 1) ∧
  (StraddlesY (c.rreg 0, c.rreg 1) (c.rreg 2, c.rreg 3) (c.rreg 4, c.rreg 5) →
    c'.rreg 6 = hitX (c.rreg 0, c.rreg 1) (c.rreg 2, c.rreg 3) (c.rreg 4, c.rreg 5)) ∧
  (∀ r, r ≠ 0 → c'.nreg r = c.nreg r) ∧
  (∀ r, r ≠ 6 → r ≠ 7 → r ≠ 8 → c'.rreg r = c.rreg r) ∧
  c'.nmem = c.nmem ∧ c'.rmem = c.rmem ∧ c'.output = c.output

/-- The postcondition when the edge does not straddle: only the flag was cleared. -/
theorem edgeHitPost_of_skip (c : Config)
    (hns : ¬ StraddlesY (c.rreg 0, c.rreg 1) (c.rreg 2, c.rreg 3) (c.rreg 4, c.rreg 5)) :
    EdgeHitPost c { c with nreg := upd c.nreg 0 0 } := by
  refine ⟨⟨fun h => absurd h (by config_simp), fun h => absurd h.1 hns⟩, Or.inl (by config_simp),
    fun h => absurd h hns, fun r hr => ?_, fun _ _ _ _ => rfl, rfl, rfl, rfl⟩
  simp [hr]

/-- The postcondition when the edge straddles, from the kernel's postcondition (the kernel
having started with the flag cleared). -/
theorem edgeHitPost_of_kernel (c c' : Config)
    (hs : StraddlesY (c.rreg 0, c.rreg 1) (c.rreg 2, c.rreg 3) (c.rreg 4, c.rreg 5))
    (hx6 : c'.rreg 6 = hitX (c.rreg 0, c.rreg 1) (c.rreg 2, c.rreg 3) (c.rreg 4, c.rreg 5))
    (hf1 : c.rreg 0 < hitX (c.rreg 0, c.rreg 1) (c.rreg 2, c.rreg 3) (c.rreg 4, c.rreg 5) →
      c'.nreg 0 = 1)
    (hf0 : ¬ c.rreg 0 < hitX (c.rreg 0, c.rreg 1) (c.rreg 2, c.rreg 3) (c.rreg 4, c.rreg 5) →
      c'.nreg 0 = 0)
    (hfn : ∀ r, r ≠ 0 → c'.nreg r = c.nreg r)
    (hfr : ∀ r, r ≠ 6 → r ≠ 7 → r ≠ 8 → c'.rreg r = c.rreg r)
    (hnm : c'.nmem = c.nmem) (hrm : c'.rmem = c.rmem) (hout : c'.output = c.output) :
    EdgeHitPost c c' := by
  refine ⟨?_, ?_, fun _ => hx6, hfn, hfr, hnm, hrm, hout⟩
  · by_cases hlt : c.rreg 0 < hitX (c.rreg 0, c.rreg 1) (c.rreg 2, c.rreg 3) (c.rreg 4, c.rreg 5)
    · exact ⟨fun _ => ⟨hs, hlt⟩, fun _ => hf1 hlt⟩
    · rw [hf0 hlt]
      exact ⟨fun h => absurd h (by omega), fun h => absurd h.2 hlt⟩
  · by_cases hlt : c.rreg 0 < hitX (c.rreg 0, c.rreg 1) (c.rreg 2, c.rreg 3) (c.rreg 4, c.rreg 5)
    · exact Or.inr (hf1 hlt)
    · exact Or.inl (hf0 hlt)

/-- Running the kernel from the configuration with the flag cleared establishes the
postcondition, at cost `≤ 8`. -/
theorem edgeHit_kernel_branch (c : Config) (hc : WordsBounded W c) (h1 : 1 ≤ W)
    (hs : StraddlesY (c.rreg 0, c.rreg 1) (c.rreg 2, c.rreg 3) (c.rreg 4, c.rreg 5)) :
    ∃ c' k, Exec P W edgeHitKernel { c with nreg := upd c.nreg 0 0 } c' k ∧ k ≤ 8 ∧
      EdgeHitPost c c' := by
  have hw : WordsBounded W { c with nreg := upd c.nreg 0 0 } :=
    WordsBounded.upd_nreg hc (Nat.zero_le _) c.pc
  have hd : ({ c with nreg := upd c.nreg 0 0 } : Config).rreg 5 -
      ({ c with nreg := upd c.nreg 0 0 } : Config).rreg 3 ≠ 0 := hs.sub_ne_zero
  obtain ⟨c', k, ex, hk, hx6, hf1, hf0, hfn, hfr, hnm, hrm, hout⟩ :=
    edgeHitKernel_exec (P := P) _ hw h1 hd
  config_simp at hx6
  config_simp at hf1
  config_simp at hf0
  config_simp at hfn
  config_simp at hfr
  config_simp at hnm
  config_simp at hrm
  config_simp at hout
  refine ⟨c', k, ex, hk, edgeHitPost_of_kernel c c' hs hx6 hf1 hf0 ?_ hfr hnm hrm hout⟩
  intro r hr
  rw [hfn r hr]
  simp [hr]

/-- **Spec lemma for `edgeHitStmt`.**  From any word-bounded configuration with `1 ≤ W`: cost
`≤ 12`; the flag `nreg 0` is `1` iff the horizontal ray to the right from `q = (rreg 0, rreg 1)`
hits the edge from `u = (rreg 2, rreg 3)` to `v = (rreg 4, rreg 5)` (and is `0` otherwise);
whenever the edge straddles the ordinate of `q` (in particular on a hit) `rreg 6` holds
`hitX q u v`; natural registers `≠ 0`, real registers `∉ {6, 7, 8}`, both memories and the
output are unchanged.  Division is executed only in the straddling case, where the divisor
`vy - uy` is nonzero (this is enforced by the `Exec` semantics). -/
theorem edgeHit_exec (c : Config) (hc : WordsBounded W c) (h1 : 1 ≤ W) :
    ∃ c' k, Exec P W edgeHitStmt c c' k ∧ k ≤ 12 ∧
      (c'.nreg 0 = 1 ↔
        HitsRight (c.rreg 0, c.rreg 1) (c.rreg 2, c.rreg 3) (c.rreg 4, c.rreg 5)) ∧
      (c'.nreg 0 = 0 ∨ c'.nreg 0 = 1) ∧
      (StraddlesY (c.rreg 0, c.rreg 1) (c.rreg 2, c.rreg 3) (c.rreg 4, c.rreg 5) →
        c'.rreg 6 = hitX (c.rreg 0, c.rreg 1) (c.rreg 2, c.rreg 3) (c.rreg 4, c.rreg 5)) ∧
      (∀ r, r ≠ 0 → c'.nreg r = c.nreg r) ∧
      (∀ r, r ≠ 6 → r ≠ 7 → r ≠ 8 → c'.rreg r = c.rreg r) ∧
      c'.nmem = c.nmem ∧ c'.rmem = c.rmem ∧ c'.output = c.output := by
  suffices h : ∃ c' k, Exec P W edgeHitStmt c c' k ∧ k ≤ 12 ∧ EdgeHitPost c c' by
    obtain ⟨c', k, ex, hk, p1, p2, p3, p4, p5, p6, p7, p8⟩ := h
    exact ⟨c', k, ex, hk, p1, p2, p3, p4, p5, p6, p7, p8⟩
  unfold edgeHitStmt
  refine spec_seq (spec_instr (Exec.constN hc 0 0 (Nat.zero_le _)) fun hw₁ => ?_)
  by_cases h13 : c.rreg 1 < c.rreg 3
  · refine spec_ifLtR_true (by config_simp; exact h13) ?_
    by_cases h15 : c.rreg 1 < c.rreg 5
    · -- `qy < uy` and `qy < vy`: no straddle
      refine spec_ifLtR_true (by config_simp; exact h15) (spec_skip hw₁ ?_)
      refine ⟨by omega, edgeHitPost_of_skip c ?_⟩
      rintro (⟨h, -⟩ | ⟨h, -⟩)
      · exact absurd h (not_le.2 h13)
      · exact absurd h (not_le.2 h15)
    · -- `vy ≤ qy < uy`: straddle
      refine spec_ifLtR_false (by config_simp; exact h15) ?_
      have hs : StraddlesY (c.rreg 0, c.rreg 1) (c.rreg 2, c.rreg 3) (c.rreg 4, c.rreg 5) :=
        Or.inr ⟨not_lt.1 h15, h13⟩
      refine spec_use (edgeHit_kernel_branch c hc h1 hs) ?_
      intro c' k hk _ hp
      exact ⟨by omega, hp⟩
  · refine spec_ifLtR_false (by config_simp; exact h13) ?_
    by_cases h15 : c.rreg 1 < c.rreg 5
    · -- `uy ≤ qy < vy`: straddle
      refine spec_ifLtR_true (by config_simp; exact h15) ?_
      have hs : StraddlesY (c.rreg 0, c.rreg 1) (c.rreg 2, c.rreg 3) (c.rreg 4, c.rreg 5) :=
        Or.inl ⟨not_lt.1 h13, h15⟩
      refine spec_use (edgeHit_kernel_branch c hc h1 hs) ?_
      intro c' k hk _ hp
      exact ⟨by omega, hp⟩
    · -- `uy ≤ qy` and `vy ≤ qy`: no straddle
      refine spec_ifLtR_false (by config_simp; exact h15) (spec_skip hw₁ ?_)
      refine ⟨by omega, edgeHitPost_of_skip c ?_⟩
      rintro (⟨-, h⟩ | ⟨-, h⟩)
      · exact absurd h h15
      · exact absurd h h13

end verification

end

end Programs

end Chazelle
