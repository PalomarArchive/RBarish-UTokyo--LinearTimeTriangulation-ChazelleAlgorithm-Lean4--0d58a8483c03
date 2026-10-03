module

public import Chazelle.EarClip.RamDet
public import Chazelle.Geometry.Triangle

/-!
# RAM kernels for ear clipping, part 2: the point-in-triangle test and the vertex loop

## The arithmetic test

For a nondegenerate triangle `a v b` (`D = det a v b ≠ 0`) a point `p` lies in the closed
triangle `convexHull ℝ {a, v, b}` iff `0 ≤ D * det p v b`, `0 ≤ D * det a p b` and
`0 ≤ D * det a v p` (`mem_triangle_iff_sign`, from `Geometry.mem_triangle_iff_bary`: each
barycentric coordinate is `det(...)/D`, and `0 ≤ x / D ↔ 0 ≤ D * x`).

## Register layout (shared by all the ear-test kernels)

| register        | role                                                   |
|-----------------|--------------------------------------------------------|
| `nreg 0`        | output flag                                            |
| `nreg 1`        | `i` (the start index of the remaining polygon)         |
| `nreg 2`        | `m` (its number of vertices)                           |
| `nreg 3`        | `n` (untouched here)                                   |
| `nreg 4`        | the constant `1`                                       |
| `nreg 5`, `6`   | `j = next i`, `k = next j`                             |
| `nreg 7`        | `x`, the cursor walking the successor table            |
| `nreg 8`        | `q`, the position counter                              |
| `nreg 9`        | the flag of `inTriangleKernel` (also: nondegeneracy)   |
| `nreg 10`       | `y = next x` (parity loop)                             |
| `rreg 0, 1`     | `a = vtx i`                                            |
| `rreg 2, 3`     | `v = vtx j`                                            |
| `rreg 4, 5`     | `b = vtx k`                                            |
| `rreg 6`        | `D = det a v b`                                        |
| `rreg 7, 8`     | scratch of `detInto`                                   |
| `rreg 9`        | the constant `0`                                       |
| `rreg 10, 11`   | `p`, the vertex tested against the triangle            |
| `rreg 12, 13`   | `c`, the midpoint of `a b` (parity loop)               |
| `rreg 14`       | `s = D * det(...)`, the sign being tested              |
| `rreg 15`       | the current sub-determinant                            |
| `rreg 16`       | the constant `1/2`                                     |
| `rreg 17 … 21`  | parity loop: `u`, `w`, scratch                         |

## `inTriangleKernel`

Sets `nreg 9 := 1` iff `p = (rreg 10, rreg 11)` is in the closed triangle `a v b` (and `0`
otherwise), given `rreg 6 = D ≠ 0` and `rreg 9 = 0`.  Cost `≤ 32`; writes `nreg 9`,
`rreg 7, 8, 14, 15` (`inTriangleKernel_exec`).

## `vertexLoop`

With the successor table `SuccTable c n l` (`m = l.length ≥ 3`), `nreg 2 = m`, `nreg 4 = 1`,
`nreg 6 = k = l[2]`: walks `x := next k`, i.e. `x = l[3], …, l[m-1]`, runs the kernel on
`P.vtx x`, and sets `nreg 0 := 1` iff some such vertex lies in the closed triangle
(`vertexLoop_exec`).  Cost `≤ 41 * (m - 3) + 5`; writes `nreg 0, 7, 8, 9`,
`rreg 7, 8, 10, 11, 14, 15`; the table is read-only.  The natural values written are the
flag `1 ≤ m ≤ W` (from `nreg 4 = 1`), the counter `q ≤ m = nreg 2 ≤ W` and table entries
(`≤ W` by the word bound), so no hypothesis on `W` beyond `WordsBounded W c` is needed.
-/

namespace Chazelle

namespace EarClip

open Machine Machine.Stmt Programs Geometry

@[expose] public section

/-! ### The mathematics -/

/-- `0 ≤ x / D ↔ 0 ≤ D * x` for `D ≠ 0`. -/
theorem nonneg_div_iff_nonneg_mul (x D : ℝ) (hD : D ≠ 0) : 0 ≤ x / D ↔ 0 ≤ D * x := by
  have hpos : 0 < D * D := mul_self_pos.2 hD
  rw [← mul_div_mul_left x D hD, le_div_iff₀ hpos, zero_mul]

/-- **The arithmetic point-in-triangle test.**  For `det a v b ≠ 0`, `p` is in the closed
triangle iff the three products `D * det(...)` are nonnegative. -/
theorem mem_triangle_iff_sign {a v b : Point} (hD : det a v b ≠ 0) (p : Point) :
    p ∈ convexHull ℝ ({a, v, b} : Set Point) ↔
      0 ≤ det a v b * det p v b ∧ 0 ≤ det a v b * det a p b ∧ 0 ≤ det a v b * det a v p := by
  rw [mem_triangle_iff_bary hD]
  unfold bary₁ bary₂ bary₃
  rw [nonneg_div_iff_nonneg_mul _ _ hD, nonneg_div_iff_nonneg_mul _ _ hD,
    nonneg_div_iff_nonneg_mul _ _ hD]

/-! ### The sign test -/

/-- `rreg 15 := det (…); rreg 14 := rreg 6 * rreg 15`. -/
def signTest (a1 a2 v1 v2 b1 b2 : ℕ) : Stmt :=
  .seq (detInto 15 7 8 a1 a2 v1 v2 b1 b2) (.instr (.mulR 14 6 15))

/-- The sign test: cost `≤ 8`; `rreg 14 = rreg 6 * det(...)`; writes only `rreg 7, 8, 14, 15`.
Requires the six input registers to avoid `7, 8, 15`. -/
theorem signTest_exec {P : Polygon} {W : ℕ} (a1 a2 v1 v2 b1 b2 : ℕ)
    (hin : ∀ r, r = a1 ∨ r = a2 ∨ r = v1 ∨ r = v2 ∨ r = b1 ∨ r = b2 →
      r ≠ 15 ∧ r ≠ 7 ∧ r ≠ 8)
    (c : Config) (hc : WordsBounded W c) :
    ∃ c' k, Exec P W (signTest a1 a2 v1 v2 b1 b2) c c' k ∧ k ≤ 8 ∧
      c'.rreg 14 =
        c.rreg 6 * det (c.rreg a1, c.rreg a2) (c.rreg v1, c.rreg v2) (c.rreg b1, c.rreg b2) ∧
      (∀ r, r ≠ 7 → r ≠ 8 → r ≠ 14 → r ≠ 15 → c'.rreg r = c.rreg r) ∧
      c'.nreg = c.nreg ∧ c'.nmem = c.nmem ∧ c'.rmem = c.rmem ∧ c'.output = c.output := by
  unfold signTest
  refine spec_seq (spec_use (detInto_exec 15 7 8 a1 a2 v1 v2 b1 b2 (by omega) (by omega)
    (by omega) hin c hc) ?_)
  intro c₁ k₁ hk₁ hw₁ ⟨h15, hfr, hn, hnm, hrm, hout⟩
  refine spec_instr (Exec.mulR hw₁ 14 6 15) fun _ => ?_
  refine ⟨by omega, ?_, ?_, ?_, hnm, hrm, hout⟩
  · config_simp; rw [h15, hfr 6 (by omega) (by omega) (by omega)]
  · intro r h7 h8 h14 h15'
    config_simp
    rw [Machine.upd_other _ _ _ h14, hfr r h15' h7 h8]
  · config_simp; exact hn

/-- The input registers `0 … 6, 9, 10, 11` are untouched by a step that writes only
`rreg 7, 8, 14, 15`. -/
theorem inputs_eq {c c₁ : Config}
    (h : ∀ r, r ≠ 7 → r ≠ 8 → r ≠ 14 → r ≠ 15 → c₁.rreg r = c.rreg r) :
    c₁.rreg 0 = c.rreg 0 ∧ c₁.rreg 1 = c.rreg 1 ∧ c₁.rreg 2 = c.rreg 2 ∧ c₁.rreg 3 = c.rreg 3 ∧
    c₁.rreg 4 = c.rreg 4 ∧ c₁.rreg 5 = c.rreg 5 ∧ c₁.rreg 6 = c.rreg 6 ∧ c₁.rreg 9 = c.rreg 9 ∧
    c₁.rreg 10 = c.rreg 10 ∧ c₁.rreg 11 = c.rreg 11 := by
  refine ⟨h 0 ?_ ?_ ?_ ?_, h 1 ?_ ?_ ?_ ?_, h 2 ?_ ?_ ?_ ?_, h 3 ?_ ?_ ?_ ?_, h 4 ?_ ?_ ?_ ?_,
    h 5 ?_ ?_ ?_ ?_, h 6 ?_ ?_ ?_ ?_, h 9 ?_ ?_ ?_ ?_, h 10 ?_ ?_ ?_ ?_, h 11 ?_ ?_ ?_ ?_⟩ <;>
    omega

/-! ### The point-in-triangle kernel -/

/-- `flag := 0; s := D * det p v b; if s < 0 then skip else (s := D * det a p b; if s < 0 then
skip else (s := D * det a v p; if s < 0 then skip else flag := 1))`, with `flag = nreg 9`,
`s = rreg 14`, `D = rreg 6`, `0 = rreg 9`. -/
def inTriangleKernel : Stmt :=
  .seq (.instr (.constN 9 0))
    (.seq (signTest 10 11 2 3 4 5)
      (.ifLtR 14 9 .skip
        (.seq (signTest 0 1 10 11 4 5)
          (.ifLtR 14 9 .skip
            (.seq (signTest 0 1 2 3 10 11)
              (.ifLtR 14 9 .skip (.instr (.constN 9 1))))))))

/-- **Spec lemma for `inTriangleKernel`.**  With `a = (rreg 0, rreg 1)`, `v = (rreg 2, rreg 3)`,
`b = (rreg 4, rreg 5)`, `p = (rreg 10, rreg 11)`, `rreg 6 = det a v b ≠ 0`, `rreg 9 = 0` and
`1 ≤ W`: cost `≤ 32`; `nreg 9 = 1` iff `p` is in the closed triangle `a v b`, and `nreg 9 ∈
{0, 1}`; natural registers `≠ 9`, real registers `∉ {7, 8, 14, 15}`, both memories and the
output are unchanged. -/
theorem inTriangleKernel_exec {P : Polygon} {W : ℕ} (c : Config) (hc : WordsBounded W c)
    (h1 : 1 ≤ W) (a v b p : Point) (hA : (c.rreg 0, c.rreg 1) = a) (hV : (c.rreg 2, c.rreg 3) = v)
    (hB : (c.rreg 4, c.rreg 5) = b) (hP : (c.rreg 10, c.rreg 11) = p)
    (hD : c.rreg 6 = det a v b) (hD0 : det a v b ≠ 0) (hz : c.rreg 9 = 0) :
    ∃ c' k, Exec P W inTriangleKernel c c' k ∧ k ≤ 32 ∧
      (c'.nreg 9 = 1 ↔ p ∈ convexHull ℝ ({a, v, b} : Set Point)) ∧
      (c'.nreg 9 = 0 ∨ c'.nreg 9 = 1) ∧
      (∀ r, r ≠ 9 → c'.nreg r = c.nreg r) ∧
      (∀ r, r ≠ 7 → r ≠ 8 → r ≠ 14 → r ≠ 15 → c'.rreg r = c.rreg r) ∧
      c'.nmem = c.nmem ∧ c'.rmem = c.rmem ∧ c'.output = c.output := by
  simp only [mem_triangle_iff_sign hD0]
  unfold inTriangleKernel
  refine spec_seq (spec_instr (Exec.constN hc 9 0 (Nat.zero_le _)) fun hw₀ => ?_)
  -- first sign test: `D * det p v b`
  refine spec_seq (spec_use (signTest_exec 10 11 2 3 4 5 (by omega) _ hw₀) ?_)
  intro c₁ k₁ hk₁ hw₁ ⟨h14₁, hfr₁, hn₁, hnm₁, hrm₁, hout₁⟩
  config_simp at h14₁
  config_simp at hfr₁
  config_simp at hn₁
  config_simp at hnm₁
  config_simp at hrm₁
  config_simp at hout₁
  rw [hP, hV, hB, hD] at h14₁
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e9, e10, e11⟩ := inputs_eq hfr₁
  have hn₁' : ∀ r, r ≠ 9 → c₁.nreg r = c.nreg r := fun r hr => by rw [hn₁]; simp [hr]
  have hn₁9 : c₁.nreg 9 = 0 := by rw [hn₁]; simp
  by_cases hs₁ : det a v b * det p v b < 0
  · refine spec_ifLtR_true (by rw [h14₁, e9, hz]; exact hs₁) (spec_skip hw₁ ?_)
    refine ⟨by omega, ?_, Or.inl hn₁9, hn₁', hfr₁, hnm₁, hrm₁, hout₁⟩
    rw [hn₁9]
    exact ⟨fun h => absurd h (by omega), fun h => absurd h.1 (not_le.2 hs₁)⟩
  · refine spec_ifLtR_false (by rw [h14₁, e9, hz]; exact hs₁) ?_
    -- second sign test: `D * det a p b`
    refine spec_seq (spec_use (signTest_exec 0 1 10 11 4 5 (by omega) _ hw₁) ?_)
    intro c₂ k₂ hk₂ hw₂ ⟨h14₂, hfr₂, hn₂, hnm₂, hrm₂, hout₂⟩
    rw [e0, e1, e10, e11, e4, e5, e6, hA, hP, hB, hD] at h14₂
    obtain ⟨f0, f1, f2, f3, f4, f5, f6, f9, f10, f11⟩ := inputs_eq hfr₂
    have hn₂' : ∀ r, r ≠ 9 → c₂.nreg r = c.nreg r := fun r hr => by rw [hn₂]; exact hn₁' r hr
    have hn₂9 : c₂.nreg 9 = 0 := by rw [hn₂]; exact hn₁9
    have hfr₂' : ∀ r, r ≠ 7 → r ≠ 8 → r ≠ 14 → r ≠ 15 → c₂.rreg r = c.rreg r :=
      fun r h7 h8 h14 h15 => by rw [hfr₂ r h7 h8 h14 h15, hfr₁ r h7 h8 h14 h15]
    by_cases hs₂ : det a v b * det a p b < 0
    · refine spec_ifLtR_true (by rw [h14₂, f9, e9, hz]; exact hs₂) (spec_skip hw₂ ?_)
      refine ⟨by omega, ?_, Or.inl hn₂9, hn₂', hfr₂', hnm₂.trans hnm₁, hrm₂.trans hrm₁,
        hout₂.trans hout₁⟩
      rw [hn₂9]
      exact ⟨fun h => absurd h (by omega), fun h => absurd h.2.1 (not_le.2 hs₂)⟩
    · refine spec_ifLtR_false (by rw [h14₂, f9, e9, hz]; exact hs₂) ?_
      -- third sign test: `D * det a v p`
      refine spec_seq (spec_use (signTest_exec 0 1 2 3 10 11 (by omega) _ hw₂) ?_)
      intro c₃ k₃ hk₃ hw₃ ⟨h14₃, hfr₃, hn₃, hnm₃, hrm₃, hout₃⟩
      rw [f0, f1, f2, f3, f10, f11, f6, e0, e1, e2, e3, e10, e11, e6, hA, hV, hP, hD] at h14₃
      obtain ⟨-, -, -, -, -, -, -, g9, -, -⟩ := inputs_eq hfr₃
      have hn₃' : ∀ r, r ≠ 9 → c₃.nreg r = c.nreg r := fun r hr => by rw [hn₃]; exact hn₂' r hr
      have hn₃9 : c₃.nreg 9 = 0 := by rw [hn₃]; exact hn₂9
      have hfr₃' : ∀ r, r ≠ 7 → r ≠ 8 → r ≠ 14 → r ≠ 15 → c₃.rreg r = c.rreg r :=
        fun r h7 h8 h14 h15 => by rw [hfr₃ r h7 h8 h14 h15, hfr₂' r h7 h8 h14 h15]
      have hnm₃' : c₃.nmem = c.nmem := hnm₃.trans (hnm₂.trans hnm₁)
      have hrm₃' : c₃.rmem = c.rmem := hrm₃.trans (hrm₂.trans hrm₁)
      have hout₃' : c₃.output = c.output := hout₃.trans (hout₂.trans hout₁)
      by_cases hs₃ : det a v b * det a v p < 0
      · refine spec_ifLtR_true (by rw [h14₃, g9, f9, e9, hz]; exact hs₃) (spec_skip hw₃ ?_)
        refine ⟨by omega, ?_, Or.inl hn₃9, hn₃', hfr₃', hnm₃', hrm₃', hout₃'⟩
        rw [hn₃9]
        exact ⟨fun h => absurd h (by omega), fun h => absurd h.2.2 (not_le.2 hs₃)⟩
      · refine spec_ifLtR_false (by rw [h14₃, g9, f9, e9, hz]; exact hs₃)
          (spec_instr (Exec.constN hw₃ 9 1 h1) fun _ => ?_)
        refine ⟨by omega, ?_, Or.inr (by config_simp), fun r hr => ?_, hfr₃', hnm₃', hrm₃',
          hout₃'⟩
        · config_simp
          exact ⟨fun _ => ⟨not_lt.1 hs₁, not_lt.1 hs₂, not_lt.1 hs₃⟩, fun _ => trivial⟩
        · config_simp
          rw [Machine.upd_other _ _ _ hr]
          exact hn₃' r hr

/-! ### The vertex loop -/

/-- `flag := 0; x := next k; q := 3`. -/
def vertexInit : Stmt := block [.constN 0 0, .loadN 7 6, .constN 8 3]

/-- `if nreg 9 < 1 then skip else flag := 1`: accumulate the kernel's answer. -/
def vertexFlag : Stmt := .ifLtN 9 4 .skip (.instr (.constN 0 1))

/-- The loop body: `p := vtx x; kernel; accumulate; x := next x; q := q + 1`. -/
def vertexBody : Stmt :=
  .seq (block [.readX 10 7, .readY 11 7])
    (.seq inTriangleKernel (.seq vertexFlag (block [.loadN 7 7, .addN 8 8 4])))

/-- `init; while q < m do body`. -/
def vertexLoop : Stmt := .seq vertexInit (.whileLtN 8 2 vertexBody)

/-- **The loop body.**  Cost `≤ 39`; `q` is incremented, `x := next x`; the flag `nreg 0` is set
to `1` if `vtx x` is in the closed triangle and left alone otherwise.  Requires `nreg 4 = 1`,
`q + 1 ≤ W`, `1 ≤ W`, the triangle registers and `rreg 6 = D ≠ 0`, `rreg 9 = 0`. -/
theorem vertexBody_exec {P : Polygon} {W : ℕ} (c : Config) (hc : WordsBounded W c) (h1 : 1 ≤ W)
    (h4 : c.nreg 4 = 1) (hW : c.nreg 8 + 1 ≤ W) (a v b : Point)
    (hA : (c.rreg 0, c.rreg 1) = a) (hV : (c.rreg 2, c.rreg 3) = v) (hB : (c.rreg 4, c.rreg 5) = b)
    (hD : c.rreg 6 = det a v b) (hD0 : det a v b ≠ 0) (hz : c.rreg 9 = 0) :
    ∃ c' k, Exec P W vertexBody c c' k ∧ k ≤ 39 ∧
      c'.nreg 8 = c.nreg 8 + 1 ∧ c'.nreg 7 = c.nmem (c.nreg 7) ∧
      (P.vtx (c.nreg 7) ∈ convexHull ℝ ({a, v, b} : Set Point) → c'.nreg 0 = 1) ∧
      (P.vtx (c.nreg 7) ∉ convexHull ℝ ({a, v, b} : Set Point) → c'.nreg 0 = c.nreg 0) ∧
      (∀ r, r ≠ 0 → r ≠ 7 → r ≠ 8 → r ≠ 9 → c'.nreg r = c.nreg r) ∧
      (∀ r, r ≠ 7 → r ≠ 8 → r ≠ 10 → r ≠ 11 → r ≠ 14 → r ≠ 15 → c'.rreg r = c.rreg r) ∧
      c'.nmem = c.nmem ∧ c'.rmem = c.rmem ∧ c'.output = c.output := by
  unfold vertexBody
  refine spec_seq ?_
  exec_block
  -- the kernel
  refine spec_seq (spec_use (inTriangleKernel_exec _ ‹_› h1 a v b (P.vtx (c.nreg 7))
    (by config_simp; exact hA) (by config_simp; exact hV) (by config_simp; exact hB)
    (by config_simp) (by config_simp; exact hD) hD0 (by config_simp; exact hz)) ?_)
  intro c₁ k₁ hk₁ hw₁ ⟨hflag, h01, hfn₁, hfr₁, hnm₁, hrm₁, hout₁⟩
  config_simp at hfn₁
  config_simp at hfr₁
  config_simp at hnm₁
  config_simp at hrm₁
  config_simp at hout₁
  have n4 : c₁.nreg 4 = 1 := by rw [hfn₁ 4 (by omega)]; exact h4
  have n7 : c₁.nreg 7 = c.nreg 7 := hfn₁ 7 (by omega)
  have n8 : c₁.nreg 8 = c.nreg 8 := hfn₁ 8 (by omega)
  have n0 : c₁.nreg 0 = c.nreg 0 := hfn₁ 0 (by omega)
  have hfr₁' : ∀ r, r ≠ 7 → r ≠ 8 → r ≠ 10 → r ≠ 11 → r ≠ 14 → r ≠ 15 →
      c₁.rreg r = c.rreg r := by
    intro r h7 h8 h10 h11 h14 h15
    rw [hfr₁ r h7 h8 h14 h15]
    simp [h10, h11]
  refine spec_seq ?_
  unfold vertexFlag
  by_cases hin : P.vtx (c.nreg 7) ∈ convexHull ℝ ({a, v, b} : Set Point)
  · have h9 : c₁.nreg 9 = 1 := hflag.mpr hin
    refine spec_ifLtN_false (by rw [h9, n4]; omega)
      (spec_instr (Exec.constN hw₁ 0 1 h1) fun hw₂ => ?_)
    exec_block
    · config_simp; rw [n8, n4]; exact hW
    · refine ⟨by omega, ?_, ?_, fun _ => by config_simp, fun h => absurd hin h, ?_, ?_, ?_, ?_, ?_⟩
      · config_simp; rw [n8, n4]
      · config_simp; rw [hnm₁, n7]
      · intro r h0 h7 h8 h9'
        config_simp
        rw [Machine.upd_other _ _ _ h8, Machine.upd_other _ _ _ h7, Machine.upd_other _ _ _ h0]
        exact hfn₁ r h9'
      · intro r h7 h8 h10 h11 h14 h15
        config_simp
        exact hfr₁' r h7 h8 h10 h11 h14 h15
      · config_simp; exact hnm₁
      · config_simp; exact hrm₁
      · config_simp; exact hout₁
  · have h9 : c₁.nreg 9 = 0 := by
      rcases h01 with h | h
      · exact h
      · exact absurd (hflag.mp h) hin
    refine spec_ifLtN_true (by rw [h9, n4]; omega) (spec_skip hw₁ ?_)
    exec_block
    · config_simp; rw [n8, n4]; exact hW
    · refine ⟨by omega, ?_, ?_, fun h => absurd h hin, fun _ => ?_, ?_, ?_, ?_, ?_, ?_⟩
      · config_simp; rw [n8, n4]
      · config_simp; rw [hnm₁, n7]
      · config_simp; exact n0
      · intro r h0 h7 h8 h9'
        config_simp
        rw [Machine.upd_other _ _ _ h8, Machine.upd_other _ _ _ h7]
        exact hfn₁ r h9'
      · intro r h7 h8 h10 h11 h14 h15
        config_simp
        exact hfr₁' r h7 h8 h10 h11 h14 h15
      · config_simp; exact hnm₁
      · config_simp; exact hrm₁
      · config_simp; exact hout₁

/-- The loop invariant of `vertexLoop`, relative to the configuration `c₀` at loop entry:
word bound, `nreg 2 = m`, `nreg 4 = 1`, `3 ≤ q ≤ m`, `x = cyc l q`, the flag is `0` or `1` and
is `1` iff some vertex `l[p]` with `3 ≤ p < q` is in the closed triangle, and the frame. -/
def VertexInv (P : Polygon) (W : ℕ) (c₀ : Config) (l : List ℕ) (a v b : Point) (c : Config) :
    Prop :=
  WordsBounded W c ∧ c.nreg 2 = l.length ∧ c.nreg 4 = 1 ∧ 3 ≤ c.nreg 8 ∧ c.nreg 8 ≤ l.length ∧
    c.nreg 7 = cyc l (c.nreg 8) ∧ (c.nreg 0 = 0 ∨ c.nreg 0 = 1) ∧
    (c.nreg 0 = 1 ↔ ∃ p, 3 ≤ p ∧ p < c.nreg 8 ∧
      P.vtx (cyc l p) ∈ convexHull ℝ ({a, v, b} : Set Point)) ∧
    (∀ r, r ≠ 0 → r ≠ 7 → r ≠ 8 → r ≠ 9 → c.nreg r = c₀.nreg r) ∧
    (∀ r, r ≠ 7 → r ≠ 8 → r ≠ 10 → r ≠ 11 → r ≠ 14 → r ≠ 15 → c.rreg r = c₀.rreg r) ∧
    c.nmem = c₀.nmem ∧ c.rmem = c₀.rmem ∧ c.output = c₀.output

/-- One iteration preserves the invariant, costs `≤ 39`, and decreases `m - q`. -/
theorem vertexBody_inv {P : Polygon} {W : ℕ} {n : ℕ} {l : List ℕ} (c₀ : Config)
    (hT : SuccTable c₀ n l) (a v b : Point)
    (hA : (c₀.rreg 0, c₀.rreg 1) = a) (hV : (c₀.rreg 2, c₀.rreg 3) = v)
    (hB : (c₀.rreg 4, c₀.rreg 5) = b) (hD : c₀.rreg 6 = det a v b) (hD0 : det a v b ≠ 0)
    (hz : c₀.rreg 9 = 0) (c : Config) (hI : VertexInv P W c₀ l a v b c)
    (ht : c.nreg 8 < c.nreg 2) :
    ∃ c' k, Exec P W vertexBody c c' k ∧ VertexInv P W c₀ l a v b c' ∧ k ≤ 39 ∧
      l.length - c'.nreg 8 < l.length - c.nreg 8 := by
  obtain ⟨hw, hn2, h4, hq3, hqm, hx, h01, hiff, hfn, hfr, hnm, hrm, hout⟩ := hI
  have hl : 0 < l.length := by omega
  have hmW : l.length ≤ W := hn2 ▸ hw.1 2
  have h1 : 1 ≤ W := h4 ▸ hw.1 4
  have e := fun r => hfr r
  obtain ⟨c', k, ex, hk, hq', hx', hin1, hin0, hfn', hfr', hnm', hrm', hout'⟩ :=
    vertexBody_exec (P := P) c hw h1 h4 (by omega) a v b
      (by rw [e 0 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
        e 1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; exact hA)
      (by rw [e 2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
        e 3 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; exact hV)
      (by rw [e 4 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
        e 5 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; exact hB)
      (by rw [e 6 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; exact hD)
      hD0
      (by rw [e 9 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; exact hz)
  refine ⟨c', k, ex, ?_, hk, by omega⟩
  have hx'' : c'.nreg 7 = cyc l (c'.nreg 8) := by
    rw [hx', hq', hx, hnm, hT.nmem_cyc hl]
  refine ⟨ex.wb_right, by rw [hfn' 2 (by omega) (by omega) (by omega) (by omega), hn2],
    by rw [hfn' 4 (by omega) (by omega) (by omega) (by omega), h4], by omega, by omega, hx'',
    ?_, ?_, fun r h0 h7 h8 h9 => by rw [hfn' r h0 h7 h8 h9, hfn r h0 h7 h8 h9],
    fun r h7 h8 h10 h11 h14 h15 => by
      rw [hfr' r h7 h8 h10 h11 h14 h15, hfr r h7 h8 h10 h11 h14 h15],
    hnm'.trans hnm, hrm'.trans hrm, hout'.trans hout⟩
  · by_cases hin : P.vtx (c.nreg 7) ∈ convexHull ℝ ({a, v, b} : Set Point)
    · exact Or.inr (hin1 hin)
    · rw [hin0 hin]; exact h01
  · rw [hq']
    by_cases hin : P.vtx (c.nreg 7) ∈ convexHull ℝ ({a, v, b} : Set Point)
    · rw [hin1 hin]
      exact ⟨fun _ => ⟨c.nreg 8, hq3, by omega, hx ▸ hin⟩, fun _ => rfl⟩
    · rw [hin0 hin, hiff]
      constructor
      · rintro ⟨p, hp3, hpq, hp⟩
        exact ⟨p, hp3, by omega, hp⟩
      · rintro ⟨p, hp3, hpq, hp⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hpq with hpq | rfl
        · exact ⟨p, hp3, hpq, hp⟩
        · exact absurd (hx ▸ hp) hin

/-- **Spec lemma for `vertexLoop`.**  With the successor table `SuccTable c n l`,
`m = l.length ≥ 3`, `nreg 2 = m`, `nreg 4 = 1`, `nreg 6 = k = cyc l 2`, the triangle
`a = (rreg 0, rreg 1)`, `v = (rreg 2, rreg 3)`, `b = (rreg 4, rreg 5)`, `rreg 6 = det a v b ≠ 0`
and `rreg 9 = 0`: cost `≤ 41 * (m - 3) + 5`; `nreg 0 ∈ {0, 1}` and `nreg 0 = 1` iff some
remaining vertex `P.vtx (cyc l p)` with `3 ≤ p < m` lies in the closed triangle `a v b`;
natural registers `∉ {0, 7, 8, 9}`, real registers `∉ {7, 8, 10, 11, 14, 15}`, both memories
(in particular the table) and the output are unchanged.  No hypothesis on `W` beyond the word
bound of `c` is needed. -/
theorem vertexLoop_exec {P : Polygon} {W : ℕ} (c : Config) (hc : WordsBounded W c) {n : ℕ}
    {l : List ℕ} (hT : SuccTable c n l) (hm : c.nreg 2 = l.length) (h3 : 3 ≤ l.length)
    (h4 : c.nreg 4 = 1) (hk : c.nreg 6 = cyc l 2) (a v b : Point)
    (hA : (c.rreg 0, c.rreg 1) = a) (hV : (c.rreg 2, c.rreg 3) = v) (hB : (c.rreg 4, c.rreg 5) = b)
    (hD : c.rreg 6 = det a v b) (hD0 : det a v b ≠ 0) (hz : c.rreg 9 = 0) :
    ∃ c' k, Exec P W vertexLoop c c' k ∧ k ≤ 41 * (l.length - 3) + 5 ∧
      (c'.nreg 0 = 0 ∨ c'.nreg 0 = 1) ∧
      (c'.nreg 0 = 1 ↔ ∃ p, 3 ≤ p ∧ p < l.length ∧
        P.vtx (cyc l p) ∈ convexHull ℝ ({a, v, b} : Set Point)) ∧
      (∀ r, r ≠ 0 → r ≠ 7 → r ≠ 8 → r ≠ 9 → c'.nreg r = c.nreg r) ∧
      (∀ r, r ≠ 7 → r ≠ 8 → r ≠ 10 → r ≠ 11 → r ≠ 14 → r ≠ 15 → c'.rreg r = c.rreg r) ∧
      c'.nmem = c.nmem ∧ c'.rmem = c.rmem ∧ c'.output = c.output := by
  have hmW : l.length ≤ W := hm ▸ hc.1 2
  have hl : 0 < l.length := by omega
  unfold vertexLoop vertexInit
  refine spec_seq ?_
  exec_block
  · -- `constN 0 0`
    omega
  · -- `constN 8 3`
    omega
  refine spec_imp (Exec.whileLtN_bounded (VertexInv P W c l a v b) (fun d => l.length - d.nreg 8)
    39 (fun _ h => h.1)
    (fun d hI ht => vertexBody_inv (P := P) (W := W) c hT a v b hA hV hB hD hD0 hz d hI ht) ?_) ?_
  · -- the invariant at entry: `flag = 0`, `x = next k = cyc l 3`, `q = 3`
    refine ⟨‹_›, by config_simp; exact hm, by config_simp; exact h4, by config_simp; omega,
      by config_simp; exact h3, ?_, Or.inl (by config_simp), ?_, fun r h0 h7 h8 h9 => ?_,
      fun _ _ _ _ _ _ _ => rfl, rfl, rfl, rfl⟩
    · config_simp
      rw [hk, hT.nmem_cyc hl]
    · constructor
      · intro h
        config_simp at h
      · rintro ⟨p, hp3, hp, -⟩
        config_simp at hp
        omega
    · config_simp
      rw [Machine.upd_other _ _ _ h8, Machine.upd_other _ _ _ h7, Machine.upd_other _ _ _ h0]
  · rintro c' k ⟨⟨hw, hn2, h4', hq3, hqm, hx, h01, hiff, hfn, hfr, hnm, hrm, hout⟩, hexit, hk⟩
    config_simp at hk
    rw [hn2] at hexit
    have hq : c'.nreg 8 = l.length := by omega
    rw [hq] at hiff
    exact ⟨by omega, h01, hiff, hfn, hfr, hnm, hrm, hout⟩

end

end EarClip

end Chazelle
