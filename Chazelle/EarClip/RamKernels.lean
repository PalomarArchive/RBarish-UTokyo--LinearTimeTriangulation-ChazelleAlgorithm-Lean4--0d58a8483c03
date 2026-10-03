module

public import Chazelle.EarClip.RamInTriangle
public import Chazelle.EarClip.RamParity

/-!
# RAM kernels for ear clipping, part 4: the verified ear test

`earTestStmt` is the RAM implementation of the arithmetic ear test of
`docs/design-earclip.md` (the criterion of `Chazelle.Ears.isEar_iff`), for the remaining
polygon stored as a successor table (`SuccTable c n l`, see `RamDet.lean`) with the start
index `i = nreg 1 = cyc l 0`, the count `m = nreg 2 = l.length ≥ 3`, the constant
`nreg 4 = 1` and the constant `rreg 16 = 1/2` (`halfInit`).  With `a = P.vtx (cyc l 0)`,
`v = P.vtx (cyc l 1)`, `b = P.vtx (cyc l 2)`:

```
j := next i; k := next j; read a, v, b; rreg 9 := 0; flag := 0; nreg 9 := 0     -- earRead, 11
D := det a v b                                                                  -- detInto, 7
if D < 0 ∨ 0 < D then nreg 9 := 1                                               -- degTest, ≤ 4
if nreg 9 = 1 then                                                              -- ≤ 2 +
  vertexLoop                                (flag := some other vertex inside)  -- ≤ 41 (m-3) + 5
  if flag = 0 then c := midpoint a b; parityLoop  (flag := parity bit)          -- ≤ 5 + 20 m + 5
  else flag := 0                                                                -- 3
```

`earTest_exec`: cost `≤ 61 * m`, and afterwards `nreg 0 = 1` iff
`det a v b ≠ 0 ∧ (∀ p, 3 ≤ p → p < m → P.vtx (cyc l p) ∉ convexHull ℝ {a, v, b}) ∧
parity (Polygon.mk (l.map P.vtx)) (lerp a b (1/2)) = true`, with `nreg 0 ∈ {0, 1}`,
`nreg 5 = j = cyc l 1`, `nreg 6 = k = cyc l 2`, `rreg 6 = det a v b`; the table (`nmem`),
`nreg 1, 2, 3, 4`, all natural registers `≥ 11`, `rreg 16`, all real registers `≥ 22`, `rmem`
and the output are unchanged.  Register layout: see `RamInTriangle.lean`.

**Word bound.**  The natural values written are `0`, `1`, table entries and counters `≤ m`;
all are `≤ W` as soon as the starting configuration is word-bounded (`nreg 2 = m ≤ W`,
`nreg 4 = 1 ≤ W`), so no separate hypothesis on `W` is needed.  In the ear-clipping program
`W = n + 1` (the entries are indices `< n`, the counters `≤ n`).
-/

namespace Chazelle

namespace EarClip

open Machine Machine.Stmt Programs Geometry Jordan

@[expose] public section

/-- The midpoint of `a b` in coordinates. -/
theorem lerp_half (a b : Point) :
    lerp a b (1 / 2) = ((a.1 + b.1) * (1 / 2), (a.2 + b.2) * (1 / 2)) := by
  ext <;> simp [lerp] <;> ring

/-! ### The program -/

/-- `j := next i; k := next j; a := vtx i; v := vtx j; b := vtx k; rreg 9 := 0; flag := 0;
nreg 9 := 0`. -/
def earRead : Stmt :=
  block [.loadN 5 1, .loadN 6 5, .readX 0 1, .readY 1 1, .readX 2 5, .readY 3 5, .readX 4 6,
    .readY 5 6, .constR 9 0, .constN 0 0, .constN 9 0]

/-- `if D < 0 then nreg 9 := 1 else if 0 < D then nreg 9 := 1 else skip` (`D = rreg 6`,
`0 = rreg 9`). -/
def degTest : Stmt :=
  .ifLtR 6 9 (.instr (.constN 9 1)) (.ifLtR 9 6 (.instr (.constN 9 1)) .skip)

/-- `rreg 12 := (a.1 + b.1) * (1/2); rreg 13 := (a.2 + b.2) * (1/2)` (`1/2 = rreg 16`). -/
def midpointStmt : Stmt := block [.addR 12 0 4, .mulR 12 12 16, .addR 13 1 5, .mulR 13 13 16]

/-- `vertexLoop; if flag < 1 then (midpoint; parityLoop) else flag := 0`. -/
def earBody : Stmt :=
  .seq vertexLoop (.ifLtN 0 4 (.seq midpointStmt parityLoop) (.instr (.constN 0 0)))

/-- **The ear test.** -/
def earTestStmt : Stmt :=
  .seq earRead (.seq (detInto 6 7 8 0 1 2 3 4 5) (.seq degTest (.ifLtN 9 4 .skip earBody)))

/-! ### The pieces -/

/-- The degeneracy test: cost `≤ 4`; with `rreg 9 = 0` and `nreg 9 = 0` before, afterwards
`nreg 9 = 1 ↔ rreg 6 ≠ 0` and `nreg 9 ∈ {0, 1}`; nothing else changes. -/
theorem degTest_exec {P : Polygon} {W : ℕ} (c : Config) (hc : WordsBounded W c) (h1 : 1 ≤ W)
    (hz : c.rreg 9 = 0) (h9 : c.nreg 9 = 0) :
    ∃ c' k, Exec P W degTest c c' k ∧ k ≤ 4 ∧ (c'.nreg 9 = 1 ↔ c.rreg 6 ≠ 0) ∧
      (c'.nreg 9 = 0 ∨ c'.nreg 9 = 1) ∧ (∀ r, r ≠ 9 → c'.nreg r = c.nreg r) ∧
      c'.rreg = c.rreg ∧ c'.nmem = c.nmem ∧ c'.rmem = c.rmem ∧ c'.output = c.output := by
  unfold degTest
  by_cases hlt : c.rreg 6 < 0
  · refine spec_ifLtR_true (by rw [hz]; exact hlt)
      (spec_instr (Exec.constN hc 9 1 h1) fun _ => ?_)
    refine ⟨by omega, ?_, Or.inr (by config_simp), fun r hr => by simp [hr], rfl, rfl, rfl, rfl⟩
    config_simp
    exact ⟨fun _ => hlt.ne, fun _ => trivial⟩
  · refine spec_ifLtR_false (by rw [hz]; exact hlt) ?_
    by_cases hgt : (0 : ℝ) < c.rreg 6
    · refine spec_ifLtR_true (by rw [hz]; exact hgt)
        (spec_instr (Exec.constN hc 9 1 h1) fun _ => ?_)
      refine ⟨by omega, ?_, Or.inr (by config_simp), fun r hr => by simp [hr], rfl, rfl, rfl,
        rfl⟩
      config_simp
      exact ⟨fun _ => hgt.ne', fun _ => trivial⟩
    · refine spec_ifLtR_false (by rw [hz]; exact hgt) (spec_skip hc ?_)
      have h60 : c.rreg 6 = 0 := le_antisymm (not_lt.1 hgt) (not_lt.1 hlt)
      refine ⟨by omega, ?_, Or.inl h9, fun _ _ => rfl, rfl, rfl, rfl, rfl⟩
      rw [h9]
      exact ⟨fun h => absurd h (by omega), fun h => absurd h60 h⟩

/-- **The body of the ear test** (run when `D ≠ 0`).  Cost
`≤ 41 * (m - 3) + 20 * m + 15`; afterwards `nreg 0 = 1` iff no remaining vertex other than
`a, v, b` lies in the closed triangle and the midpoint of `a b` has odd parity with respect
to the remaining polygon; `nreg 0 ∈ {0, 1}`; natural registers `∉ {0, 7, 8, 9, 10}`, real
registers `≤ 6`, `9`, `16`, `≥ 22`, both memories and the output are unchanged. -/
theorem earBody_exec {P : Polygon} {W : ℕ} (c : Config) (hc : WordsBounded W c) {n : ℕ}
    {l : List ℕ} (hT : SuccTable c n l) (hm : c.nreg 2 = l.length) (h3 : 3 ≤ l.length)
    (h4 : c.nreg 4 = 1) (hi : c.nreg 1 = cyc l 0) (hk : c.nreg 6 = cyc l 2) (a v b : Point)
    (hA : (c.rreg 0, c.rreg 1) = a) (hV : (c.rreg 2, c.rreg 3) = v) (hB : (c.rreg 4, c.rreg 5) = b)
    (hD : c.rreg 6 = det a v b) (hD0 : det a v b ≠ 0) (hz : c.rreg 9 = 0)
    (hhalf : c.rreg 16 = (1 / 2 : ℝ)) :
    ∃ c' k, Exec P W earBody c c' k ∧ k ≤ 41 * (l.length - 3) + 20 * l.length + 15 ∧
      (c'.nreg 0 = 1 ↔
        (∀ p, 3 ≤ p → p < l.length → P.vtx (cyc l p) ∉ convexHull ℝ ({a, v, b} : Set Point)) ∧
        parity (Polygon.mk (l.map P.vtx)) (lerp a b (1 / 2)) = true) ∧
      (c'.nreg 0 = 0 ∨ c'.nreg 0 = 1) ∧
      (∀ r, r ≠ 0 → r ≠ 7 → r ≠ 8 → r ≠ 9 → r ≠ 10 → c'.nreg r = c.nreg r) ∧
      (∀ r, r ≤ 6 ∨ r = 9 ∨ r = 16 ∨ 22 ≤ r → c'.rreg r = c.rreg r) ∧
      c'.nmem = c.nmem ∧ c'.rmem = c.rmem ∧ c'.output = c.output := by
  unfold earBody
  refine spec_seq (spec_use (vertexLoop_exec c hc hT hm h3 h4 hk a v b hA hV hB hD hD0 hz) ?_)
  intro c₁ k₁ hk₁ hw₁ ⟨h01, hiff, hfn₁, hfr₁, hnm₁, hrm₁, hout₁⟩
  have n4 : c₁.nreg 4 = 1 := by rw [hfn₁ 4 (by omega) (by omega) (by omega) (by omega), h4]
  have efr : ∀ r, r ≤ 6 ∨ r = 9 ∨ r = 16 ∨ 22 ≤ r → c₁.rreg r = c.rreg r := fun r hr =>
    hfr₁ r (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  by_cases hin : ∃ p, 3 ≤ p ∧ p < l.length ∧ P.vtx (cyc l p) ∈ convexHull ℝ ({a, v, b} : Set Point)
  · -- some other vertex is inside: the flag is `1`; clear it
    have h0 : c₁.nreg 0 = 1 := hiff.mpr hin
    refine spec_ifLtN_false (by rw [h0, n4]; omega)
      (spec_instr (Exec.constN hw₁ 0 0 (Nat.zero_le _)) fun _ => ?_)
    refine ⟨by omega, ?_, Or.inl (by config_simp), fun r h0' h7 h8 h9 h10 => ?_, fun r hr => ?_,
      hnm₁, hrm₁, hout₁⟩
    · constructor
      · intro h
        config_simp at h
      · rintro ⟨hall, -⟩
        obtain ⟨p, hp3, hpm, hp⟩ := hin
        exact absurd hp (hall p hp3 hpm)
    · config_simp
      rw [Machine.upd_other _ _ _ h0']
      exact hfn₁ r h0' h7 h8 h9
    · config_simp
      exact efr r hr
  · -- no other vertex inside: the flag is `0`; midpoint and parity
    have h0 : c₁.nreg 0 = 0 := by
      rcases h01 with h | h
      · exact h
      · exact absurd (hiff.mp h) hin
    refine spec_ifLtN_true (by rw [h0, n4]; omega) ?_
    refine spec_seq ?_
    unfold midpointStmt
    exec_block
    refine spec_use (parityLoop_exec _ ‹_› (hT.of_nmem_eq (by config_simp; exact hnm₁))
      (by config_simp; rw [hfn₁ 2 (by omega) (by omega) (by omega) (by omega)]; exact hm)
      (by config_simp; exact n4)
      (by config_simp; rw [hfn₁ 1 (by omega) (by omega) (by omega) (by omega)]; exact hi)) ?_
    intro c₂ k₂ hk₂ hw₂ ⟨h01₂, hiff₂, hfn₂, hfr₂, hnm₂, hrm₂, hout₂⟩
    config_simp at hiff₂
    config_simp at hfn₂
    config_simp at hfr₂
    config_simp at hnm₂
    config_simp at hrm₂
    config_simp at hout₂
    rw [efr 0 (by omega), efr 4 (by omega), efr 16 (by omega), efr 1 (by omega), efr 5 (by omega),
      hhalf] at hiff₂
    have hmid : ((c.rreg 0 + c.rreg 4) * (1 / 2 : ℝ), (c.rreg 1 + c.rreg 5) * (1 / 2 : ℝ)) =
        lerp a b (1 / 2) := by
      rw [lerp_half, ← hA, ← hB]
    rw [hmid] at hiff₂
    refine ⟨by omega, ?_, h01₂, fun r h0' h7 h8 h9 h10 => ?_, fun r hr => ?_, hnm₂.trans hnm₁,
      hrm₂.trans hrm₁, hout₂.trans hout₁⟩
    · rw [hiff₂]
      exact ⟨fun h => ⟨fun p hp3 hpm hp => hin ⟨p, hp3, hpm, hp⟩, h⟩, fun h => h.2⟩
    · rw [hfn₂ r h0' h7 h8 h10]
      exact hfn₁ r h0' h7 h8 h9
    · rw [hfr₂ r (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
      simp only [Machine.upd_other _ _ _ (show r ≠ 13 by omega),
        Machine.upd_other _ _ _ (show r ≠ 12 by omega)]
      exact efr r hr

/-! ### The main theorem -/

/-- **Spec lemma for `earTestStmt`.**  With the successor table `SuccTable c n l` of the
remaining polygon (`m = l.length ≥ 3`), `nreg 1 = i = cyc l 0`, `nreg 2 = m`, `nreg 4 = 1`
and `rreg 16 = 1/2`, and `a = P.vtx (cyc l 0)`, `v = P.vtx (cyc l 1)`, `b = P.vtx (cyc l 2)`:
the ear test executes with cost `≤ 61 * m` and ends with `nreg 0 = 1` iff
`det a v b ≠ 0`, no other remaining vertex `P.vtx (cyc l p)` (`3 ≤ p < m`) lies in the closed
triangle `a v b`, and the midpoint `lerp a b (1/2)` has odd crossing parity with respect to
the remaining polygon `Polygon.mk (l.map P.vtx)`; `nreg 0 ∈ {0, 1}`; `nreg 5 = j = cyc l 1`,
`nreg 6 = k = cyc l 2`; `rreg 6 = det a v b`; natural registers `∉ {0, 5, 6, 7, 8, 9, 10}`
(in particular `nreg 1, 2, 3, 4`), `rreg 16`, real registers `≥ 22`, the natural memory (the
table), the real memory and the output are unchanged.  No hypothesis on `W` beyond the word
bound of `c` is needed. -/
theorem earTest_exec {P : Polygon} {W : ℕ} (c : Config) (hc : WordsBounded W c) {n : ℕ}
    {l : List ℕ} (hT : SuccTable c n l) (hm : c.nreg 2 = l.length) (h3 : 3 ≤ l.length)
    (h4 : c.nreg 4 = 1) (hi : c.nreg 1 = cyc l 0) (hhalf : c.rreg 16 = (1 / 2 : ℝ)) :
    ∃ c' k, Exec P W earTestStmt c c' k ∧ k ≤ 61 * l.length ∧
      (c'.nreg 0 = 1 ↔
        (det (P.vtx (cyc l 0)) (P.vtx (cyc l 1)) (P.vtx (cyc l 2)) ≠ 0 ∧
        (∀ p, 3 ≤ p → p < l.length → P.vtx (cyc l p) ∉ convexHull ℝ
          ({P.vtx (cyc l 0), P.vtx (cyc l 1), P.vtx (cyc l 2)} : Set Point)) ∧
        parity (Polygon.mk (l.map P.vtx)) (lerp (P.vtx (cyc l 0)) (P.vtx (cyc l 2)) (1 / 2)) =
          true)) ∧
      (c'.nreg 0 = 0 ∨ c'.nreg 0 = 1) ∧
      c'.nreg 5 = cyc l 1 ∧ c'.nreg 6 = cyc l 2 ∧
      c'.rreg 6 = det (P.vtx (cyc l 0)) (P.vtx (cyc l 1)) (P.vtx (cyc l 2)) ∧
      (∀ r, r ≠ 0 → r ≠ 5 → r ≠ 6 → r ≠ 7 → r ≠ 8 → r ≠ 9 → r ≠ 10 → c'.nreg r = c.nreg r) ∧
      c'.rreg 16 = c.rreg 16 ∧ (∀ r, 22 ≤ r → c'.rreg r = c.rreg r) ∧
      c'.nmem = c.nmem ∧ c'.rmem = c.rmem ∧ c'.output = c.output := by
  have hl : 0 < l.length := by omega
  have h1 : 1 ≤ W := h4 ▸ hc.1 4
  have hj : c.nmem (c.nreg 1) = cyc l 1 := by rw [hi, hT.nmem_cyc hl]
  have hk : c.nmem (c.nmem (c.nreg 1)) = cyc l 2 := by rw [hj, hT.nmem_cyc hl]
  unfold earTestStmt earRead
  refine spec_seq ?_
  exec_block
  · -- `constN 0 0`
    omega
  · -- `constN 9 0`
    omega
  -- `D := det a v b`
  refine spec_seq (spec_use (detInto_exec 6 7 8 0 1 2 3 4 5 (by omega) (by omega) (by omega)
    (by intro r hr; omega) _ ‹_›) ?_)
  intro c₁ k₁ hk₁ hw₁ ⟨hD, hfr₁, hn₁, hnm₁, hrm₁, hout₁⟩
  config_simp at hD
  config_simp at hfr₁
  config_simp at hn₁
  config_simp at hnm₁
  config_simp at hrm₁
  config_simp at hout₁
  simp only [Prod.mk.eta] at hD
  rw [hk, hj, hi] at hD
  have hz₁ : c₁.rreg 9 = 0 := by rw [hfr₁ 9 (by omega) (by omega) (by omega)]; simp
  have hA₁ : (c₁.rreg 0, c₁.rreg 1) = P.vtx (cyc l 0) := by
    rw [hfr₁ 0 (by omega) (by omega) (by omega), hfr₁ 1 (by omega) (by omega) (by omega), hi]
    simp
  have hV₁ : (c₁.rreg 2, c₁.rreg 3) = P.vtx (cyc l 1) := by
    rw [hfr₁ 2 (by omega) (by omega) (by omega), hfr₁ 3 (by omega) (by omega) (by omega), hj]
    simp
  have hB₁ : (c₁.rreg 4, c₁.rreg 5) = P.vtx (cyc l 2) := by
    rw [hfr₁ 4 (by omega) (by omega) (by omega), hfr₁ 5 (by omega) (by omega) (by omega), hk]
    simp
  have h16₁ : c₁.rreg 16 = c.rreg 16 := by
    rw [hfr₁ 16 (by omega) (by omega) (by omega)]; simp
  have hhi₁ : ∀ r, 22 ≤ r → c₁.rreg r = c.rreg r := fun r hr => by
    rw [hfr₁ r (by omega) (by omega) (by omega)]
    simp [show r ≠ 9 by omega, show r ≠ 5 by omega, show r ≠ 4 by omega, show r ≠ 3 by omega,
      show r ≠ 2 by omega, show r ≠ 1 by omega, show r ≠ 0 by omega]
  have hn₁' : ∀ r, r ≠ 0 → r ≠ 5 → r ≠ 6 → r ≠ 9 → c₁.nreg r = c.nreg r := fun r h0 h5 h6 h9 => by
    rw [hn₁]; simp [h0, h5, h6, h9]
  have hn₁0 : c₁.nreg 0 = 0 := by rw [hn₁]; simp
  have hn₁5 : c₁.nreg 5 = cyc l 1 := by rw [hn₁]; simp [hj]
  have hn₁6 : c₁.nreg 6 = cyc l 2 := by rw [hn₁]; simp [hk]
  have hn₁9 : c₁.nreg 9 = 0 := by rw [hn₁]; simp
  have hn₁4 : c₁.nreg 4 = 1 := by rw [hn₁' 4 (by omega) (by omega) (by omega) (by omega), h4]
  have hn₁1 : c₁.nreg 1 = cyc l 0 := by rw [hn₁' 1 (by omega) (by omega) (by omega) (by omega), hi]
  have hn₁2 : c₁.nreg 2 = l.length := by
    rw [hn₁' 2 (by omega) (by omega) (by omega) (by omega), hm]
  -- the degeneracy test
  refine spec_seq (spec_use (degTest_exec c₁ hw₁ h1 hz₁ hn₁9) ?_)
  intro c₂ k₂ hk₂ hw₂ ⟨hdeg, h01₂, hfn₂, hrr₂, hnm₂, hrm₂, hout₂⟩
  rw [hD] at hdeg
  have n4 : c₂.nreg 4 = 1 := by rw [hfn₂ 4 (by omega), hn₁4]
  have hfr : ∀ r, c₂.rreg r = c₁.rreg r := fun r => by rw [hrr₂]
  by_cases hdet : det (P.vtx (cyc l 0)) (P.vtx (cyc l 1)) (P.vtx (cyc l 2)) = 0
  · -- degenerate: `nreg 9 = 0`, skip; the flag stays `0`
    have h9 : c₂.nreg 9 = 0 := by
      rcases h01₂ with h | h
      · exact h
      · exact absurd hdet (hdeg.mp h)
    refine spec_ifLtN_true (by rw [h9, n4]; omega) (spec_skip hw₂ ?_)
    have e0 : c₂.nreg 0 = 0 := by rw [hfn₂ 0 (by omega), hn₁0]
    refine ⟨by omega, ?_, Or.inl e0, by rw [hfn₂ 5 (by omega), hn₁5],
      by rw [hfn₂ 6 (by omega), hn₁6], by rw [hfr, hD], fun r h0 h5 h6 h7 h8 h9' h10 => ?_,
      by rw [hfr, h16₁], fun r hr => by rw [hfr, hhi₁ r hr], hnm₂.trans hnm₁,
      hrm₂.trans hrm₁, hout₂.trans hout₁⟩
    · rw [e0]
      exact ⟨fun h => absurd h (by omega), fun h => absurd hdet h.1⟩
    · rw [hfn₂ r h9', hn₁' r h0 h5 h6 h9']
  · -- nondegenerate: `nreg 9 = 1`, run the body
    have h9 : c₂.nreg 9 = 1 := hdeg.mpr hdet
    refine spec_ifLtN_false (by rw [h9, n4]; omega) ?_
    refine spec_use (earBody_exec c₂ hw₂ (hT.of_nmem_eq (hnm₂.trans hnm₁))
      (by rw [hfn₂ 2 (by omega), hn₁2]) h3 n4 (by rw [hfn₂ 1 (by omega), hn₁1])
      (by rw [hfn₂ 6 (by omega), hn₁6]) _ _ _ (by rw [hfr, hfr]; exact hA₁)
      (by rw [hfr, hfr]; exact hV₁) (by rw [hfr, hfr]; exact hB₁) (by rw [hfr, hD]) hdet
      (by rw [hfr, hz₁]) (by rw [hfr, h16₁, hhalf])) ?_
    intro c₃ k₃ hk₃ hw₃ ⟨hiff₃, h01₃, hfn₃, hfr₃, hnm₃, hrm₃, hout₃⟩
    refine ⟨by omega, ?_, h01₃, ?_, ?_, ?_, fun r h0 h5 h6 h7 h8 h9' h10 => ?_, ?_,
      fun r hr => ?_, hnm₃.trans (hnm₂.trans hnm₁), hrm₃.trans (hrm₂.trans hrm₁),
      hout₃.trans (hout₂.trans hout₁)⟩
    · rw [hiff₃]
      exact ⟨fun h => ⟨hdet, h⟩, fun h => h.2⟩
    · rw [hfn₃ 5 (by omega) (by omega) (by omega) (by omega) (by omega), hfn₂ 5 (by omega), hn₁5]
    · rw [hfn₃ 6 (by omega) (by omega) (by omega) (by omega) (by omega), hfn₂ 6 (by omega), hn₁6]
    · rw [hfr₃ 6 (by omega), hfr, hD]
    · rw [hfn₃ r h0 h7 h8 h9' h10, hfn₂ r h9', hn₁' r h0 h5 h6 h9']
    · rw [hfr₃ 16 (by omega), hfr, h16₁]
    · rw [hfr₃ r (by omega), hfr, hhi₁ r hr]

end

end EarClip

end Chazelle
