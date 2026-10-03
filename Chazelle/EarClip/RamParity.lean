module

public import Chazelle.EarClip.RamDet
public import Chazelle.Jordan.Parity

/-!
# RAM kernels for ear clipping, part 3: the crossing parity of the remaining polygon

The remaining polygon with index list `l` is `Polygon.mk (l.map P.vtx)`: its `n` is
`l.length` and its vertex `p < l.length` is `P.vtx (cyc l p)` (`subPoly_vtx`); its crossing
sum at `z` is `∑ q ∈ range l.length, crossInd z (P.vtx (cyc l q)) (P.vtx (cyc l (q + 1)))`
(`crossSum_subPoly`).

## The crossing kernel

`crossKernel` implements `Chazelle.Jordan.crosses z u w` division-free, exactly as defined
in `Jordan/Parity.lean`, for `z = (rreg 12, rreg 13)`, `u = (rreg 17, rreg 18)`,
`w = (rreg 19, rreg 20)`, and toggles the bit `nreg 0` (`nreg 0 := nreg 4 - nreg 0` with
`nreg 4 = 1`) when the edge crosses the upward ray from `z`.  Cost `≤ 11`; writes `nreg 0`,
`rreg 7, 8, 21` (`crossKernel_exec`).

## The parity loop

`parityLoop`: `nreg 0 := 0; x := i; q := 0; while q < m do (u := vtx x; y := next x;
w := vtx y; crossKernel; x := y; q := q + 1)`.  With the successor table `SuccTable c n l`,
`nreg 1 = i = cyc l 0`, `nreg 2 = m = l.length`, `nreg 4 = 1`: afterwards `nreg 0 ∈ {0, 1}` and
`nreg 0 = 1 ↔ parity (Polygon.mk (l.map P.vtx)) (rreg 12, rreg 13) = true`
(`parityLoop_exec`).  Cost `≤ 20 * m + 5`; writes `nreg 0, 7, 8, 10`,
`rreg 7, 8, 17, 18, 19, 20, 21`; the table is read-only.  No hypothesis on `W` beyond the word
bound of `c` is needed (the counter stays `≤ m = nreg 2 ≤ W`).
-/

namespace Chazelle

namespace EarClip

open Machine Machine.Stmt Programs Jordan

@[expose] public section

/-! ### The remaining polygon -/

/-- The remaining polygon has `l.length` vertices. -/
theorem subPoly_n (P : Polygon) (l : List ℕ) : (Polygon.mk (l.map P.vtx)).n = l.length := by
  simp [Polygon.n]

/-- Vertex `i < l.length` of the remaining polygon is `P.vtx (cyc l i) = P.vtx l[i]`. -/
theorem subPoly_vtx (P : Polygon) (l : List ℕ) {i : ℕ} (hi : i < l.length) :
    (Polygon.mk (l.map P.vtx)).vtx i = P.vtx (cyc l i) := by
  rw [cyc_eq_getElem l hi]
  simp [Polygon.vtx, List.getD_eq_getElem?_getD, hi]

/-- The crossing sum of the remaining polygon, as a sum over cyclic positions. -/
theorem crossSum_subPoly (P : Polygon) (l : List ℕ) (z : Point) :
    crossSum (Polygon.mk (l.map P.vtx)) z =
      ∑ q ∈ Finset.range l.length, crossInd z (P.vtx (cyc l q)) (P.vtx (cyc l (q + 1))) := by
  unfold crossSum
  rw [subPoly_n]
  refine Finset.sum_congr rfl fun q hq => ?_
  rw [Finset.mem_range] at hq
  rw [subPoly_vtx P l hq, subPoly_vtx P l (Nat.mod_lt _ (by omega)), cyc_mod]

/-- In `ZMod 2`: `x + 1 = 1 ↔ ¬ x = 1`. -/
theorem zmod_two_add_one_eq_one_iff (x : ZMod 2) : x + 1 = 1 ↔ ¬ x = 1 := by
  revert x; decide

/-! ### The crossing kernel -/

/-- One half of the crossing test, for `z = (rreg 12, rreg 13)` and an edge from
`u = (rreg ux, rreg uy)` to `w = (rreg wx, rreg wy)`:
`r7 := (z.2 - u.2) * (w.1 - u.1); r8 := (w.2 - u.2) * (z.1 - u.1); if r7 < r8 then
nreg 0 := nreg 4 - nreg 0`. -/
def crossTest (ux uy wx wy : ℕ) : Stmt :=
  .seq (block [.subR 7 13 uy, .subR 8 wx ux, .mulR 7 7 8, .subR 8 wy uy, .subR 21 12 ux,
      .mulR 8 8 21])
    (.ifLtR 7 8 (.instr (.subN 0 4 0)) .skip)

set_option linter.unusedSimpArgs false in
/-- The half test: cost `≤ 8`; the bit `nreg 0` becomes `nreg 4 - nreg 0` when the product
inequality holds and is unchanged otherwise; writes only `nreg 0` and `rreg 7, 8, 21`.
Requires the four input registers to avoid `7, 8, 21`. -/
theorem crossTest_exec {P : Polygon} {W : ℕ} (ux uy wx wy : ℕ)
    (hin : ∀ r, r = ux ∨ r = uy ∨ r = wx ∨ r = wy → r ≠ 7 ∧ r ≠ 8 ∧ r ≠ 21)
    (c : Config) (hc : WordsBounded W c) :
    ∃ c' k, Exec P W (crossTest ux uy wx wy) c c' k ∧ k ≤ 8 ∧
      ((c.rreg 13 - c.rreg uy) * (c.rreg wx - c.rreg ux) <
          (c.rreg wy - c.rreg uy) * (c.rreg 12 - c.rreg ux) → c'.nreg 0 = c.nreg 4 - c.nreg 0) ∧
      (¬ (c.rreg 13 - c.rreg uy) * (c.rreg wx - c.rreg ux) <
          (c.rreg wy - c.rreg uy) * (c.rreg 12 - c.rreg ux) → c'.nreg 0 = c.nreg 0) ∧
      (∀ r, r ≠ 0 → c'.nreg r = c.nreg r) ∧
      (∀ r, r ≠ 7 → r ≠ 8 → r ≠ 21 → c'.rreg r = c.rreg r) ∧
      c'.nmem = c.nmem ∧ c'.rmem = c.rmem ∧ c'.output = c.output := by
  obtain ⟨hux7, hux8, hux21⟩ := hin ux (by simp)
  obtain ⟨huy7, huy8, huy21⟩ := hin uy (by simp)
  obtain ⟨hwx7, hwx8, hwx21⟩ := hin wx (by simp)
  obtain ⟨hwy7, hwy8, hwy21⟩ := hin wy (by simp)
  unfold crossTest
  refine spec_seq ?_
  exec_block
  by_cases hlt : (c.rreg 13 - c.rreg uy) * (c.rreg wx - c.rreg ux) <
      (c.rreg wy - c.rreg uy) * (c.rreg 12 - c.rreg ux)
  · refine spec_ifLtR_true ?_ (spec_instr (Exec.subN ‹_› 0 4 0) fun _ => ?_)
    · config_simp
      simp only [Machine.upd_same, Machine.upd_other, hux7, hux8, hux21, huy7, huy8, huy21,
        hwx7, hwx8, hwx21, hwy7, hwy8, hwy21, ne_eq, not_false_eq_true]
      exact hlt
    · refine ⟨by omega, fun _ => by config_simp, fun h => absurd hlt h, fun r hr => ?_,
        fun r h7 h8 h21 => ?_, rfl, rfl, rfl⟩
      · simp [hr]
      · simp [h7, h8, h21]
  · refine spec_ifLtR_false ?_ (spec_skip ‹_› ?_)
    · config_simp
      simp only [Machine.upd_same, Machine.upd_other, hux7, hux8, hux21, huy7, huy8, huy21,
        hwx7, hwx8, hwx21, hwy7, hwy8, hwy21, ne_eq, not_false_eq_true]
      exact hlt
    · refine ⟨by omega, fun h => absurd h hlt, fun _ => rfl, fun _ _ => rfl,
        fun r h7 h8 h21 => ?_, rfl, rfl, rfl⟩
      simp [h7, h8, h21]

/-- The crossing kernel: `if z.1 < u.1 then (if z.1 < w.1 then skip else test (w, u))
else (if z.1 < w.1 then test (u, w) else skip)`, i.e. `Jordan.crosses z u w` with
`u.1 ≤ z.1` written as `¬ (z.1 < u.1)`. -/
def crossKernel : Stmt :=
  .ifLtR 12 17 (.ifLtR 12 19 .skip (crossTest 19 20 17 18))
    (.ifLtR 12 19 (crossTest 17 18 19 20) .skip)

/-- **Spec lemma for `crossKernel`.**  With `nreg 4 = 1`: cost `≤ 11`; the bit `nreg 0` is
toggled (`nreg 0 := 1 - nreg 0`) exactly when the edge `u w` crosses the upward ray from `z`
(`Jordan.crosses z u w`, `z = (rreg 12, rreg 13)`, `u = (rreg 17, rreg 18)`,
`w = (rreg 19, rreg 20)`); natural registers `≠ 0`, real registers `∉ {7, 8, 21}`, both
memories and the output are unchanged. -/
theorem crossKernel_exec {P : Polygon} {W : ℕ} (c : Config) (hc : WordsBounded W c)
    (h4 : c.nreg 4 = 1) :
    ∃ c' k, Exec P W crossKernel c c' k ∧ k ≤ 11 ∧
      (crosses (c.rreg 12, c.rreg 13) (c.rreg 17, c.rreg 18) (c.rreg 19, c.rreg 20) →
        c'.nreg 0 = 1 - c.nreg 0) ∧
      (¬ crosses (c.rreg 12, c.rreg 13) (c.rreg 17, c.rreg 18) (c.rreg 19, c.rreg 20) →
        c'.nreg 0 = c.nreg 0) ∧
      (∀ r, r ≠ 0 → c'.nreg r = c.nreg r) ∧
      (∀ r, r ≠ 7 → r ≠ 8 → r ≠ 21 → c'.rreg r = c.rreg r) ∧
      c'.nmem = c.nmem ∧ c'.rmem = c.rmem ∧ c'.output = c.output := by
  unfold crossKernel
  by_cases h1 : c.rreg 12 < c.rreg 17
  · refine spec_ifLtR_true h1 ?_
    by_cases h2 : c.rreg 12 < c.rreg 19
    · -- `z.1 < u.1` and `z.1 < w.1`: no crossing
      refine spec_ifLtR_true h2 (spec_skip hc ?_)
      have hnc : ¬ crosses (c.rreg 12, c.rreg 13) (c.rreg 17, c.rreg 18) (c.rreg 19, c.rreg 20) := by
        rintro (⟨h, -, -⟩ | ⟨h, -, -⟩)
        · exact absurd h (not_le.2 h1)
        · exact absurd h (not_le.2 h2)
      exact ⟨by omega, fun h => absurd h hnc, fun _ => rfl, fun _ _ => rfl, fun _ _ _ _ => rfl,
        rfl, rfl, rfl⟩
    · -- `w.1 ≤ z.1 < u.1`: the second disjunct
      refine spec_ifLtR_false h2 (spec_use (crossTest_exec 19 20 17 18 (by omega) c hc) ?_)
      intro c' k hk _ ⟨hyes, hno, hfn, hfr, hnm, hrm, hout⟩
      have hiff : crosses (c.rreg 12, c.rreg 13) (c.rreg 17, c.rreg 18) (c.rreg 19, c.rreg 20) ↔
          (c.rreg 13 - c.rreg 20) * (c.rreg 17 - c.rreg 19) <
            (c.rreg 18 - c.rreg 20) * (c.rreg 12 - c.rreg 19) := by
        constructor
        · rintro (⟨h, -, -⟩ | ⟨-, -, h⟩)
          · exact absurd h (not_le.2 h1)
          · exact h
        · intro h
          exact Or.inr ⟨not_lt.1 h2, h1, h⟩
      refine ⟨by omega, fun h => by rw [hyes (hiff.1 h), h4], fun h => hno fun h' => h (hiff.2 h'),
        hfn, hfr, hnm, hrm, hout⟩
  · refine spec_ifLtR_false h1 ?_
    by_cases h2 : c.rreg 12 < c.rreg 19
    · -- `u.1 ≤ z.1 < w.1`: the first disjunct
      refine spec_ifLtR_true h2 (spec_use (crossTest_exec 17 18 19 20 (by omega) c hc) ?_)
      intro c' k hk _ ⟨hyes, hno, hfn, hfr, hnm, hrm, hout⟩
      have hiff : crosses (c.rreg 12, c.rreg 13) (c.rreg 17, c.rreg 18) (c.rreg 19, c.rreg 20) ↔
          (c.rreg 13 - c.rreg 18) * (c.rreg 19 - c.rreg 17) <
            (c.rreg 20 - c.rreg 18) * (c.rreg 12 - c.rreg 17) := by
        constructor
        · rintro (⟨-, -, h⟩ | ⟨h, -, -⟩)
          · exact h
          · exact absurd h (not_le.2 h2)
        · intro h
          exact Or.inl ⟨not_lt.1 h1, h2, h⟩
      refine ⟨by omega, fun h => by rw [hyes (hiff.1 h), h4], fun h => hno fun h' => h (hiff.2 h'),
        hfn, hfr, hnm, hrm, hout⟩
    · -- `u.1 ≤ z.1` and `w.1 ≤ z.1`: no crossing
      refine spec_ifLtR_false h2 (spec_skip hc ?_)
      have hnc : ¬ crosses (c.rreg 12, c.rreg 13) (c.rreg 17, c.rreg 18) (c.rreg 19, c.rreg 20) := by
        rintro (⟨-, h, -⟩ | ⟨-, h, -⟩)
        · exact absurd h h2
        · exact absurd h h1
      exact ⟨by omega, fun h => absurd h hnc, fun _ => rfl, fun _ _ => rfl, fun _ _ _ _ => rfl,
        rfl, rfl, rfl⟩

/-! ### The parity loop -/

/-- `bit := 0; x := i; q := 0`. -/
def parityInit : Stmt := block [.constN 0 0, .copyN 7 1, .constN 8 0]

/-- The loop body: `u := vtx x; y := next x; w := vtx y; crossKernel; x := y; q := q + 1`. -/
def parityBody : Stmt :=
  .seq (block [.readX 17 7, .readY 18 7, .loadN 10 7, .readX 19 10, .readY 20 10])
    (.seq crossKernel (block [.copyN 7 10, .addN 8 8 4]))

/-- `init; while q < m do body`. -/
def parityLoop : Stmt := .seq parityInit (.whileLtN 8 2 parityBody)

/-- **The loop body.**  Cost `≤ 18`; `q` is incremented, `x := next x`; the bit `nreg 0` is
toggled exactly when the edge from `vtx x` to `vtx (next x)` crosses the upward ray from
`z = (rreg 12, rreg 13)`.  Requires `nreg 4 = 1` and `q + 1 ≤ W`. -/
theorem parityBody_exec {P : Polygon} {W : ℕ} (c : Config) (hc : WordsBounded W c)
    (h4 : c.nreg 4 = 1) (hW : c.nreg 8 + 1 ≤ W) :
    ∃ c' k, Exec P W parityBody c c' k ∧ k ≤ 18 ∧
      c'.nreg 8 = c.nreg 8 + 1 ∧ c'.nreg 7 = c.nmem (c.nreg 7) ∧
      (crosses (c.rreg 12, c.rreg 13) (P.vtx (c.nreg 7)) (P.vtx (c.nmem (c.nreg 7))) →
        c'.nreg 0 = 1 - c.nreg 0) ∧
      (¬ crosses (c.rreg 12, c.rreg 13) (P.vtx (c.nreg 7)) (P.vtx (c.nmem (c.nreg 7))) →
        c'.nreg 0 = c.nreg 0) ∧
      (∀ r, r ≠ 0 → r ≠ 7 → r ≠ 8 → r ≠ 10 → c'.nreg r = c.nreg r) ∧
      (∀ r, r ≠ 7 → r ≠ 8 → r ≠ 17 → r ≠ 18 → r ≠ 19 → r ≠ 20 → r ≠ 21 →
        c'.rreg r = c.rreg r) ∧
      c'.nmem = c.nmem ∧ c'.rmem = c.rmem ∧ c'.output = c.output := by
  unfold parityBody
  refine spec_seq ?_
  exec_block
  refine spec_seq (spec_use (crossKernel_exec _ ‹_› (by config_simp; exact h4)) ?_)
  intro c₁ k₁ hk₁ hw₁ ⟨hyes, hno, hfn₁, hfr₁, hnm₁, hrm₁, hout₁⟩
  config_simp at hyes
  config_simp at hno
  config_simp at hfn₁
  config_simp at hfr₁
  config_simp at hnm₁
  config_simp at hrm₁
  config_simp at hout₁
  simp only [Prod.mk.eta] at hyes hno
  have n4 : c₁.nreg 4 = 1 := by rw [hfn₁ 4 (by omega)]; simp [h4]
  have n7 : c₁.nreg 7 = c.nreg 7 := by rw [hfn₁ 7 (by omega)]; simp
  have n8 : c₁.nreg 8 = c.nreg 8 := by rw [hfn₁ 8 (by omega)]; simp
  have n10 : c₁.nreg 10 = c.nmem (c.nreg 7) := by rw [hfn₁ 10 (by omega)]; simp
  exec_block
  · config_simp; rw [n8, n4]; exact hW
  · refine ⟨by omega, ?_, ?_, fun h => ?_, fun h => ?_, fun r h0 h7 h8 h10 => ?_,
      fun r h7 h8 h17 h18 h19 h20 h21 => ?_, ?_, ?_, ?_⟩
    · config_simp; rw [n8, n4]
    · config_simp; exact n10
    · config_simp; exact hyes h
    · config_simp; exact hno h
    · config_simp
      rw [Machine.upd_other _ _ _ h8, Machine.upd_other _ _ _ h7, hfn₁ r h0]
      simp [h10]
    · config_simp
      rw [hfr₁ r h7 h8 h21]
      simp [h17, h18, h19, h20]
    · config_simp; exact hnm₁
    · config_simp; exact hrm₁
    · config_simp; exact hout₁

/-- The loop invariant of `parityLoop`, relative to the configuration `c₀` at loop entry:
word bound, `nreg 2 = m`, `nreg 4 = 1`, `q ≤ m`, `x = cyc l q`, the bit is `0` or `1` and is
`1` iff the crossing sum over the edges at positions `< q` is `1` in `ZMod 2`, and the frame. -/
def ParityInv (P : Polygon) (W : ℕ) (c₀ : Config) (l : List ℕ) (c : Config) : Prop :=
  WordsBounded W c ∧ c.nreg 2 = l.length ∧ c.nreg 4 = 1 ∧ c.nreg 8 ≤ l.length ∧
    c.nreg 7 = cyc l (c.nreg 8) ∧ (c.nreg 0 = 0 ∨ c.nreg 0 = 1) ∧
    (c.nreg 0 = 1 ↔ ∑ q ∈ Finset.range (c.nreg 8),
      crossInd (c₀.rreg 12, c₀.rreg 13) (P.vtx (cyc l q)) (P.vtx (cyc l (q + 1))) = 1) ∧
    (∀ r, r ≠ 0 → r ≠ 7 → r ≠ 8 → r ≠ 10 → c.nreg r = c₀.nreg r) ∧
    (∀ r, r ≠ 7 → r ≠ 8 → r ≠ 17 → r ≠ 18 → r ≠ 19 → r ≠ 20 → r ≠ 21 →
      c.rreg r = c₀.rreg r) ∧
    c.nmem = c₀.nmem ∧ c.rmem = c₀.rmem ∧ c.output = c₀.output

/-- One iteration preserves the invariant, costs `≤ 18`, and decreases `m - q`. -/
theorem parityBody_inv {P : Polygon} {W : ℕ} {n : ℕ} {l : List ℕ} (c₀ : Config)
    (hT : SuccTable c₀ n l) (c : Config) (hI : ParityInv P W c₀ l c) (ht : c.nreg 8 < c.nreg 2) :
    ∃ c' k, Exec P W parityBody c c' k ∧ ParityInv P W c₀ l c' ∧ k ≤ 18 ∧
      l.length - c'.nreg 8 < l.length - c.nreg 8 := by
  obtain ⟨hw, hn2, h4, hqm, hx, h01, hiff, hfn, hfr, hnm, hrm, hout⟩ := hI
  have hl : 0 < l.length := by omega
  have hmW : l.length ≤ W := hn2 ▸ hw.1 2
  obtain ⟨c', k, ex, hk, hq', hx', hyes, hno, hfn', hfr', hnm', hrm', hout'⟩ :=
    parityBody_exec (P := P) c hw h4 (by omega)
  have h12 : c.rreg 12 = c₀.rreg 12 :=
    hfr 12 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have h13 : c.rreg 13 = c₀.rreg 13 :=
    hfr 13 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hnext : c.nmem (c.nreg 7) = cyc l (c.nreg 8 + 1) := by
    rw [hx, hnm, hT.nmem_cyc hl]
  rw [h12, h13, hnext, hx] at hyes hno
  refine ⟨c', k, ex, ?_, hk, by omega⟩
  refine ⟨ex.wb_right, by rw [hfn' 2 (by omega) (by omega) (by omega) (by omega), hn2],
    by rw [hfn' 4 (by omega) (by omega) (by omega) (by omega), h4], by omega,
    by rw [hx', hq', hnext], ?_, ?_,
    fun r h0 h7 h8 h10 => by rw [hfn' r h0 h7 h8 h10, hfn r h0 h7 h8 h10],
    fun r h7 h8 h17 h18 h19 h20 h21 => by
      rw [hfr' r h7 h8 h17 h18 h19 h20 h21, hfr r h7 h8 h17 h18 h19 h20 h21],
    hnm'.trans hnm, hrm'.trans hrm, hout'.trans hout⟩
  · by_cases hc : crosses (c₀.rreg 12, c₀.rreg 13) (P.vtx (cyc l (c.nreg 8)))
        (P.vtx (cyc l (c.nreg 8 + 1)))
    · rw [hyes hc]; omega
    · rw [hno hc]; exact h01
  · rw [hq', Finset.sum_range_succ]
    by_cases hc : crosses (c₀.rreg 12, c₀.rreg 13) (P.vtx (cyc l (c.nreg 8)))
        (P.vtx (cyc l (c.nreg 8 + 1)))
    · rw [hyes hc, crossInd_of_crosses hc, zmod_two_add_one_eq_one_iff, ← hiff]
      omega
    · rw [hno hc, crossInd_of_not_crosses hc, add_zero]
      exact hiff

/-- **Spec lemma for `parityLoop`.**  With the successor table `SuccTable c n l`,
`nreg 1 = i = cyc l 0`, `nreg 2 = m = l.length`, `nreg 4 = 1` and the point
`z = (rreg 12, rreg 13)`: cost `≤ 20 * m + 5`; `nreg 0 ∈ {0, 1}` and `nreg 0 = 1` iff the
crossing parity of `z` with respect to the remaining polygon `Polygon.mk (l.map P.vtx)` is
odd (`Jordan.parity … z = true`); natural registers `∉ {0, 7, 8, 10}`, real registers
`∉ {7, 8, 17, 18, 19, 20, 21}`, both memories (in particular the table) and the output are
unchanged. -/
theorem parityLoop_exec {P : Polygon} {W : ℕ} (c : Config) (hc : WordsBounded W c) {n : ℕ}
    {l : List ℕ} (hT : SuccTable c n l) (hm : c.nreg 2 = l.length) (h4 : c.nreg 4 = 1)
    (hi : c.nreg 1 = cyc l 0) :
    ∃ c' k, Exec P W parityLoop c c' k ∧ k ≤ 20 * l.length + 5 ∧
      (c'.nreg 0 = 0 ∨ c'.nreg 0 = 1) ∧
      (c'.nreg 0 = 1 ↔ parity (Polygon.mk (l.map P.vtx)) (c.rreg 12, c.rreg 13) = true) ∧
      (∀ r, r ≠ 0 → r ≠ 7 → r ≠ 8 → r ≠ 10 → c'.nreg r = c.nreg r) ∧
      (∀ r, r ≠ 7 → r ≠ 8 → r ≠ 17 → r ≠ 18 → r ≠ 19 → r ≠ 20 → r ≠ 21 →
        c'.rreg r = c.rreg r) ∧
      c'.nmem = c.nmem ∧ c'.rmem = c.rmem ∧ c'.output = c.output := by
  unfold parityLoop parityInit
  refine spec_seq ?_
  exec_block
  · -- `constN 0 0`
    omega
  · -- `constN 8 0`
    omega
  refine spec_imp (Exec.whileLtN_bounded (ParityInv P W c l) (fun d => l.length - d.nreg 8) 18
    (fun _ h => h.1) (fun d hI ht => parityBody_inv (P := P) (W := W) c hT d hI ht) ?_) ?_
  · -- the invariant at entry: `bit = 0`, `x = i = cyc l 0`, `q = 0`
    refine ⟨‹_›, by config_simp; exact hm, by config_simp; exact h4, by config_simp; omega,
      by config_simp; exact hi, Or.inl (by config_simp), ?_, fun r h0 h7 h8 h10 => ?_,
      fun _ _ _ _ _ _ _ _ => rfl, rfl, rfl, rfl⟩
    · config_simp
      simp
    · config_simp
      rw [Machine.upd_other _ _ _ h8, Machine.upd_other _ _ _ h7, Machine.upd_other _ _ _ h0]
  · rintro c' k ⟨⟨hw, hn2, h4', hqm, hx, h01, hiff, hfn, hfr, hnm, hrm, hout⟩, hexit, hk⟩
    config_simp at hk
    rw [hn2] at hexit
    have hq : c'.nreg 8 = l.length := by omega
    rw [hq] at hiff
    refine ⟨by omega, h01, ?_, hfn, hfr, hnm, hrm, hout⟩
    rw [parity_eq_true_iff, crossSum_subPoly]
    exact hiff

end

end EarClip

end Chazelle
