module

public import Chazelle.Programs.Tactics
public import Chazelle.Geometry.Det

/-!
# RAM kernels for ear clipping, part 1: the successor table and the determinant

## The successor table (`SuccTable`)

The remaining polygon is a cyclic list `l` of original vertex indices (see
`docs/design-earclip.md`).  On the RAM it is stored as a *successor table* in natural memory:
`nmem (l[p]) = l[(p+1) % l.length]`.  `cyc l q = l[q % l.length]` is the element at cyclic
position `q` (`0` for the empty list); `SuccTable c n l` says that `l` is a list of distinct
indices `< n` and that `c.nmem` follows the cyclic order of `l`.  `SuccTable.iterate_nmem`:
iterating `nmem` `k` times from `l[0]` gives `cyc l k`.

## `detInto`

`detInto dst t1 t2 a1 a2 v1 v2 b1 b2` computes `det (a1, a2) (v1, v2) (b1, b2)` (registers) into
real register `dst`, using `t1`, `t2` as scratch; exactly `7` instructions, no side condition
(`detInto_exec`).  It is instantiated four times by the ear test (`D` and the three
sub-determinants of the point-in-triangle test).

## `halfInit`

`rreg 16 := 1 / 2` (`constR 16 1; constR 21 2; divR 16 16 21`), cost `3`; the ear test takes
`rreg 16 = 1/2` as a precondition (`halfInit_exec`).
-/

namespace Chazelle

namespace EarClip

open Machine Machine.Stmt Programs

@[expose] public section

/-! ### The cyclic list and the successor table -/

/-- The element of `l` at cyclic position `q`: `l[q % l.length]` (`0` for the empty list). -/
def cyc (l : List ℕ) (q : ℕ) : ℕ := l.getD (q % l.length) 0

/-- `cyc l q = l[q]` for `q < l.length`. -/
theorem cyc_eq_getElem (l : List ℕ) {q : ℕ} (hq : q < l.length) : cyc l q = l[q] := by
  unfold cyc
  rw [Nat.mod_eq_of_lt hq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hq]
  rfl

/-- `cyc` only depends on the position modulo the length. -/
theorem cyc_mod (l : List ℕ) (q : ℕ) : cyc l (q % l.length) = cyc l q := by
  unfold cyc; rw [Nat.mod_mod]

/-- `cyc l (q % len + r) = cyc l (q + r)`. -/
theorem cyc_mod_add (l : List ℕ) (q r : ℕ) : cyc l (q % l.length + r) = cyc l (q + r) := by
  unfold cyc; rw [Nat.mod_add_mod]

/-- `cyc l (q + len) = cyc l q`. -/
theorem cyc_add_length (l : List ℕ) (q : ℕ) : cyc l (q + l.length) = cyc l q := by
  unfold cyc; rw [Nat.add_mod_right]

/-- `cyc l len = cyc l 0`. -/
theorem cyc_length (l : List ℕ) : cyc l l.length = cyc l 0 := by
  have := cyc_add_length l 0
  rwa [Nat.zero_add] at this

/-- `cyc l q` is a member of `l` when `l` is nonempty. -/
theorem cyc_mem (l : List ℕ) (hl : 0 < l.length) (q : ℕ) : cyc l q ∈ l := by
  rw [← cyc_mod, cyc_eq_getElem l (Nat.mod_lt _ hl)]
  exact List.getElem_mem _

/-- **The successor table.**  `l` is a list of distinct indices `< n`, and for every position
`p < l.length` the natural memory maps `l[p]` to the next element in cyclic order,
`cyc l (p + 1) = l[(p + 1) % l.length]`. -/
def SuccTable (c : Config) (n : ℕ) (l : List ℕ) : Prop :=
  l.Nodup ∧ (∀ x ∈ l, x < n) ∧ ∀ p, (hp : p < l.length) → c.nmem l[p] = cyc l (p + 1)

/-- The table steps the cyclic position: `nmem (cyc l q) = cyc l (q + 1)`. -/
theorem SuccTable.nmem_cyc {c : Config} {n : ℕ} {l : List ℕ} (h : SuccTable c n l)
    (hl : 0 < l.length) (q : ℕ) : c.nmem (cyc l q) = cyc l (q + 1) := by
  have hq : q % l.length < l.length := Nat.mod_lt _ hl
  rw [← cyc_mod, cyc_eq_getElem l hq, h.2.2 _ hq, cyc_mod_add]

/-- **Iterating the table.**  `k` steps of `nmem` from `l[0] = cyc l 0` reach `cyc l k`. -/
theorem SuccTable.iterate_nmem {c : Config} {n : ℕ} {l : List ℕ} (h : SuccTable c n l)
    (hl : 0 < l.length) (k : ℕ) : c.nmem^[k] (cyc l 0) = cyc l k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, h.nmem_cyc hl]

/-- The table only depends on the natural memory. -/
theorem SuccTable.of_nmem_eq {c c' : Config} {n : ℕ} {l : List ℕ} (h : SuccTable c n l)
    (he : c'.nmem = c.nmem) : SuccTable c' n l := by
  refine ⟨h.1, h.2.1, fun p hp => ?_⟩
  rw [he]; exact h.2.2 p hp

/-- Every entry of the list is `< n`. -/
theorem SuccTable.cyc_lt {c : Config} {n : ℕ} {l : List ℕ} (h : SuccTable c n l)
    (hl : 0 < l.length) (q : ℕ) : cyc l q < n :=
  h.2.1 _ (cyc_mem l hl q)

/-! ### The determinant kernel -/

/-- `rreg dst := det (rreg a1, rreg a2) (rreg v1, rreg v2) (rreg b1, rreg b2)`, with scratch
registers `t1`, `t2`:
`t1 := v1 - a1; t2 := b2 - a2; t1 := t1 * t2; t2 := b1 - a1; dst := v2 - a2; t2 := t2 * dst;
dst := t1 - t2`.  Exactly `7` instructions. -/
def detInto (dst t1 t2 a1 a2 v1 v2 b1 b2 : ℕ) : Stmt :=
  block [.subR t1 v1 a1, .subR t2 b2 a2, .mulR t1 t1 t2, .subR t2 b1 a1, .subR dst v2 a2,
    .mulR t2 t2 dst, .subR dst t1 t2]

set_option linter.unusedSimpArgs false in
/-- **Spec lemma for `detInto`.**  With `dst`, `t1`, `t2` pairwise distinct and distinct from
the six input registers: cost `≤ 7` (the code is straight-line, so exactly `7`); `rreg dst` receives the determinant; real registers
other than `dst, t1, t2`, all natural registers, both memories and the output are unchanged. -/
theorem detInto_exec {P : Polygon} {W : ℕ} (dst t1 t2 a1 a2 v1 v2 b1 b2 : ℕ)
    (hdt1 : dst ≠ t1) (hdt2 : dst ≠ t2) (ht12 : t1 ≠ t2)
    (hin : ∀ r, r = a1 ∨ r = a2 ∨ r = v1 ∨ r = v2 ∨ r = b1 ∨ r = b2 →
      r ≠ dst ∧ r ≠ t1 ∧ r ≠ t2)
    (c : Config) (hc : WordsBounded W c) :
    ∃ c' k, Exec P W (detInto dst t1 t2 a1 a2 v1 v2 b1 b2) c c' k ∧ k ≤ 7 ∧
      c'.rreg dst = det (c.rreg a1, c.rreg a2) (c.rreg v1, c.rreg v2) (c.rreg b1, c.rreg b2) ∧
      (∀ r, r ≠ dst → r ≠ t1 → r ≠ t2 → c'.rreg r = c.rreg r) ∧
      c'.nreg = c.nreg ∧ c'.nmem = c.nmem ∧ c'.rmem = c.rmem ∧ c'.output = c.output := by
  obtain ⟨ha1d, ha1t1, ha1t2⟩ := hin a1 (by simp)
  obtain ⟨ha2d, ha2t1, ha2t2⟩ := hin a2 (by simp)
  obtain ⟨hv1d, hv1t1, hv1t2⟩ := hin v1 (by simp)
  obtain ⟨hv2d, hv2t1, hv2t2⟩ := hin v2 (by simp)
  obtain ⟨hb1d, hb1t1, hb1t2⟩ := hin b1 (by simp)
  obtain ⟨hb2d, hb2t1, hb2t2⟩ := hin b2 (by simp)
  unfold detInto
  exec_block
  refine ⟨by omega, ?_, ?_, rfl, rfl, rfl, rfl⟩
  · simp [hdt1, hdt2, ht12, hdt1.symm, hdt2.symm, ht12.symm, ha1d, ha1t1, ha1t2, ha2d, ha2t1,
      ha2t2, hv1d, hv1t1, hv1t2, hv2d, hv2t1, hv2t2, hb1d, hb1t1, hb1t2, hb2d, hb2t1, hb2t2, det]
  · intro r h1 h2 h3
    simp [h1, h2, h3]

/-! ### The constant `1/2` -/

/-- `rreg 16 := 1 / 2` (`constR 16 1; constR 21 2; divR 16 16 21`). -/
def halfInit : Stmt := block [.constR 16 1, .constR 21 2, .divR 16 16 21]

/-- **Spec lemma for `halfInit`.**  Cost `≤ 3` (exactly `3`); `rreg 16 = 1/2`; real registers other than
`16, 21`, natural registers, both memories and the output are unchanged. -/
theorem halfInit_exec {P : Polygon} {W : ℕ} (c : Config) (hc : WordsBounded W c) :
    ∃ c' k, Exec P W halfInit c c' k ∧ k ≤ 3 ∧ c'.rreg 16 = (1 / 2 : ℝ) ∧
      (∀ r, r ≠ 16 → r ≠ 21 → c'.rreg r = c.rreg r) ∧
      c'.nreg = c.nreg ∧ c'.nmem = c.nmem ∧ c'.rmem = c.rmem ∧ c'.output = c.output := by
  unfold halfInit
  exec_block
  · config_simp; norm_num
  · refine ⟨by omega, ?_, fun r h1 h2 => by simp [h1, h2], rfl, rfl, rfl, rfl⟩
    config_simp; norm_num

end

end EarClip

end Chazelle
