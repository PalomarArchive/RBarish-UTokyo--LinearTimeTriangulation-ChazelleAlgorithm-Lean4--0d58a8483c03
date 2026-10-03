module

public import Chazelle.EarClip.Abstract
public import Chazelle.EarClip.RamKernels

/-!
# The verified ear-clipping triangulator on the RAM: the main loop

This file assembles the polynomial-time triangulator of `docs/design-earclip.md` around the
verified ear-test kernel `earTestStmt` (`RamKernels.lean`) and relates it to the abstract
algorithm `earClipList` (`Abstract.lean`).

## The program `earClipStmt`

```
nreg 3 := n; nreg 4 := 1; nreg 11 := 3; nreg 12 := 0; rreg 16 := 1/2          -- initStmt
for x = 0 .. n-1: nmem x := (if x + 1 < n then x + 1 else 0)
nreg 1 := 0; nreg 2 := n
while nreg 11 < nreg 2 (i.e. 3 < m):                                          -- mainLoop
  earTestStmt                                    -- j = nreg 5, k = nreg 6, flag = nreg 0
  if nreg 0 < nreg 4 (flag = 0) then nreg 1 := nreg 5                         -- rotate
  else emit (nreg 1, nreg 5, nreg 6); nmem (nreg 1) := nreg 6; nreg 2 := nreg 2 - 1  -- clip
nreg 5 := nmem (nreg 1); nreg 6 := nmem (nreg 5); emit (nreg 1, nreg 5, nreg 6)       -- finalStmt
```

## Relation to the abstract algorithm

The loop invariant `MainInv` carries a list `l` with `Inv P l`, the successor table
`SuccTable c P.n l`, `nreg 1 = cyc l 0`, `nreg 2 = l.length`, and
`c.output ++ earClipList P l = out` (the final output).  One iteration from `l`:

* if `earTest P l 1` (which is what the kernel computes, `earTest_one_iff`), the RAM clips:
  the new list is `clipList l 1`, the emitted triangle `earTri l 1 = (l[0], l[1], l[2])`, and
  `findEar P l = some 1` (`findEar_eq_one`), so `earClipList P l = earTri l 1 ::
  earClipList P (clipList l 1)`;
* otherwise the RAM rotates: the new list is `l.rotate 1`, and
  `earClipList P (l.rotate 1) = earClipList P l` (`earClipList_rotate_one`), because the scan
  of `l` fails at position `1` and then coincides with the scan of `l.rotate 1`
  (`findEar_rotate_one`).

Termination and cost: the potential `pot P l = (l.length - 3) * (P.n + 1) + rotPos P l`,
where `rotPos P l` is the number of failed tests before the first ear, strictly decreases at
every iteration (`pot_rotate_lt`, `pot_clip_lt`); it is read off the configuration through
`listOf c` (`listOf_eq`).  Each iteration costs `≤ 61 * P.n + 7` (kernel `61 m ≤ 61 n`, plus
the branch and the loop overhead), and `pot P (List.range P.n) ≤ (P.n + 1) ^ 2`.

## Main results

* `init_exec`: the table initialisation, cost `≤ 8 * P.n + 11`.
* `loopBody_inv`: one iteration preserves `MainInv`, costs `≤ 61 * P.n + 5`, decreases `pot`.
* `earClipStmt_exec`: for a simple `P` and `P.n + 1 ≤ W`, `earClipStmt` executes from any
  word-bounded configuration with cost `≤ (61 * P.n + 7) * pot P (List.range P.n) + 8 * P.n + 16`
  and appends `earClip P` to the output; `earClipStmt_exec_cubic`: cost `k` with `k + 1 ≤ 70 * (P.n + 1) ^ 3`.
-/

namespace Chazelle

namespace EarClip

open Machine Machine.Stmt Programs Geometry Jordan
open Chazelle.Existence (simple_rotate)

@[expose] public section

variable (P : Polygon)

/-! ### Cyclic positions, rotation and clipping -/

/-- `cyc` of a rotated list: `cyc (l.rotate r) q = cyc l (q + r)`. -/
theorem cyc_rotate (l : List ℕ) (r q : ℕ) : cyc (l.rotate r) q = cyc l (q + r) := by
  unfold cyc
  rw [List.length_rotate]
  rcases Nat.eq_zero_or_pos l.length with hl | hl
  · rw [List.length_eq_zero_iff.1 hl]; rfl
  · rw [getD_rotate l r _ (Nat.mod_lt _ hl), Nat.mod_add_mod]

/-- A list of distinct naturals `< n` has length `≤ n`. -/
theorem length_le_of_nodup_lt {l : List ℕ} {n : ℕ} (hnd : l.Nodup) (hlt : ∀ x ∈ l, x < n) :
    l.length ≤ n := by
  have hsub : l ⊆ List.range n := fun x hx => List.mem_range.2 (hlt x hx)
  have := (List.subperm_of_subset hnd hsub).length_le
  rwa [List.length_range] at this

/-- The entries of `clipList l 1` in cyclic form: position `0` is `cyc l 0`, position
`q ≥ 1` (`q < m - 1`) is `cyc l (q + 1)`. -/
theorem cyc_clipList_one (l : List ℕ) (h2 : 2 ≤ l.length) {q : ℕ} (hq : q < l.length - 1) :
    cyc (clipList l 1) q = if q = 0 then cyc l 0 else cyc l (q + 1) := by
  have hlen := length_clipList l 1 h2
  unfold cyc
  rw [hlen, Nat.mod_eq_of_lt hq, getD_clipList l 1 h2 hq]
  split_ifs with h0
  · rw [show 1 + l.length - 1 = l.length by omega, Nat.mod_self, Nat.zero_mod]
  · rw [Nat.add_comm 1 q]

/-- `cyc (clipList l 1) (p + 1) = cyc l (p + 2)` for `p < m - 1`. -/
theorem cyc_clipList_one_succ (l : List ℕ) (h2 : 2 ≤ l.length) {p : ℕ} (hp : p < l.length - 1) :
    cyc (clipList l 1) (p + 1) = cyc l (p + 2) := by
  have hlen := length_clipList l 1 h2
  by_cases h : p + 1 < l.length - 1
  · rw [cyc_clipList_one l h2 h, ite_eq_right (by omega)]
  · rw [show p + 1 = (clipList l 1).length by omega, cyc_length,
      cyc_clipList_one l h2 (by omega), ite_eq_left rfl, show p + 2 = l.length by omega, cyc_length]

/-- `cyc (clipList l 1) 0 = cyc l 0`. -/
theorem cyc_clipList_one_zero (l : List ℕ) (h3 : 3 ≤ l.length) :
    cyc (clipList l 1) 0 = cyc l 0 := by
  rw [cyc_clipList_one l (by omega) (by omega), ite_eq_left rfl]

/-- `clipList (l.rotate 1) p = clipList l ((p + 1) % m)` for `p < m`. -/
theorem clipList_rotate_one (l : List ℕ) {p : ℕ} (hp : p < l.length) :
    clipList (l.rotate 1) p = clipList l ((p + 1) % l.length) := by
  unfold clipList
  rw [List.length_rotate, List.rotate_rotate]
  have e : l.rotate (1 + (p + l.length - 1)) = l.rotate ((p + 1) % l.length + l.length - 1) := by
    rw [← List.rotate_mod, ← List.rotate_mod l ((p + 1) % l.length + l.length - 1),
      succ_pred_mod hp, show 1 + (p + l.length - 1) = p + l.length by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt hp]
  rw [e]

/-- `earTri` in cyclic form. -/
theorem earTri_eq_cyc (l : List ℕ) {p : ℕ} (hp : p < l.length) :
    earTri l p = (cyc l (p + l.length - 1), cyc l p, cyc l (p + 1)) := by
  unfold earTri cyc
  rw [Nat.mod_eq_of_lt hp]

/-- `earTri (l.rotate 1) p = earTri l ((p + 1) % m)` for `p < m`. -/
theorem earTri_rotate_one (l : List ℕ) {p : ℕ} (hp : p < l.length) :
    earTri (l.rotate 1) p = earTri l ((p + 1) % l.length) := by
  have hm : 0 < l.length := by omega
  rw [earTri_eq_cyc _ (by rw [List.length_rotate]; exact hp),
    earTri_eq_cyc _ (Nat.mod_lt _ hm), List.length_rotate, cyc_rotate, cyc_rotate, cyc_rotate]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · show cyc l (p + l.length - 1 + 1) = cyc l ((p + 1) % l.length + l.length - 1)
    rw [show p + l.length - 1 + 1 = p + l.length by omega, cyc_add_length,
      show (p + 1) % l.length + l.length - 1 = (p + 1) % l.length + (l.length - 1) by omega,
      cyc_mod_add, show p + 1 + (l.length - 1) = p + l.length by omega, cyc_add_length]
  · show cyc l (p + 1) = cyc l ((p + 1) % l.length)
    rw [cyc_mod]
  · show cyc l (p + 1 + 1) = cyc l ((p + 1) % l.length + 1)
    rw [cyc_mod_add]

/-- `earTri l 1 = (cyc l 0, cyc l 1, cyc l 2)` for `2 ≤ m`. -/
theorem earTri_one (l : List ℕ) (h2 : 2 ≤ l.length) :
    earTri l 1 = (cyc l 0, cyc l 1, cyc l 2) := by
  rw [earTri_eq_cyc l (by omega), show 1 + l.length - 1 = l.length by omega, cyc_length]

/-- The invariant is preserved by rotation. -/
theorem inv_rotate {l : List ℕ} (hI : Inv P l) : Inv P (l.rotate 1) :=
  ⟨List.nodup_rotate.2 hI.1, fun x hx => hI.2.1 x (List.mem_rotate.1 hx),
    by rw [List.length_rotate]; exact hI.2.2.1,
    by rw [subPoly_rotate]; exact simple_rotate _ _ hI.2.2.2⟩

/-! ### The successor table under rotation and clipping -/

/-- The successor table of `l` is also the successor table of any rotation of `l`. -/
theorem SuccTable.rotate {c : Config} {n : ℕ} {l : List ℕ} (h : SuccTable c n l) (r : ℕ) :
    SuccTable c n (l.rotate r) := by
  refine ⟨List.nodup_rotate.2 h.1, fun x hx => h.2.1 x (List.mem_rotate.1 hx), fun p hp => ?_⟩
  have hp' : p < l.length := by rw [List.length_rotate] at hp; exact hp
  rw [← cyc_eq_getElem _ hp, cyc_rotate, cyc_rotate, h.nmem_cyc (by omega),
    show p + r + 1 = p + 1 + r by omega]

/-- **Clipping position `1`.**  If `c` holds the successor table of `l` (`3 ≤ m`) and `c'` has
`nmem (cyc l 0) := cyc l 2` and is otherwise the same natural memory, then `c'` holds the
successor table of `clipList l 1`. -/
theorem SuccTable.clip_one {c c' : Config} {n : ℕ} {l : List ℕ} (h : SuccTable c n l)
    (h3 : 3 ≤ l.length) (he : c'.nmem = upd c.nmem (cyc l 0) (cyc l 2)) :
    SuccTable c' n (clipList l 1) := by
  have h2 : 2 ≤ l.length := by omega
  have hlen := length_clipList l 1 h2
  refine ⟨nodup_clipList h.1 1, fun x hx => h.2.1 x (mem_of_mem_clipList hx), fun p hp => ?_⟩
  have hp' : p < l.length - 1 := by rw [hlen] at hp; exact hp
  rw [← cyc_eq_getElem _ hp, he, cyc_clipList_one l h2 hp', cyc_clipList_one_succ l h2 hp']
  split_ifs with h0
  · subst h0; rw [Machine.upd_same]
  · rw [Machine.upd_other _ _ _ ?_, h.nmem_cyc (by omega)]
    rw [cyc_eq_getElem l (by omega), cyc_eq_getElem l (by omega)]
    intro heq
    have := h.1.getElem_inj_iff.1 heq
    omega

/-- The list determined by a configuration: `[i, nmem i, nmem (nmem i), …]` of length
`nreg 2`, starting at `i = nreg 1`. -/
def listOf (c : Config) : List ℕ :=
  (List.range (c.nreg 2)).map fun k => c.nmem^[k] (c.nreg 1)

/-- Under the successor-table invariant, `listOf c` is the list `l`. -/
theorem listOf_eq {c : Config} {n : ℕ} {l : List ℕ} (hT : SuccTable c n l)
    (hi : c.nreg 1 = cyc l 0) (hm : c.nreg 2 = l.length) : listOf c = l := by
  apply List.ext_getElem
  · simp [listOf, hm]
  · intro k h1 h2
    simp only [listOf, List.getElem_map, List.getElem_range]
    rw [hi, hT.iterate_nmem (by omega), cyc_eq_getElem l h2]

/-! ### The scan of a rotated list -/

open scoped Classical in
/-- Unfolding `findEarFrom` by one round. -/
theorem findEarFrom_succ (l : List ℕ) (f r : ℕ) :
    findEarFrom P l (f + 1) r =
      if earTest P l ((r + 1) % l.length) then some ((r + 1) % l.length)
      else findEarFrom P l f (r + 1) := by
  simp only [findEarFrom]

/-- `findEarFrom` with `0` rounds returns `none`. -/
theorem findEarFrom_zero (l : List ℕ) (r : ℕ) : findEarFrom P l 0 r = none := by
  simp only [findEarFrom]

/-- A final round that fails can be dropped. -/
theorem findEarFrom_succ_of_not (l : List ℕ) :
    ∀ (f r : ℕ), ¬ earTest P l ((r + f + 1) % l.length) →
      findEarFrom P l (f + 1) r = findEarFrom P l f r := by
  intro f
  induction f with
  | zero =>
    intro r h
    rw [findEarFrom_succ, findEarFrom_zero, findEarFrom_zero, ite_eq_right]
    rwa [Nat.add_zero] at h
  | succ f ih =>
    intro r h
    rw [findEarFrom_succ, findEarFrom_succ P l f r]
    by_cases ht : earTest P l ((r + 1) % l.length)
    · rw [ite_eq_left ht, ite_eq_left ht]
    · rw [ite_eq_right ht, ite_eq_right ht]
      exact ih (r + 1) (by rw [show r + 1 + f + 1 = r + (f + 1) + 1 by omega]; exact h)

/-- The ear test at position `(r + 1) % m` of `l.rotate 1` is the test at `(r + 2) % m` of `l`. -/
theorem earTest_rotate_one_pos (l : List ℕ) (hnd : l.Nodup) (h3 : 3 ≤ l.length) (r : ℕ) :
    earTest P (l.rotate 1) ((r + 1) % l.length) ↔ earTest P l ((r + 1 + 1) % l.length) := by
  have h1 := earTest_rotate P (l.rotate 1) r (List.nodup_rotate.2 hnd)
    (by rw [List.length_rotate]; exact h3)
  rw [List.rotate_rotate, List.length_rotate, earTest_rotate P l (1 + r) hnd h3,
    show 1 + r + 1 = r + 1 + 1 by omega] at h1
  exact h1.symm

/-- The scan of `l.rotate 1` from round `r` is the scan of `l` from round `r + 1`, with the
positions shifted back by one. -/
theorem findEarFrom_rotate_one (l : List ℕ) (hnd : l.Nodup) (h3 : 3 ≤ l.length) :
    ∀ (f r : ℕ), findEarFrom P (l.rotate 1) f r =
      (findEarFrom P l f (r + 1)).map fun p => (p + l.length - 1) % l.length := by
  intro f
  induction f with
  | zero => intro r; rw [findEarFrom_zero, findEarFrom_zero]; rfl
  | succ f ih =>
    intro r
    rw [findEarFrom_succ, findEarFrom_succ, List.length_rotate, earTest_rotate_one_pos P l hnd h3]
    by_cases ht : earTest P l ((r + 1 + 1) % l.length)
    · rw [ite_eq_left ht, ite_eq_left ht, Option.map_some]
      congr 1
      have e : (r + 1 + 1) % l.length = ((r + 1) % l.length + 1) % l.length :=
        (Nat.mod_add_mod _ _ _).symm
      rw [e, succ_pred_mod (Nat.mod_lt _ (by omega))]
    · rw [ite_eq_right ht, ite_eq_right ht]
      exact ih (r + 1)

/-- **The scan of a rotated list.**  If position `1` of `l` fails the ear test, the first ear
of `l.rotate 1` is the first ear of `l`, shifted back by one position. -/
theorem findEar_rotate_one (l : List ℕ) (hnd : l.Nodup) (h3 : 3 ≤ l.length)
    (he : ¬ earTest P l 1) :
    findEar P (l.rotate 1) = (findEar P l).map fun p => (p + l.length - 1) % l.length := by
  unfold findEar
  rw [List.length_rotate, findEarFrom_rotate_one P l hnd h3]
  congr 1
  obtain ⟨f, hf⟩ : ∃ f, l.length = f + 1 := ⟨l.length - 1, by omega⟩
  have h1 : 1 % l.length = 1 := Nat.mod_eq_of_lt (by omega)
  have hA : findEarFrom P l (f + 1) 1 = findEarFrom P l f 1 :=
    findEarFrom_succ_of_not P l f 1
      (by rw [show 1 + f + 1 = l.length + 1 by omega, Nat.add_mod_left, h1]; exact he)
  have hB : findEarFrom P l (f + 1) 0 = findEarFrom P l f 1 := by
    rw [findEarFrom_succ, Nat.zero_add, h1, ite_eq_right he]
  rw [hf, hA, hB]

/-- If position `1` passes the ear test, it is the first ear found (`2 ≤ m`). -/
theorem findEar_eq_one (l : List ℕ) (h2 : 2 ≤ l.length) (he : earTest P l 1) :
    findEar P l = some 1 := by
  unfold findEar
  obtain ⟨f, hf⟩ : ∃ f, l.length = f + 1 := ⟨l.length - 1, by omega⟩
  have h1 : 1 % l.length = 1 := Nat.mod_eq_of_lt (by omega)
  have hB : findEarFrom P l (f + 1) 0 = some 1 := by
    rw [findEarFrom_succ, Nat.zero_add, h1, ite_eq_left he]
  rw [hf, hB]

/-- One step of the abstract algorithm on `l.rotate 1` is the step on `l`, when position `1`
of `l` fails the ear test. -/
theorem earClipStep_rotate_one (l : List ℕ) (hnd : l.Nodup) (h3 : 3 ≤ l.length)
    (he : ¬ earTest P l 1) : earClipStep P (l.rotate 1) = earClipStep P l := by
  unfold earClipStep
  rw [findEar_rotate_one P l hnd h3 he]
  cases hf : findEar P l with
  | none => rfl
  | some p =>
    have hp := (findEar_some P l hf).1
    simp only [Option.map_some]
    rw [earTri_rotate_one l (Nat.mod_lt _ (by omega)), clipList_rotate_one l (Nat.mod_lt _ (by omega)),
      pred_succ_mod hp]

/-- **Rotation does not change the output** of the abstract algorithm, when position `1` fails
the ear test. -/
theorem earClipList_rotate_one (l : List ℕ) (hnd : l.Nodup) (h3 : 3 < l.length)
    (he : ¬ earTest P l 1) : earClipList P (l.rotate 1) = earClipList P l := by
  rw [earClipList_of_lt P _ (by rw [List.length_rotate]; exact h3), earClipList_of_lt P l h3,
    earClipStep_rotate_one P l hnd (by omega) he]

/-- **The ear test at position `1`, in the kernel's form** (`earTest_exec`). -/
theorem earTest_one_iff (l : List ℕ) (hnd : l.Nodup) (h3 : 3 ≤ l.length) :
    earTest P l 1 ↔
      (det (P.vtx (cyc l 0)) (P.vtx (cyc l 1)) (P.vtx (cyc l 2)) ≠ 0 ∧
      (∀ p, 3 ≤ p → p < l.length → P.vtx (cyc l p) ∉ convexHull ℝ
        ({P.vtx (cyc l 0), P.vtx (cyc l 1), P.vtx (cyc l 2)} : Set Point)) ∧
      parity (Polygon.mk (l.map P.vtx)) (lerp (P.vtx (cyc l 0)) (P.vtx (cyc l 2)) (1 / 2)) =
        true) := by
  rw [earTest_iff_list P l 1 hnd h3 (by omega)]
  have e0 : l.getD ((1 + l.length - 1) % l.length) 0 = cyc l 0 := by
    unfold cyc; rw [show 1 + l.length - 1 = l.length by omega, Nat.mod_self, Nat.zero_mod]
  have e1 : l.getD 1 0 = cyc l 1 := by
    unfold cyc; rw [Nat.mod_eq_of_lt (by omega)]
  have e2 : l.getD ((1 + 1) % l.length) 0 = cyc l 2 := rfl
  rw [e0, e1, e2]
  refine and_congr_right fun _ => and_congr ?_ Iff.rfl
  constructor
  · intro h p hp3 hpm
    refine h (cyc l p) (cyc_mem l (by omega) p) ?_ ?_ ?_ <;>
      (rw [cyc_eq_getElem l hpm, cyc_eq_getElem l (by omega)]
       intro heq
       have := hnd.getElem_inj_iff.1 heq
       omega)
  · intro h x hx h0 h1 h2
    obtain ⟨p, hp, rfl⟩ := List.getElem_of_mem hx
    rw [← cyc_eq_getElem l hp] at h0 h1 h2 ⊢
    refine h p ?_ hp
    by_contra hlt
    have : p = 0 ∨ p = 1 ∨ p = 2 := by omega
    rcases this with rfl | rfl | rfl
    · exact h0 rfl
    · exact h1 rfl
    · exact h2 rfl

/-! ### The potential -/

/-- The number of failed tests before the first ear: `(p + m - 1) % m` for `findEar P l = some p`. -/
noncomputable def rotPos (l : List ℕ) : ℕ :=
  match findEar P l with
  | some p => (p + l.length - 1) % l.length
  | none => 0

theorem rotPos_of_some {l : List ℕ} {p : ℕ} (h : findEar P l = some p) :
    rotPos P l = (p + l.length - 1) % l.length := by
  unfold rotPos; rw [h]

/-- `rotPos P l < m` for a nonempty list. -/
theorem rotPos_lt (l : List ℕ) (hl : 0 < l.length) : rotPos P l < l.length := by
  unfold rotPos
  cases findEar P l with
  | none => exact hl
  | some p => exact Nat.mod_lt _ hl

/-- The termination potential of the main loop. -/
noncomputable def pot (l : List ℕ) : ℕ := (l.length - 3) * (P.n + 1) + rotPos P l

/-- Index arithmetic: stepping back once more from `(p + m - 1) % m` decreases it, for
`p < m`, `p ≠ 1`. -/
theorem pred_mod_lt {m p : ℕ} (h2 : 2 ≤ m) (hp : p < m) (hp1 : p ≠ 1) :
    ((p + m - 1) % m + m - 1) % m < (p + m - 1) % m := by
  rcases Nat.eq_zero_or_pos p with rfl | hpos
  · rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega : m - 1 < m),
      show m - 1 + m - 1 = (m - 2) + m by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega : m - 2 < m)]
    omega
  · rw [show p + m - 1 = (p - 1) + m by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega : p - 1 < m), show p - 1 + m - 1 = (p - 2) + m by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : p - 2 < m)]
    omega

/-- **Rotation decreases the potential** (when position `1` is not an ear). -/
theorem pot_rotate_lt {l : List ℕ} (hI : Inv P l) (h3 : 3 < l.length) (he : ¬ earTest P l 1) :
    pot P (l.rotate 1) < pot P l := by
  obtain ⟨p, hp, hplt, -⟩ := findEar_isSome P l hI.2.2.2 h3
  have hp1 : p ≠ 1 := fun h => he (h ▸ (findEar_some P l hp).2.1)
  unfold pot
  rw [List.length_rotate, rotPos_of_some P hp,
    rotPos_of_some P (by rw [findEar_rotate_one P l hI.1 (by omega) he, hp]; rfl),
    List.length_rotate]
  have := pred_mod_lt (by omega) hplt hp1
  simp only []
  omega

/-- **Clipping decreases the potential** (`3 < m ≤ n`). -/
theorem pot_clip_lt {l : List ℕ} (hI : Inv P l) (h3 : 3 < l.length) :
    pot P (clipList l 1) < pot P l := by
  have hmn : l.length ≤ P.n := length_le_of_nodup_lt hI.1 hI.2.1
  have hlen := length_clipList l 1 (by omega)
  have hr := rotPos_lt P (clipList l 1) (by omega)
  unfold pot
  rw [hlen]
  obtain ⟨k, hk⟩ : ∃ k, l.length = k + 4 := ⟨l.length - 4, by omega⟩
  rw [hk, show k + 4 - 1 - 3 = k by omega, show k + 4 - 3 = k + 1 by omega, Nat.succ_mul]
  omega

/-- The potential of the initial list is at most `(n + 1) ^ 2`. -/
theorem pot_le (l : List ℕ) (hmn : l.length ≤ P.n) (hl : 0 < l.length) :
    pot P l ≤ (P.n + 1) ^ 2 := by
  have hr := rotPos_lt P l hl
  unfold pot
  have h1 : (l.length - 3) * (P.n + 1) ≤ P.n * (P.n + 1) := Nat.mul_le_mul_right _ (by omega)
  have h2 : (P.n + 1) ^ 2 = P.n * (P.n + 1) + (P.n + 1) := by ring
  omega

/-! ### The program -/

/-- `nreg 3 := n; nreg 4 := 1; nreg 11 := 3; nreg 12 := 0`. -/
def initRegs : Stmt := block [.inputSize 3, .constN 4 1, .constN 11 3, .constN 12 0]

/-- One step of the table initialisation (`x = nreg 12`): `nreg 13 := x + 1;
if nreg 13 < n then nmem x := nreg 13 else (nreg 13 := 0; nmem x := nreg 13); x := x + 1`. -/
def initBody : Stmt :=
  .seq (block [.addN 13 12 4])
    (.seq (.ifLtN 13 3 (block [.storeN 12 13]) (block [.constN 13 0, .storeN 12 13]))
      (block [.addN 12 12 4]))

/-- `while x < n do initBody`. -/
def initLoop : Stmt := .whileLtN 12 3 initBody

/-- **Initialisation**: the constants, `rreg 16 := 1/2`, the successor table of
`List.range n`, then `nreg 1 := 0; nreg 2 := n`. -/
def initStmt : Stmt :=
  .seq initRegs (.seq halfInit (.seq initLoop (block [.constN 1 0, .copyN 2 3])))

/-- The clipping step: `emit (i, j, k); nmem i := k; m := m - 1`. -/
def clipStmt : Stmt := block [.emit 1 5 6, .storeN 1 6, .subN 2 2 4]

/-- The loop body: the ear test, then rotate (`i := j`) if the flag is `0`, else clip. -/
def loopBody : Stmt := .seq earTestStmt (.ifLtN 0 4 (.instr (.copyN 1 5)) clipStmt)

/-- **The main loop**: `while 3 < m do loopBody`. -/
def mainLoop : Stmt := .whileLtN 11 2 loopBody

/-- The last triangle: `j := next i; k := next j; emit (i, j, k)`. -/
def finalStmt : Stmt := block [.loadN 5 1, .loadN 6 5, .emit 1 5 6]

/-- **The ear-clipping triangulator.** -/
def earClipStmt : Stmt := .seq initStmt (.seq mainLoop finalStmt)

/-! ### Table initialisation -/

section init
variable {W : ℕ}

/-- The body of the initialisation loop: cost `≤ 6`; `x` is incremented and `nmem x` is set
to `(if x + 1 < n then x + 1 else 0)`.  Requires `nreg 3 = n`, `nreg 4 = 1`, `x ≤ n` and
`n + 1 ≤ W`. -/
theorem initBody_exec (c : Config) (hc : WordsBounded W c) (hW : P.n + 1 ≤ W)
    (h3 : c.nreg 3 = P.n) (h4 : c.nreg 4 = 1) (hx : c.nreg 12 ≤ P.n) :
    ∃ c' k, Exec P W initBody c c' k ∧ k ≤ 6 ∧ c'.nreg 12 = c.nreg 12 + 1 ∧
      c'.nmem = upd c.nmem (c.nreg 12) (if c.nreg 12 + 1 < P.n then c.nreg 12 + 1 else 0) ∧
      (∀ r, r ≠ 12 → r ≠ 13 → c'.nreg r = c.nreg r) ∧ c'.rreg = c.rreg ∧ c'.rmem = c.rmem ∧
      c'.output = c.output := by
  unfold initBody
  refine spec_seq ?_
  exec_block
  · -- `addN 13 12 4`: `x + 1 ≤ W`
    rw [h4]; omega
  refine spec_seq ?_
  by_cases hlt : c.nreg 12 + 1 < P.n
  · refine spec_ifLtN_true (by config_simp; rw [h4, h3]; exact hlt) ?_
    exec_block
    · -- `addN 12 12 4`
      config_simp; rw [h4]; omega
    · refine ⟨by omega, by config_simp; rw [h4], ?_, fun r h12 h13 => ?_, rfl, rfl, rfl⟩
      · config_simp; rw [h4, ite_eq_left hlt]
      · simp [h12, h13]
  · refine spec_ifLtN_false (by config_simp; rw [h4, h3]; exact hlt) ?_
    exec_block
    · -- `constN 13 0`
      omega
    · -- `addN 12 12 4`
      config_simp; rw [h4]; omega
    · refine ⟨by omega, by config_simp; rw [h4], ?_, fun r h12 h13 => ?_, rfl, rfl, rfl⟩
      · config_simp; rw [ite_eq_right hlt]
      · simp [h12, h13]

/-- The invariant of the initialisation loop, relative to the configuration `c₀` at entry:
word bound, `nreg 3 = n`, `nreg 4 = 1`, `x ≤ n`, the table is set below `x`, and the frame. -/
def InitInv (P : Polygon) (W : ℕ) (c₀ c : Config) : Prop :=
  WordsBounded W c ∧ c.nreg 3 = P.n ∧ c.nreg 4 = 1 ∧ c.nreg 12 ≤ P.n ∧
    (∀ y, y < c.nreg 12 → c.nmem y = if y + 1 < P.n then y + 1 else 0) ∧
    (∀ r, r ≠ 12 → r ≠ 13 → c.nreg r = c₀.nreg r) ∧ c.rreg = c₀.rreg ∧ c.rmem = c₀.rmem ∧
    c.output = c₀.output

/-- One iteration preserves `InitInv`, costs `≤ 6` and decreases `n - x`. -/
theorem initBody_inv (c₀ : Config) (hW : P.n + 1 ≤ W) (c : Config) (hI : InitInv P W c₀ c)
    (ht : c.nreg 12 < c.nreg 3) :
    ∃ c' k, Exec P W initBody c c' k ∧ InitInv P W c₀ c' ∧ k ≤ 6 ∧
      P.n - c'.nreg 12 < P.n - c.nreg 12 := by
  obtain ⟨hw, h3, h4, hx, hmem, hfn, hfr, hrm, hout⟩ := hI
  rw [h3] at ht
  obtain ⟨c', k, ex, hk, hx', hnm', hfn', hfr', hrm', hout'⟩ :=
    initBody_exec (W := W) P c hw hW h3 h4 hx
  refine ⟨c', k, ex, ⟨ex.wb_right, by rw [hfn' 3 (by omega) (by omega), h3],
    by rw [hfn' 4 (by omega) (by omega), h4], by omega, ?_,
    fun r h12 h13 => by rw [hfn' r h12 h13, hfn r h12 h13], hfr'.trans hfr, hrm'.trans hrm,
    hout'.trans hout⟩, hk, by omega⟩
  intro y hy
  rw [hx'] at hy
  rw [hnm', Machine.upd_apply]
  by_cases hyx : y = c.nreg 12
  · subst hyx; rw [ite_eq_left rfl]
  · rw [ite_eq_right hyx]; exact hmem y (by omega)

/-- **Spec lemma for `initStmt`.**  With `n + 1 ≤ W` and `3 ≤ W`: cost `≤ 8 * n + 11`;
afterwards the natural memory holds the successor table of `List.range n`, `nreg 1 = 0`,
`nreg 2 = n`, `nreg 3 = n`, `nreg 4 = 1`, `nreg 11 = 3`, `rreg 16 = 1/2`, and the output is
unchanged. -/
theorem init_exec (hW : P.n + 1 ≤ W) (h3W : 3 ≤ W) (c : Config) (hc : WordsBounded W c) :
    ∃ c' k, Exec P W initStmt c c' k ∧ k ≤ 8 * P.n + 11 ∧ SuccTable c' P.n (List.range P.n) ∧
      c'.nreg 1 = 0 ∧ c'.nreg 2 = P.n ∧ c'.nreg 3 = P.n ∧ c'.nreg 4 = 1 ∧ c'.nreg 11 = 3 ∧
      c'.rreg 16 = (1 / 2 : ℝ) ∧ c'.output = c.output := by
  unfold initStmt initRegs
  refine spec_seq ?_
  exec_block
  · omega
  · omega
  · omega
  · omega
  refine spec_seq (spec_use (halfInit_exec _ ‹_›) ?_)
  rintro c₁ k₁ hk₁ hw₁ ⟨h16, -, hn₁, hnm₁, -, hout₁⟩
  config_simp at hn₁
  config_simp at hnm₁
  config_simp at hout₁
  have n3 : c₁.nreg 3 = P.n := by rw [hn₁]; simp
  have n4 : c₁.nreg 4 = 1 := by rw [hn₁]; simp
  have n11 : c₁.nreg 11 = 3 := by rw [hn₁]; simp
  have n12 : c₁.nreg 12 = 0 := by rw [hn₁]; simp
  refine spec_seq ?_
  unfold initLoop
  refine spec_imp (Exec.whileLtN_bounded (InitInv P W c₁) (fun d => P.n - d.nreg 12) 6
    (fun _ h => h.1) (fun d hI ht => initBody_inv (W := W) P c₁ hW d hI ht) ?_) ?_
  · exact ⟨hw₁, n3, n4, by rw [n12]; exact Nat.zero_le _, fun y hy => by rw [n12] at hy; omega,
      fun _ _ _ => rfl, rfl, rfl, rfl⟩
  · rintro c₂ k₂ ⟨⟨hw₂, h3, h4, hx, hmem, hfn, hfr, hrm, hout⟩, hexit, hk₂⟩
    rw [h3] at hexit
    rw [n12] at hk₂
    exec_block
    · omega
    · have hx' : c₂.nreg 12 = P.n := by omega
      refine ⟨by omega, ?_, by config_simp, by config_simp; exact h3, by config_simp; exact h3,
        by config_simp; rw [hfn 4 (by omega) (by omega), n4],
        by config_simp; rw [hfn 11 (by omega) (by omega), n11],
        by config_simp; rw [hfr, h16], by config_simp; rw [hout, hout₁]⟩
      refine ⟨List.nodup_range, fun x hx => List.mem_range.1 hx, fun p hp => ?_⟩
      rw [List.length_range] at hp
      config_simp
      simp only [List.getElem_range]
      rw [hmem p (by omega)]
      unfold cyc
      rw [List.length_range, getD_range (Nat.mod_lt _ (by omega))]
      split_ifs with h
      · rw [Nat.mod_eq_of_lt h]
      · rw [show p + 1 = P.n by omega, Nat.mod_self]

end init

/-! ### The main loop -/

/-- **The loop invariant of the main loop**, relative to the final output `out`: the word
bound, the constants `nreg 4 = 1`, `nreg 11 = 3`, `rreg 16 = 1/2`, and a list `l` satisfying
the abstract invariant `Inv P l` with the successor table `SuccTable c P.n l`,
`nreg 1 = cyc l 0`, `nreg 2 = l.length`, and `c.output ++ earClipList P l = out`. -/
def MainInv (P : Polygon) (W : ℕ) (out : List Polygon.Triangle) (c : Config) : Prop :=
  WordsBounded W c ∧ c.nreg 4 = 1 ∧ c.nreg 11 = 3 ∧ c.rreg 16 = (1 / 2 : ℝ) ∧
    ∃ l, Inv P l ∧ SuccTable c P.n l ∧ c.nreg 1 = cyc l 0 ∧ c.nreg 2 = l.length ∧
      c.output ++ earClipList P l = out

section mainloop
variable {W : ℕ} {out : List Polygon.Triangle}

/-- **The clipping step re-establishes the invariant** (with the list `clipList l 1`) and
decreases the potential.  `c₁` is the configuration after the ear test, `c'` the one after
`clipStmt`, described by the equations `e…`. -/
theorem mainInv_clip {c₁ c' : Config} {l : List ℕ} (hInv : Inv P l) (h3 : 3 < l.length)
    (he : earTest P l 1) (hT : SuccTable c₁ P.n l) (hi : c₁.nreg 1 = cyc l 0)
    (hm : c₁.nreg 2 = l.length) (h4 : c₁.nreg 4 = 1) (h11 : c₁.nreg 11 = 3)
    (h16 : c₁.rreg 16 = (1 / 2 : ℝ)) (h5 : c₁.nreg 5 = cyc l 1) (h6 : c₁.nreg 6 = cyc l 2)
    (hout : c₁.output ++ earClipList P l = out) (hw' : WordsBounded W c')
    (e1 : c'.nreg 1 = c₁.nreg 1) (e2 : c'.nreg 2 = c₁.nreg 2 - c₁.nreg 4)
    (e4 : c'.nreg 4 = c₁.nreg 4) (e11 : c'.nreg 11 = c₁.nreg 11) (e16 : c'.rreg 16 = c₁.rreg 16)
    (enm : c'.nmem = upd c₁.nmem (c₁.nreg 1) (c₁.nreg 6))
    (eout : c'.output = c₁.output ++ [(c₁.nreg 1, c₁.nreg 5, c₁.nreg 6)]) :
    MainInv P W out c' ∧ pot P (listOf c') < pot P l := by
  have hT' : SuccTable c' P.n (clipList l 1) :=
    hT.clip_one (by omega) (by rw [enm, hi, h6])
  have hi' : c'.nreg 1 = cyc (clipList l 1) 0 := by
    rw [e1, hi, cyc_clipList_one_zero l (by omega)]
  have hm' : c'.nreg 2 = (clipList l 1).length := by
    rw [e2, hm, h4, length_clipList l 1 (by omega)]
  refine ⟨⟨hw', by rw [e4, h4], by rw [e11, h11], by rw [e16, h16], clipList l 1,
    inv_clipList P l hInv h3 (by omega) he, hT', hi', hm', ?_⟩, ?_⟩
  · rw [eout, hi, h5, h6, List.append_assoc, List.singleton_append, ← earTri_one l (by omega),
      ← earClipList_of_step P l h3
        ((earClipStep_eq_some_iff P l).2 ⟨1, findEar_eq_one P l (by omega) he, rfl, rfl⟩), hout]
  · rw [listOf_eq hT' hi' hm']
    exact pot_clip_lt P hInv h3

/-- **The rotation step re-establishes the invariant** (with the list `l.rotate 1`) and
decreases the potential. -/
theorem mainInv_rotate {c₁ c' : Config} {l : List ℕ} (hInv : Inv P l) (h3 : 3 < l.length)
    (he : ¬ earTest P l 1) (hT : SuccTable c₁ P.n l) (hm : c₁.nreg 2 = l.length)
    (h4 : c₁.nreg 4 = 1) (h11 : c₁.nreg 11 = 3) (h16 : c₁.rreg 16 = (1 / 2 : ℝ))
    (h5 : c₁.nreg 5 = cyc l 1) (hout : c₁.output ++ earClipList P l = out)
    (hw' : WordsBounded W c') (e1 : c'.nreg 1 = c₁.nreg 5) (e2 : c'.nreg 2 = c₁.nreg 2)
    (e4 : c'.nreg 4 = c₁.nreg 4) (e11 : c'.nreg 11 = c₁.nreg 11) (e16 : c'.rreg 16 = c₁.rreg 16)
    (enm : c'.nmem = c₁.nmem) (eout : c'.output = c₁.output) :
    MainInv P W out c' ∧ pot P (listOf c') < pot P l := by
  have hT' : SuccTable c' P.n (l.rotate 1) := (hT.of_nmem_eq enm).rotate 1
  have hi' : c'.nreg 1 = cyc (l.rotate 1) 0 := by rw [e1, h5, cyc_rotate, Nat.zero_add]
  have hm' : c'.nreg 2 = (l.rotate 1).length := by rw [e2, hm, List.length_rotate]
  refine ⟨⟨hw', by rw [e4, h4], by rw [e11, h11], by rw [e16, h16], l.rotate 1,
    inv_rotate P hInv, hT', hi', hm', ?_⟩, ?_⟩
  · rw [eout, earClipList_rotate_one P l hInv.1 h3 he, hout]
  · rw [listOf_eq hT' hi' hm']
    exact pot_rotate_lt P hInv h3 he

/-- **One iteration of the main loop** preserves `MainInv`, costs `≤ 61 * n + 5`, and
strictly decreases the potential `pot P (listOf c)`. -/
theorem loopBody_inv (c : Config) (hI : MainInv P W out c) (ht : c.nreg 11 < c.nreg 2) :
    ∃ c' k, Exec P W loopBody c c' k ∧ MainInv P W out c' ∧ k ≤ 61 * P.n + 5 ∧
      pot P (listOf c') < pot P (listOf c) := by
  obtain ⟨hw, h4, h11, h16, l, hInv, hT, hi, hm, hout⟩ := hI
  have h3 : 3 < l.length := by rw [h11, hm] at ht; exact ht
  have hmn : l.length ≤ P.n := length_le_of_nodup_lt hInv.1 hInv.2.1
  rw [listOf_eq hT hi hm]
  unfold loopBody
  refine spec_seq (spec_use (earTest_exec (P := P) (W := W) c hw hT hm (by omega) h4 hi h16) ?_)
  rintro c₁ k₁ hk₁ hw₁ ⟨hiff, h01, h5, h6, -, hfn, h16', -, hnm, -, hout₁⟩
  have n1 : c₁.nreg 1 = cyc l 0 := by
    rw [hfn 1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), hi]
  have n2 : c₁.nreg 2 = l.length := by
    rw [hfn 2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), hm]
  have n4 : c₁.nreg 4 = 1 := by
    rw [hfn 4 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), h4]
  have n11 : c₁.nreg 11 = 3 := by
    rw [hfn 11 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), h11]
  have n16 : c₁.rreg 16 = (1 / 2 : ℝ) := by rw [h16', h16]
  have hT₁ : SuccTable c₁ P.n l := hT.of_nmem_eq hnm
  have hout₁' : c₁.output ++ earClipList P l = out := by rw [hout₁, hout]
  rw [← earTest_one_iff P l hInv.1 (by omega)] at hiff
  by_cases he : earTest P l 1
  · -- an ear: clip
    have h0 : c₁.nreg 0 = 1 := hiff.mpr he
    refine spec_ifLtN_false (by rw [h0, n4]; omega) ?_
    unfold clipStmt
    exec_block
    obtain ⟨hI', hp⟩ := mainInv_clip (W := W) P hInv h3 he hT₁ n1 n2 n4 n11 n16 h5 h6 hout₁'
      ‹WordsBounded _ _› (by config_simp) (by config_simp) (by config_simp) (by config_simp)
      (by config_simp) (by config_simp) (by config_simp)
    exact ⟨hI', by omega, hp⟩
  · -- not an ear: rotate
    have h0 : c₁.nreg 0 = 0 := by
      rcases h01 with h | h
      · exact h
      · exact absurd (hiff.mp h) he
    refine spec_ifLtN_true (by rw [h0, n4]; omega)
      (spec_instr (Exec.copyN hw₁ 1 5) fun hw₂ => ?_)
    obtain ⟨hI', hp⟩ := mainInv_rotate (W := W) P hInv h3 he hT₁ n2 n4 n11 n16 h5 hout₁'
      hw₂ (by config_simp) (by config_simp) (by config_simp) (by config_simp) (by config_simp)
      (by config_simp) (by config_simp)
    exact ⟨hI', by omega, hp⟩

/-- **Spec lemma for `mainLoop`.**  From a configuration satisfying `MainInv`, the loop
executes with cost `≤ (61 * n + 7) * pot P (listOf c) + 2` and ends in a configuration
satisfying `MainInv` with `¬ 3 < m`. -/
theorem mainLoop_exec (c : Config) (hI : MainInv P W out c) :
    ∃ c' k, Exec P W mainLoop c c' k ∧ k ≤ (61 * P.n + 7) * pot P (listOf c) + 2 ∧
      MainInv P W out c' ∧ ¬ c'.nreg 11 < c'.nreg 2 := by
  unfold mainLoop
  obtain ⟨c', k, ex, hI', hexit, hk⟩ := Exec.whileLtN_bounded (MainInv P W out)
    (fun d => pot P (listOf d)) (61 * P.n + 5) (fun _ h => h.1)
    (fun d hI ht => loopBody_inv (W := W) (out := out) P d hI ht) hI
  rw [show 61 * P.n + 5 + 2 = 61 * P.n + 7 by omega] at hk
  exact ⟨c', k, ex, hk, hI', hexit⟩

end mainloop

/-! ### The whole program -/

/-- **Spec lemma for `earClipStmt`.**  For a simple polygon `P` and `n + 1 ≤ W`, from any
word-bounded configuration the program executes with cost
`≤ (61 * n + 7) * pot P (List.range n) + 8 * n + 16` and appends `earClip P` to the output. -/
theorem earClipStmt_exec (hP : P.Simple) {W : ℕ} (hW : P.n + 1 ≤ W) (c : Config)
    (hc : WordsBounded W c) :
    ∃ c' k, Exec P W earClipStmt c c' k ∧
      k ≤ (61 * P.n + 7) * pot P (List.range P.n) + 8 * P.n + 16 ∧
      c'.output = c.output ++ earClip P := by
  have hn3 : 3 ≤ P.n := hP.1
  unfold earClipStmt
  refine spec_seq (spec_use (init_exec (W := W) P hW (by omega) c hc) ?_)
  rintro c₁ k₁ hk₁ hw₁ ⟨hT, h1, h2, -, h4, h11, h16, hout₁⟩
  have hi₁ : c₁.nreg 1 = cyc (List.range P.n) 0 := by
    rw [h1]; unfold cyc; rw [List.length_range, Nat.zero_mod, getD_range (by omega)]
  have hm₁ : c₁.nreg 2 = (List.range P.n).length := by rw [h2, List.length_range]
  have hI : MainInv P W (c.output ++ earClip P) c₁ :=
    ⟨hw₁, h4, h11, h16, List.range P.n, inv_range P hP, hT, hi₁, hm₁, by rw [hout₁]; rfl⟩
  refine spec_seq (spec_use (mainLoop_exec (W := W) P c₁ hI) ?_)
  rintro c₂ k₂ hk₂ hw₂ ⟨⟨-, -, h11₂, -, l, hInv, hT₂, hi₂, hm₂, hout₂⟩, hexit⟩
  rw [listOf_eq hT hi₁ hm₁] at hk₂
  have hm3 : l.length = 3 := by
    rw [h11₂, hm₂] at hexit
    have := hInv.2.2.1
    omega
  unfold finalStmt
  exec_block
  refine ⟨by omega, ?_⟩
  config_simp
  rw [hi₂, hT₂.nmem_cyc (by omega), hT₂.nmem_cyc (by omega), ← hout₂,
    earClipList_of_le P l (by omega)]
  have e : (cyc l 0, cyc l 1, cyc l 2) = (l.getD 0 0, l.getD 1 0, l.getD 2 0) := by
    unfold cyc; rw [hm3]
  rw [e]

/-- The cost bound of `earClipStmt_exec` in cubic form: `≤ 70 * (n + 1) ^ 3 - 1` (so that the
final `halt` fits in `70 * (n + 1) ^ 3`). -/
theorem earClipStmt_exec_cubic (hP : P.Simple) {W : ℕ} (hW : P.n + 1 ≤ W) (c : Config)
    (hc : WordsBounded W c) :
    ∃ c' k, Exec P W earClipStmt c c' k ∧ k + 1 ≤ 70 * (P.n + 1) ^ 3 ∧
      c'.output = c.output ++ earClip P := by
  obtain ⟨c', k, ex, hk, hout⟩ := earClipStmt_exec P hP hW c hc
  refine ⟨c', k, ex, ?_, hout⟩
  have hn3 : 3 ≤ P.n := hP.1
  have hpot : pot P (List.range P.n) ≤ (P.n + 1) ^ 2 :=
    pot_le P _ (by rw [List.length_range]) (by rw [List.length_range]; omega)
  have hA : (61 * P.n + 7) * pot P (List.range P.n) ≤ (68 * (P.n + 1)) * (P.n + 1) ^ 2 :=
    Nat.mul_le_mul (by omega) hpot
  have hB : (68 * (P.n + 1)) * (P.n + 1) ^ 2 = 68 * (P.n + 1) ^ 3 := by ring
  have hC : 4 * (P.n + 1) ≤ (P.n + 1) * (P.n + 1) := Nat.mul_le_mul_right _ (by omega)
  have hD : 16 * (P.n + 1) ≤ (P.n + 1) * (P.n + 1) * (P.n + 1) :=
    calc 16 * (P.n + 1) = 4 * (4 * (P.n + 1)) := by ring
      _ ≤ 4 * ((P.n + 1) * (P.n + 1)) := Nat.mul_le_mul_left _ hC
      _ ≤ (P.n + 1) * ((P.n + 1) * (P.n + 1)) := Nat.mul_le_mul_right _ (by omega)
      _ = (P.n + 1) * (P.n + 1) * (P.n + 1) := by ring
  have hE : (P.n + 1) ^ 3 = (P.n + 1) * (P.n + 1) * (P.n + 1) := by ring
  omega

end

end EarClip

end Chazelle
