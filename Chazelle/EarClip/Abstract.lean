module

public import Chazelle.EarClip.SubPoly

/-!
# The abstract ear-clipping algorithm

The remaining polygon is a list `l` of original indices (`subPoly P l`, see `SubPoly.lean`).

* `earTest P l p`: the arithmetic ear test at position `p` of `l`, literally the right-hand
  side of `Chazelle.Ears.isEar_iff` for `Q = subPoly P l`; so `earTest P l p ↔ IsEar Q p`
  whenever `Q` is simple, `4 ≤ l.length` and `p < l.length` (`earTest_iff_isEar`).
  `earTest_iff_list` restates it on original indices (for `l.Nodup`), and `earTest_rotate`
  shows that testing position `1` of `l.rotate r` is testing position `(r + 1) % m` of `l`.
* **Scan order.**  `findEar P l` returns the first position, in the order
  `1, 2, …, m - 1, 0` (i.e. position `(r + 1) % m` for `r = 0, 1, …, m - 1`: this is the RAM
  loop, which tests the corner `j = next i` and rotates `i := j` on failure), that passes the
  test (`findEar_some`, `findEar_none`, `findEar_some_of_exists`).
* `earTri l p := (l.getD ((p + m - 1) % m) 0, l.getD p 0, l.getD ((p + 1) % m) 0)` is the emitted
  triangle `(l[p-1], l[p], l[p+1])` in original indices.
* `earClipStep P l = (findEar P l).map fun p => (earTri l p, clipList l p)` is one step:
  the emitted triangle and the new list, which starts at the predecessor `l[p-1]`.
* `earClipList P l`: while `3 < l.length`, step; finally emit `(l[0], l[1], l[2])`.
  `earClip P := earClipList P (List.range P.n)`.
* `Inv P l := l.Nodup ∧ (∀ x ∈ l, x < P.n) ∧ 3 ≤ l.length ∧ (subPoly P l).Simple` is preserved
  by a step (`inv_step`), and a step exists whenever `3 < l.length` (`earClipStep_isSome`).
* **Correctness**: `earClip_weakTriangulates`, `earClip_triangulates`, `length_earClip`.
-/

namespace Chazelle.EarClip

@[expose] public section

open Chazelle.Jordan
open Chazelle.Existence
open Chazelle.Ears
open Chazelle.Geometry (lerp)

variable (P : Polygon)

/-! ### The ear test -/

/-- **The arithmetic ear test** at position `p` of `l`, for `Q = subPoly P l`: the corner
`(prev p, p, next p)` is nondegenerate, no other vertex of `Q` lies in its closed triangle,
and the midpoint of the chord has odd parity.  Literally the right-hand side of
`Chazelle.Ears.isEar_iff`. -/
def earTest (l : List ℕ) (p : ℕ) : Prop :=
  det ((subPoly P l).vtx (prevIdx (subPoly P l) p)) ((subPoly P l).vtx p)
      ((subPoly P l).vtx ((p + 1) % (subPoly P l).n)) ≠ 0 ∧
  (∀ j, j < (subPoly P l).n → j ≠ prevIdx (subPoly P l) p → j ≠ p →
    j ≠ (p + 1) % (subPoly P l).n →
    (subPoly P l).vtx j ∉ convexHull ℝ
      ({(subPoly P l).vtx (prevIdx (subPoly P l) p), (subPoly P l).vtx p,
        (subPoly P l).vtx ((p + 1) % (subPoly P l).n)} : Set Point)) ∧
  parity (subPoly P l)
    (lerp ((subPoly P l).vtx (prevIdx (subPoly P l) p))
      ((subPoly P l).vtx ((p + 1) % (subPoly P l).n)) (1 / 2)) = true

/-- **The ear test is the ear predicate** for a simple remaining polygon with `≥ 4` vertices. -/
theorem earTest_iff_isEar (l : List ℕ) (p : ℕ) (hQ : (subPoly P l).Simple)
    (h4 : 4 ≤ l.length) (hp : p < l.length) : earTest P l p ↔ IsEar (subPoly P l) p := by
  unfold earTest
  exact (isEar_iff (subPoly P l) p hQ (by rw [n_subPoly]; exact h4)
    (by rw [n_subPoly]; exact hp)).symm

/-- The predecessor index of position `p` in a list of length `m`. -/
theorem prevIdx_subPoly (l : List ℕ) (p : ℕ) :
    prevIdx (subPoly P l) p = (p + l.length - 1) % l.length := by
  unfold prevIdx; rw [n_subPoly]

/-- **The ear test on original indices.**  For `l.Nodup`, `3 ≤ m` and `p < m`, with
`a = l[(p + m - 1) % m]`, `v = l[p]`, `b = l[(p + 1) % m]` (as `getD`): the test says
`det (P.vtx a) (P.vtx v) (P.vtx b) ≠ 0`, no `x ∈ l` other than `a, v, b` has `P.vtx x` in the
closed triangle, and the midpoint of `P.vtx a`, `P.vtx b` has odd parity w.r.t. `subPoly P l`. -/
theorem earTest_iff_list (l : List ℕ) (p : ℕ) (hnd : l.Nodup) (h3 : 3 ≤ l.length)
    (hp : p < l.length) :
    earTest P l p ↔
      det (P.vtx (l.getD ((p + l.length - 1) % l.length) 0)) (P.vtx (l.getD p 0))
          (P.vtx (l.getD ((p + 1) % l.length) 0)) ≠ 0 ∧
      (∀ x ∈ l, x ≠ l.getD ((p + l.length - 1) % l.length) 0 → x ≠ l.getD p 0 →
        x ≠ l.getD ((p + 1) % l.length) 0 →
        P.vtx x ∉ convexHull ℝ
          ({P.vtx (l.getD ((p + l.length - 1) % l.length) 0), P.vtx (l.getD p 0),
            P.vtx (l.getD ((p + 1) % l.length) 0)} : Set Point)) ∧
      parity (subPoly P l)
        (lerp (P.vtx (l.getD ((p + l.length - 1) % l.length) 0))
          (P.vtx (l.getD ((p + 1) % l.length) 0)) (1 / 2)) = true := by
  have hm : 0 < l.length := by omega
  unfold earTest
  rw [prevIdx_subPoly, n_subPoly, vtx_subPoly_getD P l (Nat.mod_lt _ hm), vtx_subPoly_getD P l hp,
    vtx_subPoly_getD P l (Nat.mod_lt _ hm)]
  refine and_congr_right fun _ => and_congr_left fun _ => ?_
  constructor
  · intro h x hx h1 h2 h3'
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    rw [← getD_eq_getElem_of_lt l 0 hj] at h1 h2 h3' ⊢
    rw [← vtx_subPoly_getD P l hj]
    refine h j hj ?_ ?_ ?_
    · rintro rfl; exact h1 rfl
    · rintro rfl; exact h2 rfl
    · rintro rfl; exact h3' rfl
  · intro h j hj h1 h2 h3'
    rw [vtx_subPoly_getD P l hj]
    have inj : ∀ i, i < l.length → l.getD j 0 = l.getD i 0 → j = i := by
      intro i hi hji
      rw [getD_eq_getElem_of_lt l 0 hj, getD_eq_getElem_of_lt l 0 hi] at hji
      exact hnd.getElem_inj_iff.1 hji
    refine h (l.getD j 0) (by rw [getD_eq_getElem_of_lt l 0 hj]; exact List.getElem_mem hj)
      (fun e => h1 (inj _ (Nat.mod_lt _ hm) e)) (fun e => h2 (inj _ hp e))
      (fun e => h3' (inj _ (Nat.mod_lt _ hm) e))

/-- `getD` of a rotated list. -/
theorem getD_rotate (l : List ℕ) (r k : ℕ) (hk : k < l.length) (d : ℕ) :
    (l.rotate r).getD k d = l.getD ((k + r) % l.length) d := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_rotate hk]

/-- **Rotation invariance of the ear test** (the RAM tests the corner at position `1` of the
current list `l.rotate r`): for `l.Nodup`, `3 ≤ m` and any `r`,
`earTest P (l.rotate r) 1 ↔ earTest P l ((r + 1) % m)`. -/
theorem earTest_rotate (l : List ℕ) (r : ℕ) (hnd : l.Nodup) (h3 : 3 ≤ l.length) :
    earTest P (l.rotate r) 1 ↔ earTest P l ((r + 1) % l.length) := by
  have hm : 0 < l.length := by omega
  have hr : r % l.length < l.length := Nat.mod_lt _ hm
  rw [earTest_iff_list P _ 1 (List.nodup_rotate.2 hnd) (by rw [List.length_rotate]; exact h3)
      (by rw [List.length_rotate]; omega),
    earTest_iff_list P l _ hnd h3 (Nat.mod_lt _ hm), List.length_rotate, subPoly_rotate,
    parity_rotate]
  have e0 : (l.rotate r).getD ((1 + l.length - 1) % l.length) 0 =
      l.getD (((r + 1) % l.length + l.length - 1) % l.length) 0 := by
    rw [show 1 + l.length - 1 = l.length by omega, Nat.mod_self, getD_rotate l r 0 hm,
      Nat.zero_add, ← Nat.mod_add_mod r l.length 1, succ_pred_mod hr]
  have e1 : (l.rotate r).getD 1 0 = l.getD ((r + 1) % l.length) 0 := by
    rw [getD_rotate l r 1 (by omega), Nat.add_comm 1 r]
  have e2 : (l.rotate r).getD ((1 + 1) % l.length) 0 =
      l.getD (((r + 1) % l.length + 1) % l.length) 0 := by
    rw [getD_rotate l r _ (Nat.mod_lt _ hm), Nat.mod_add_mod, Nat.mod_add_mod,
      show 1 + 1 + r = r + 1 + 1 by omega]
  rw [e0, e1, e2]
  refine and_congr_right fun _ => and_congr_left fun _ => ?_
  constructor
  · intro h x hx; exact h x (List.mem_rotate.2 hx)
  · intro h x hx; exact h x (List.mem_rotate.1 hx)

/-! ### Finding an ear: scan order `1, 2, …, m - 1, 0` -/

open scoped Classical in
/-- `findEarFrom P l f r`: test positions `(r + 1) % m, (r + 2) % m, …` for `f` rounds and
return the first that passes the ear test. -/
noncomputable def findEarFrom (l : List ℕ) : ℕ → ℕ → Option ℕ
  | 0, _ => none
  | f + 1, r =>
    if earTest P l ((r + 1) % l.length) then some ((r + 1) % l.length)
    else findEarFrom l f (r + 1)

/-- **The first ear position**, scanning positions `1, 2, …, m - 1, 0` (position `(r + 1) % m`
after `r` rotations of the start register, `r = 0, …, m - 1`). -/
noncomputable def findEar (l : List ℕ) : Option ℕ := findEarFrom P l l.length 0

theorem findEarFrom_some (l : List ℕ) :
    ∀ (f r p : ℕ), findEarFrom P l f r = some p →
      ∃ r', r ≤ r' ∧ r' < r + f ∧ p = (r' + 1) % l.length ∧ earTest P l p ∧
        ∀ r'', r ≤ r'' → r'' < r' → ¬ earTest P l ((r'' + 1) % l.length) := by
  intro f
  induction f with
  | zero => intro r p h; simp [findEarFrom] at h
  | succ f ih =>
    intro r p h
    classical
    simp only [findEarFrom] at h
    split_ifs at h with he
    · refine ⟨r, le_rfl, by omega, (Option.some.inj h).symm, ?_, fun _ _ _ => by omega⟩
      rw [← Option.some.inj h]; exact he
    · obtain ⟨r', hr1, hr2, hp, hp', hmin⟩ := ih (r + 1) p h
      refine ⟨r', by omega, by omega, hp, hp', ?_⟩
      intro r'' h1 h2
      by_cases hrr : r'' = r
      · subst hrr; exact he
      · exact hmin r'' (by omega) h2

theorem findEarFrom_none (l : List ℕ) :
    ∀ (f r : ℕ), findEarFrom P l f r = none →
      ∀ r', r ≤ r' → r' < r + f → ¬ earTest P l ((r' + 1) % l.length) := by
  intro f
  induction f with
  | zero => intro r _ r' _ _; omega
  | succ f ih =>
    intro r h r' h1 h2
    classical
    simp only [findEarFrom] at h
    split_ifs at h with he
    · by_cases hrr : r' = r
      · subst hrr; exact he
      · exact ih (r + 1) h r' (by omega) (by omega)

/-- **Specification of `findEar`**: if it returns `some p` then `p < m`, `p` passes the ear
test, and no position earlier in the scan order `1, …, m - 1, 0` (i.e. with a smaller
`(q + m - 1) % m`) passes it. -/
theorem findEar_some (l : List ℕ) {p : ℕ} (h : findEar P l = some p) :
    p < l.length ∧ earTest P l p ∧
      ∀ q, q < l.length → (q + l.length - 1) % l.length < (p + l.length - 1) % l.length →
        ¬ earTest P l q := by
  obtain ⟨r', -, hr2, hp, hp', hmin⟩ := findEarFrom_some P l _ _ _ h
  have hm : 0 < l.length := by omega
  refine ⟨hp ▸ Nat.mod_lt _ hm, hp', ?_⟩
  intro q hq hlt
  rw [hp, succ_pred_mod (by omega)] at hlt
  have := hmin _ (Nat.zero_le _) hlt
  rw [pred_succ_mod hq] at this
  exact this

/-- If `findEar` returns `none`, no position passes the ear test. -/
theorem findEar_none (l : List ℕ) (h : findEar P l = none) :
    ∀ p, p < l.length → ¬ earTest P l p := by
  intro p hp
  have := findEarFrom_none P l _ _ h ((p + l.length - 1) % l.length) (Nat.zero_le _)
    (by rw [Nat.zero_add]; exact Nat.mod_lt _ (by omega))
  rw [pred_succ_mod hp] at this
  exact this

/-- If some position passes the ear test, `findEar` returns one that does. -/
theorem findEar_some_of_exists (l : List ℕ) (h : ∃ p, p < l.length ∧ earTest P l p) :
    ∃ p, findEar P l = some p ∧ earTest P l p := by
  obtain ⟨q, hq, hq'⟩ := h
  cases hf : findEar P l with
  | none => exact absurd hq' (findEar_none P l hf q hq)
  | some p => exact ⟨p, rfl, (findEar_some P l hf).2.1⟩

/-- For a simple remaining polygon with `≥ 4` vertices, `findEar` finds an ear. -/
theorem findEar_isSome (l : List ℕ) (hQ : (subPoly P l).Simple) (h4 : 4 ≤ l.length) :
    ∃ p, findEar P l = some p ∧ p < l.length ∧ IsEar (subPoly P l) p := by
  obtain ⟨i, hi, he⟩ := exists_ear (subPoly P l) hQ (by rw [n_subPoly]; exact h4)
  rw [n_subPoly] at hi
  obtain ⟨p, hp, hp'⟩ := findEar_some_of_exists P l
    ⟨i, hi, (earTest_iff_isEar P l i hQ h4 hi).2 he⟩
  have hplt := (findEar_some P l hp).1
  exact ⟨p, hp, hplt, (earTest_iff_isEar P l p hQ h4 hplt).1 hp'⟩

/-! ### The algorithm -/

/-- The emitted triangle at position `p`: `(l[p-1], l[p], l[p+1])` in original indices. -/
def earTri (l : List ℕ) (p : ℕ) : Polygon.Triangle :=
  (l.getD ((p + l.length - 1) % l.length) 0, l.getD p 0, l.getD ((p + 1) % l.length) 0)

/-- `earTri` is the ear triangle of `subPoly P l` relabelled to original indices. -/
theorem relabelList_earTriangle (l : List ℕ) (p : ℕ) :
    relabelList l (earTriangle (subPoly P l) p) = earTri l p := by
  unfold relabelList earTriangle earTri
  rw [prevIdx_subPoly, n_subPoly]

/-- **One clipping step**: the first ear position `p` (scan order `1, …, m - 1, 0`), the
triangle `(l[p-1], l[p], l[p+1])`, and the new list `clipList l p` (starting at `l[p-1]`). -/
noncomputable def earClipStep (l : List ℕ) : Option (Polygon.Triangle × List ℕ) :=
  (findEar P l).map fun p => (earTri l p, clipList l p)

theorem earClipStep_eq_some_iff (l : List ℕ) {t : Polygon.Triangle} {l' : List ℕ} :
    earClipStep P l = some (t, l') ↔
      ∃ p, findEar P l = some p ∧ t = earTri l p ∧ l' = clipList l p := by
  unfold earClipStep
  constructor
  · intro h
    obtain ⟨p, hp, he⟩ := Option.map_eq_some_iff.1 h
    exact ⟨p, hp, (Prod.mk.inj he).1.symm, (Prod.mk.inj he).2.symm⟩
  · rintro ⟨p, hp, rfl, rfl⟩
    rw [hp]; rfl

theorem earClipStep_eq_none_iff (l : List ℕ) : earClipStep P l = none ↔ findEar P l = none := by
  unfold earClipStep
  exact Option.map_eq_none_iff

/-- **The ear-clipping recursion**: while `3 < l.length`, clip the first ear; at length `≤ 3`
emit `(l[0], l[1], l[2])`.  The `none` branch never occurs for simple input. -/
noncomputable def earClipList (l : List ℕ) : List Polygon.Triangle :=
  if _h3 : l.length ≤ 3 then [(l.getD 0 0, l.getD 1 0, l.getD 2 0)]
  else
    match findEar P l with
    | some p => earTri l p :: earClipList (clipList l p)
    | none => []
termination_by l.length
decreasing_by
  rw [length_clipList l p (by omega)]; omega

/-- Unfolding `earClipList` at length `≤ 3`. -/
theorem earClipList_of_le (l : List ℕ) (h3 : l.length ≤ 3) :
    earClipList P l = [(l.getD 0 0, l.getD 1 0, l.getD 2 0)] := by
  rw [earClipList, dite_eq_left h3]

/-- Unfolding `earClipList` at length `> 3`, through `earClipStep`. -/
theorem earClipList_of_lt (l : List ℕ) (h3 : 3 < l.length) :
    earClipList P l =
      match earClipStep P l with
      | some (t, l') => t :: earClipList P l'
      | none => [] := by
  rw [earClipList, dite_eq_right (by omega)]
  unfold earClipStep
  cases findEar P l <;> rfl

/-- Unfolding `earClipList` when a step succeeds. -/
theorem earClipList_of_step (l : List ℕ) (h3 : 3 < l.length) {t : Polygon.Triangle}
    {l' : List ℕ} (hs : earClipStep P l = some (t, l')) :
    earClipList P l = t :: earClipList P l' := by
  rw [earClipList_of_lt P l h3, hs]

/-- **The ear-clipping triangulation of `P`**, in original indices. -/
noncomputable def earClip : List Polygon.Triangle := earClipList P (List.range P.n)

/-! ### The invariant -/

/-- The loop invariant: distinct original indices, at least three of them, and the remaining
polygon is simple. -/
def Inv (l : List ℕ) : Prop :=
  l.Nodup ∧ (∀ x ∈ l, x < P.n) ∧ 3 ≤ l.length ∧ (subPoly P l).Simple

/-- The invariant holds initially. -/
theorem inv_range (hP : P.Simple) : Inv P (List.range P.n) :=
  ⟨List.nodup_range, fun x hx => List.mem_range.1 hx, by rw [List.length_range]; exact hP.1,
    by rw [subPoly_range]; exact hP⟩

/-- Clipping an ear (as found by the arithmetic test) preserves the invariant. -/
theorem inv_clipList (l : List ℕ) (hI : Inv P l) (h3 : 3 < l.length) {p : ℕ} (hp : p < l.length)
    (he : earTest P l p) : Inv P (clipList l p) := by
  obtain ⟨hnd, hlt, -, hQ⟩ := hI
  have he' := (earTest_iff_isEar P l p hQ h3 hp).1 he
  refine ⟨nodup_clipList hnd p, fun x hx => hlt x (mem_of_mem_clipList hx), ?_,
    simple_subPoly_clipList P l p (by omega) hp hQ he'⟩
  rw [length_clipList l p (by omega)]; omega

/-- **A step preserves the invariant** and shortens the list by one. -/
theorem inv_step (l : List ℕ) (hI : Inv P l) (h3 : 3 < l.length) {t : Polygon.Triangle}
    {l' : List ℕ} (hs : earClipStep P l = some (t, l')) :
    Inv P l' ∧ l'.length = l.length - 1 := by
  obtain ⟨p, hp, -, rfl⟩ := (earClipStep_eq_some_iff P l).1 hs
  obtain ⟨hplt, he, -⟩ := findEar_some P l hp
  exact ⟨inv_clipList P l hI h3 hplt he, length_clipList l p (by omega)⟩

/-- **A step exists** under the invariant whenever `3 < l.length`. -/
theorem earClipStep_isSome (l : List ℕ) (hI : Inv P l) (h3 : 3 < l.length) :
    ∃ t l', earClipStep P l = some (t, l') := by
  obtain ⟨p, hp, -, -⟩ := findEar_isSome P l hI.2.2.2 h3
  exact ⟨earTri l p, clipList l p, (earClipStep_eq_some_iff P l).2 ⟨p, hp, rfl, rfl⟩⟩

/-! ### Correctness -/

/-- **Main induction**: under the invariant, `earClipList P l` is the relabelling to original
indices of a weak triangulation of `subPoly P l`. -/
theorem earClipList_spec :
    ∀ (m : ℕ) (l : List ℕ), l.length = m → Inv P l →
      ∃ T : List Polygon.Triangle,
        WeakTriangulates (subPoly P l) T ∧ earClipList P l = T.map (relabelList l) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro l hlm hI
  obtain ⟨hnd, hlt, h3, hQ⟩ := hI
  by_cases hle : l.length ≤ 3
  · refine ⟨[(0, 1, 2)], weakTriangulates_triangle _ hQ (by rw [n_subPoly]; omega), ?_⟩
    rw [earClipList_of_le P l hle]
    rfl
  · have h3' : 3 < l.length := by omega
    obtain ⟨p, hp, hplt, he⟩ := findEar_isSome P l hQ h3'
    have hI' : Inv P (clipList l p) :=
      inv_clipList P l ⟨hnd, hlt, h3, hQ⟩ h3' hplt (findEar_some P l hp).2.1
    have hlen := length_clipList l p (by omega)
    obtain ⟨T', hT', hE'⟩ := ih (clipList l p).length (by omega) (clipList l p) rfl hI'
    refine ⟨earTriangle (subPoly P l) p :: T'.map (clipRelabel l.length p),
      weakTriangulates_clipList P l p h3 hplt hQ he hT', ?_⟩
    rw [earClipList_of_step P l h3' ((earClipStep_eq_some_iff P l).2 ⟨p, hp, rfl, rfl⟩), hE',
      List.map_cons, List.map_map, relabelList_earTriangle]
    congr 1
    apply List.map_congr_left
    intro t ht
    obtain ⟨h1, h2, h3'', -⟩ := hT'.1 t ht
    rw [n_subPoly, hlen] at h1 h2 h3''
    exact (relabelList_clipRelabel l p h3 ⟨h1, h2, h3''⟩).symm

/-- **Correctness of ear clipping**: for a simple polygon, `earClip P` weakly triangulates
`P`. -/
theorem earClip_weakTriangulates (hP : P.Simple) : WeakTriangulates P (earClip P) := by
  obtain ⟨T, hT, hE⟩ := earClipList_spec P _ (List.range P.n) rfl (inv_range P hP)
  rw [subPoly_range] at hT
  unfold earClip
  rw [hE]
  have : T.map (relabelList (List.range P.n)) = T := by
    conv_rhs => rw [← List.map_id T]
    apply List.map_congr_left
    intro t ht
    obtain ⟨h1, h2, h3, -⟩ := hT.1 t ht
    exact relabelList_range ⟨h1, h2, h3⟩
  rw [this]
  exact hT

/-- **Correctness of ear clipping**: for a simple polygon, `earClip P` triangulates `P`. -/
theorem earClip_triangulates (hP : P.Simple) : P.Triangulates (earClip P) :=
  triangulates_of_weak (earClip_weakTriangulates P hP)

/-- The ear-clipping triangulation has `n - 2` triangles. -/
theorem length_earClip (hP : P.Simple) : (earClip P).length = P.n - 2 := by
  have h := (earClip_weakTriangulates P hP).2.1
  omega

end

end Chazelle.EarClip
