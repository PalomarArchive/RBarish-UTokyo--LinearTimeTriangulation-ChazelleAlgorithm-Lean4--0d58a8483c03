module

public import Chazelle.Chain.Separation

/-!
# The double boundary as the boundary walk of the domain

Chazelle (p. 490) thickens the chain `C` into an infinitesimally thin simple polygon whose
boundary is the *double boundary* `∂C`.  In the box model (`docs/design-subchain-model.md`)
the domain is `dom C = box R \ (C ∪ slit)`, and the double boundary is (the chain part of) the
*boundary walk* of `dom C`: the closed vertex list

```
slitTop, (-R, R), (-R, -R), (R, -R), (R, R),   -- the box perimeter, counterclockwise from slitTop
slitTop, v_T, v_{T+1}, …, v_m,                  -- down the slit, one side of the chain
         v_{m-1}, …, v_0,                       -- around v_m, the other side
         v_1, …, v_T                            -- around v_0, back to the top vertex
(closing edge v_T → slitTop: up the slit)
```

where `T = C.topIdx` and `v_k = C.vertex k` (`boundaryWalk`, with the chain part `chainWalk`
and the box part `boxList`/`boxPoly`).  Every chain edge and the slit are traversed twice, once
in each direction.

Main results:

* `boundaryWalk_boundary : C.boundaryWalk.boundary = C.set ∪ C.slit ∪ boxPerimeter C.radius`;
* `crossSum_boundaryWalk : crossSum C.boundaryWalk z = crossSum C.boxPoly z` for **every** `z`
  (the doubled chain and the doubled slit cancel in `ZMod 2`, by `crossInd_comm`), hence
  `parity_boundaryWalk`;
* `crossSum_boxPoly` / `parity_boxPoly_iff`: the crossing sum of the box polygon is `1` exactly
  on the half-open square `[-R, R) × [-R, R)`, so off the perimeter its parity is `true`
  exactly in the open box;
* `dom_eq_walk_interior : C.dom = {z | z ∉ C.boundaryWalk.boundary ∧ parity C.boundaryWalk z}`
  — the double boundary (with the box perimeter and the doubled slit) is the boundary walk of
  the domain;
* **Lemma 2.1, parity form** (`chord_splits_walk`): every chord `c = [a, b]` of `C.chords` cuts
  the boundary walk (up to rotation `P ++ Q`) into two closed walks `Γ₁ = a, Q, b` and
  `Γ₂ = b, P, a` (closed by `c`) whose crossing sums add up to that of the boundary walk; every
  point of `dom C \ c` is odd for exactly one of them, and every other chord of `C.chords` has
  constant `Γ₁`- and `Γ₂`-parity on its part in the domain.

The combinatorial tool is the crossing sum `pathSum z L` and point set `pathSet L` of an open
polygonal path given by a vertex list `L`, with the gluing rule `pathSum_glue`
(`pathSum (l₁ ++ l₂.tail) = pathSum l₁ + pathSum l₂` when `l₁` ends where `l₂` starts), the
reversal rule `pathSum_reverse`, `crossSum ⟨a :: l⟩ = pathSum (a :: l ++ [a])`
(`crossSum_eq_pathSum`), rotation invariance (`crossSum_rotate`), and the subdivision rule
`crossInd_split : a ∈ [u, v] → crossInd z u a + crossInd z a v = crossInd z u v`.

**Not proved here (side-aware combinatorial Lemma 2.1).**  The parity form does not say on
which side of the cut a chord endpoint on the chain lies: a chain point is visited twice by the
walk, and the mod-2 parity of `Γ₁` cannot tell which of its two local sides is odd.  The
statement "no chord joins the two pieces `Q` and `P` of the double boundary" in terms of walk
positions needs an orientation refinement (the odd side of `Γ₁` along a strand is its left
side, i.e. integer winding numbers), which is not available in `Chazelle.Jordan`.
-/

namespace Chazelle.Chain

@[expose] public section

open Set
open Chazelle.Jordan

/-! ### Open polygonal paths -/

/-- The crossing sum (in `ZMod 2`) of the open polygonal path through the vertex list `L`: the
sum of `crossInd z a b` over consecutive pairs `a, b` of `L`. -/
noncomputable def pathSum (z : Point) : List Point → ZMod 2
  | [] => 0
  | [_] => 0
  | a :: b :: l => crossInd z a b + pathSum z (b :: l)

/-- The point set of the open polygonal path through the vertex list `L`: the union of the
segments joining consecutive vertices. -/
def pathSet : List Point → Set Point
  | [] => ∅
  | [_] => ∅
  | a :: b :: l => Chazelle.segment a b ∪ pathSet (b :: l)

@[simp] theorem pathSum_nil (z : Point) : pathSum z [] = 0 := rfl

@[simp] theorem pathSum_singleton (z a : Point) : pathSum z [a] = 0 := rfl

@[simp] theorem pathSum_cons_cons (z a b : Point) (l : List Point) :
    pathSum z (a :: b :: l) = crossInd z a b + pathSum z (b :: l) := rfl

@[simp] theorem pathSet_nil : pathSet [] = ∅ := rfl

@[simp] theorem pathSet_singleton (a : Point) : pathSet [a] = ∅ := rfl

@[simp] theorem pathSet_cons_cons (a b : Point) (l : List Point) :
    pathSet (a :: b :: l) = Chazelle.segment a b ∪ pathSet (b :: l) := rfl

/-- **Gluing** two paths at a common vertex adds their crossing sums. -/
theorem pathSum_glue (z : Point) {l₁ l₂ : List Point} (h : l₁.getLast? = l₂.head?) :
    pathSum z (l₁ ++ l₂.tail) = pathSum z l₁ + pathSum z l₂ := by
  induction l₁ with
  | nil =>
    cases l₂ with
    | nil => simp
    | cons b l₂ => simp at h
  | cons a l ih =>
    cases l with
    | nil =>
      cases l₂ with
      | nil => simp at h
      | cons b l₂ =>
        simp only [List.getLast?_singleton, List.head?_cons, Option.some.injEq] at h
        subst h
        simp
    | cons b l' =>
      have h' : (b :: l').getLast? = l₂.head? := by
        rw [← h, List.getLast?_cons_cons]
      rw [List.cons_append, List.cons_append, pathSum_cons_cons, ← List.cons_append, ih h',
        pathSum_cons_cons, add_assoc]

/-- **Gluing** two paths at a common vertex unites their point sets. -/
theorem pathSet_glue {l₁ l₂ : List Point} (h : l₁.getLast? = l₂.head?) :
    pathSet (l₁ ++ l₂.tail) = pathSet l₁ ∪ pathSet l₂ := by
  induction l₁ with
  | nil =>
    cases l₂ with
    | nil => simp
    | cons b l₂ => simp at h
  | cons a l ih =>
    cases l with
    | nil =>
      cases l₂ with
      | nil => simp at h
      | cons b l₂ =>
        simp only [List.getLast?_singleton, List.head?_cons, Option.some.injEq] at h
        subst h
        simp
    | cons b l' =>
      have h' : (b :: l').getLast? = l₂.head? := by
        rw [← h, List.getLast?_cons_cons]
      rw [List.cons_append, List.cons_append, pathSet_cons_cons, ← List.cons_append, ih h',
        pathSet_cons_cons, union_assoc]

/-- The last vertex of a glued path is the last vertex of the second piece. -/
theorem getLast?_glue {l₁ l₂ : List Point} (h : l₁.getLast? = l₂.head?) (h₂ : l₂ ≠ []) :
    (l₁ ++ l₂.tail).getLast? = l₂.getLast? := by
  cases l₂ with
  | nil => exact absurd rfl h₂
  | cons b l₂ =>
    cases l₂ with
    | nil => simpa using h
    | cons c l₂ =>
      rw [List.tail_cons, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
        List.getLast?_cons_cons]

/-- The crossing sum of a path does not depend on its direction. -/
theorem pathSum_reverse (z : Point) (l : List Point) : pathSum z l.reverse = pathSum z l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases l with
    | nil => rfl
    | cons b l' =>
      have hg : ((b :: l').reverse).getLast? = ([b, a] : List Point).head? := by
        simp [List.getLast?_reverse]
      have := pathSum_glue z hg
      simp only [List.tail_cons] at this
      rw [List.reverse_cons, this, ih, pathSum_cons_cons, pathSum_cons_cons, pathSum_singleton,
        add_zero, crossInd_comm, add_comm]

/-- The point set of a path does not depend on its direction. -/
theorem pathSet_reverse (l : List Point) : pathSet l.reverse = pathSet l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases l with
    | nil => rfl
    | cons b l' =>
      have hg : ((b :: l').reverse).getLast? = ([b, a] : List Point).head? := by
        simp [List.getLast?_reverse]
      have := pathSet_glue hg
      simp only [List.tail_cons] at this
      rw [List.reverse_cons, this, ih, pathSet_cons_cons, pathSet_cons_cons, pathSet_singleton,
        union_empty, segment_comm, union_comm]

/-! ### Index form, and closed walks as polygons -/

/-- Index form of the crossing sum of a path. -/
theorem pathSum_eq_sum (z : Point) (L : List Point) :
    pathSum z L = ∑ i ∈ Finset.range (L.length - 1),
      crossInd z (L.getD i (0, 0)) (L.getD (i + 1) (0, 0)) := by
  induction L with
  | nil => simp
  | cons a l ih =>
    cases l with
    | nil => simp
    | cons b l' =>
      rw [pathSum_cons_cons, ih]
      simp only [List.length_cons, Nat.add_sub_cancel]
      rw [Finset.sum_range_succ' _ l'.length]
      simp only [List.getD_cons_succ, List.getD_cons_zero]
      rw [add_comm]

/-- Index form of the point set of a path. -/
theorem mem_pathSet_iff {p : Point} (L : List Point) :
    p ∈ pathSet L ↔ ∃ i, i + 1 < L.length ∧
      p ∈ Chazelle.segment (L.getD i (0, 0)) (L.getD (i + 1) (0, 0)) := by
  induction L with
  | nil => simp
  | cons a l ih =>
    cases l with
    | nil => simp
    | cons b l' =>
      rw [pathSet_cons_cons, mem_union, ih]
      constructor
      · rintro (h | ⟨i, hi, h⟩)
        · exact ⟨0, by simp, by simpa using h⟩
        · exact ⟨i + 1, by simp only [List.length_cons] at hi ⊢; omega, by simpa using h⟩
      · rintro ⟨i, hi, h⟩
        cases i with
        | zero => left; simpa using h
        | succ i =>
          right
          exact ⟨i, by simp only [List.length_cons] at hi ⊢; omega, by simpa using h⟩

theorem getD_append_singleton_of_lt {l : List Point} {a : Point} {i : ℕ} (hi : i < l.length) :
    (l ++ [a]).getD i (0, 0) = l.getD i (0, 0) := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hi, ← List.getD_eq_getElem?_getD]

theorem getD_append_singleton_length (l : List Point) (a : Point) :
    (l ++ [a]).getD l.length (0, 0) = a := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right le_rfl]
  simp

/-- The vertices of the polygon `⟨a :: l⟩` are read off the closed list `a :: l ++ [a]`. -/
theorem vtx_cons_eq_getD (a : Point) (l : List Point) {i : ℕ} (hi : i < l.length + 1) :
    (⟨a :: l⟩ : Polygon).vtx i = ((a :: l) ++ [a]).getD i (0, 0) := by
  rw [getD_append_singleton_of_lt (by simpa using hi)]
  rfl

theorem vtx_cons_succ_eq_getD (a : Point) (l : List Point) {i : ℕ} (hi : i < l.length + 1) :
    (⟨a :: l⟩ : Polygon).vtx ((i + 1) % (⟨a :: l⟩ : Polygon).n) =
      ((a :: l) ++ [a]).getD (i + 1) (0, 0) := by
  have hn : (⟨a :: l⟩ : Polygon).n = l.length + 1 := rfl
  rw [hn]
  rcases Nat.lt_or_ge (i + 1) (l.length + 1) with h | h
  · rw [Nat.mod_eq_of_lt h, vtx_cons_eq_getD a l h]
  · have hi' : i + 1 = l.length + 1 := by omega
    rw [hi', Nat.mod_self]
    have := getD_append_singleton_length (a :: l) a
    simp only [List.length_cons] at this
    rw [this]
    rfl

/-- **The crossing sum of a polygon is the crossing sum of its closed vertex path.** -/
theorem crossSum_eq_pathSum (z a : Point) (l : List Point) :
    crossSum ⟨a :: l⟩ z = pathSum z ((a :: l) ++ [a]) := by
  rw [pathSum_eq_sum, crossSum]
  have hn : (⟨a :: l⟩ : Polygon).n = l.length + 1 := rfl
  have hlen : ((a :: l) ++ [a]).length - 1 = l.length + 1 := by simp
  rw [hlen, ← hn]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mem_range, hn] at hi
  rw [vtx_cons_eq_getD a l hi, vtx_cons_succ_eq_getD a l hi]

/-- **The boundary of a polygon is the point set of its closed vertex path.** -/
theorem boundary_eq_pathSet (a : Point) (l : List Point) :
    (⟨a :: l⟩ : Polygon).boundary = pathSet ((a :: l) ++ [a]) := by
  have hn : (⟨a :: l⟩ : Polygon).n = l.length + 1 := rfl
  ext p
  rw [mem_pathSet_iff]
  have hlen : ((a :: l) ++ [a]).length = l.length + 2 := by simp
  rw [hlen]
  constructor
  · rintro ⟨i, hi, hp⟩
    rw [hn] at hi
    refine ⟨i, by omega, ?_⟩
    unfold Polygon.edge at hp
    rwa [vtx_cons_eq_getD a l hi, vtx_cons_succ_eq_getD a l hi] at hp
  · rintro ⟨i, hi, hp⟩
    have hi' : i < l.length + 1 := by omega
    refine ⟨i, by rw [hn]; exact hi', ?_⟩
    unfold Polygon.edge
    rwa [vtx_cons_eq_getD a l hi', vtx_cons_succ_eq_getD a l hi']

/-! ### Chain vertex lists -/

variable (C : Chain)

/-- The chain vertices `v_a, v_{a+1}, …, v_b` as a list (empty if `b + 1 ≤ a`). -/
noncomputable def vList (a b : ℕ) : List Point := (List.range' a (b + 1 - a)).map C.vertex

theorem vList_self (a : ℕ) : C.vList a a = [C.vertex a] := by
  simp [vList]

theorem vList_of_lt {a b : ℕ} (h : a < b) : C.vList a b = C.vertex a :: C.vList (a + 1) b := by
  unfold vList
  have : b + 1 - a = (b + 1 - (a + 1)) + 1 := by omega
  rw [this, List.range'_succ, List.map_cons]

theorem vList_ne_nil {a b : ℕ} (h : a ≤ b) : C.vList a b ≠ [] := by
  unfold vList
  have : b + 1 - a = (b + 1 - (a + 1)) + 1 := by omega
  rw [this, List.range'_succ, List.map_cons]
  exact List.cons_ne_nil _ _

theorem vList_head? {a b : ℕ} (h : a ≤ b) : (C.vList a b).head? = some (C.vertex a) := by
  rcases h.lt_or_eq with h | rfl
  · rw [C.vList_of_lt h, List.head?_cons]
  · rw [C.vList_self, List.head?_cons]

theorem vList_getLast? {a b : ℕ} (h : a ≤ b) : (C.vList a b).getLast? = some (C.vertex b) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  induction d generalizing a with
  | zero => rw [Nat.add_zero, C.vList_self, List.getLast?_singleton]
  | succ d ih =>
    rw [C.vList_of_lt (by omega)]
    have h1 := ih (a := a + 1) (by omega)
    rw [show a + 1 + d = a + (d + 1) by omega] at h1
    obtain ⟨x, l, hxl⟩ := List.exists_cons_of_ne_nil (C.vList_ne_nil (a := a + 1) (b := a + (d + 1))
      (by omega))
    rw [hxl] at h1 ⊢
    rw [List.getLast?_cons_cons, h1]

/-- The point set of the path `v_a, …, v_b` is the union of the chain edges `a, …, b - 1`. -/
theorem pathSet_vList {a b : ℕ} (h : a ≤ b) :
    pathSet (C.vList a b) = {p | ∃ k, a ≤ k ∧ k < b ∧ p ∈ C.chainEdge k} := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  induction d generalizing a with
  | zero =>
    rw [Nat.add_zero, C.vList_self, pathSet_singleton]
    ext p
    simp only [mem_empty_iff_false, mem_ofPred_eq, false_iff, not_exists, not_and]
    intro k h1 h2
    omega
  | succ d ih =>
    have h1 := ih (a := a + 1) (by omega)
    rw [show a + 1 + d = a + (d + 1) by omega] at h1
    rw [C.vList_of_lt (by omega)]
    obtain ⟨x, l, hxl⟩ := List.exists_cons_of_ne_nil (C.vList_ne_nil (a := a + 1) (b := a + (d + 1))
      (by omega))
    have hx : x = C.vertex (a + 1) := by
      have := C.vList_head? (a := a + 1) (b := a + (d + 1)) (by omega)
      rw [hxl, List.head?_cons, Option.some.injEq] at this
      exact this
    rw [hxl, pathSet_cons_cons, ← hxl, h1, hx, ← C.chainEdge_eq]
    ext p
    simp only [mem_union, mem_ofPred_eq]
    constructor
    · rintro (hp | ⟨k, hk1, hk2, hp⟩)
      · exact ⟨a, le_rfl, by omega, hp⟩
      · exact ⟨k, by omega, hk2, hp⟩
    · rintro ⟨k, hk1, hk2, hp⟩
      rcases hk1.lt_or_eq with hk1 | rfl
      · exact Or.inr ⟨k, hk1, hk2, hp⟩
      · exact Or.inl hp

/-! ### The doubled chain -/

/-- The closed walk around the double boundary of the chain, starting and ending at the top
vertex `v_T` (`T = C.topIdx`): `v_T, …, v_m, v_{m-1}, …, v_0, v_1, …, v_T`.  Every chain edge
is traversed twice, once in each direction. -/
noncomputable def chainWalk : List Point :=
  C.vList C.topIdx C.m ++ (C.vList C.topIdx C.m).reverse.tail ++
    (C.vList 0 C.topIdx).reverse.tail ++ (C.vList 0 C.topIdx).tail

theorem chainWalk_glue₁ :
    (C.vList C.topIdx C.m).getLast? = (C.vList C.topIdx C.m).reverse.head? := by
  rw [List.head?_reverse]

theorem chainWalk_glue₂ :
    (C.vList C.topIdx C.m ++ (C.vList C.topIdx C.m).reverse.tail).getLast? =
      (C.vList 0 C.topIdx).reverse.head? := by
  rw [getLast?_glue C.chainWalk_glue₁ (by simpa using C.vList_ne_nil C.topIdx_le),
    List.getLast?_reverse, List.head?_reverse, C.vList_head? C.topIdx_le,
    C.vList_getLast? (Nat.zero_le _)]

theorem chainWalk_glue₃ :
    (C.vList C.topIdx C.m ++ (C.vList C.topIdx C.m).reverse.tail ++
      (C.vList 0 C.topIdx).reverse.tail).getLast? = (C.vList 0 C.topIdx).head? := by
  rw [getLast?_glue C.chainWalk_glue₂ (by simpa using C.vList_ne_nil (Nat.zero_le C.topIdx)),
    List.getLast?_reverse]

theorem chainWalk_head? : C.chainWalk.head? = some C.top := by
  obtain ⟨x, l, hxl⟩ := List.exists_cons_of_ne_nil (C.vList_ne_nil C.topIdx_le)
  have hx := C.vList_head? C.topIdx_le
  rw [hxl, List.head?_cons] at hx
  unfold chainWalk
  rw [hxl]
  simp only [List.cons_append, List.head?_cons]
  exact hx

theorem chainWalk_getLast? : C.chainWalk.getLast? = some C.top := by
  unfold chainWalk
  rw [getLast?_glue C.chainWalk_glue₃ (C.vList_ne_nil (Nat.zero_le _)),
    C.vList_getLast? (Nat.zero_le _)]
  rfl

/-- **The doubled chain contributes nothing to the crossing sum**: each chain edge is traversed
once in each direction. -/
theorem pathSum_chainWalk (z : Point) : pathSum z C.chainWalk = 0 := by
  unfold chainWalk
  rw [pathSum_glue z C.chainWalk_glue₃, pathSum_glue z C.chainWalk_glue₂,
    pathSum_glue z C.chainWalk_glue₁, pathSum_reverse, pathSum_reverse, zmod_two_add_self,
    zero_add, add_comm, zmod_two_add_self]

/-- The point set of the doubled chain is the chain. -/
theorem pathSet_chainWalk : pathSet C.chainWalk = C.set := by
  unfold chainWalk
  rw [pathSet_glue C.chainWalk_glue₃, pathSet_glue C.chainWalk_glue₂,
    pathSet_glue C.chainWalk_glue₁, pathSet_reverse, pathSet_reverse, union_self, union_assoc,
    union_self, C.pathSet_vList C.topIdx_le, C.pathSet_vList (Nat.zero_le _)]
  ext p
  constructor
  · rintro (⟨k, -, hk, hp⟩ | ⟨k, -, hk, hp⟩)
    · exact ⟨k, hk, hp⟩
    · exact ⟨k, lt_of_lt_of_le hk C.topIdx_le, hp⟩
  · rintro ⟨k, hk, hp⟩
    rcases Nat.lt_or_ge k C.topIdx with h | h
    · exact Or.inr ⟨k, Nat.zero_le _, h, hp⟩
    · exact Or.inl ⟨k, h, hk, hp⟩

/-! ### Horizontal and vertical segments and edges -/

omit C in
/-- Membership in a horizontal segment traversed left to right. -/
theorem mem_segment_horizontal_iff {u v p : Point} (h : u.2 = v.2) (hle : u.1 ≤ v.1) :
    p ∈ Chazelle.segment u v ↔ p.2 = u.2 ∧ u.1 ≤ p.1 ∧ p.1 ≤ v.1 := by
  rw [Visibility.segment_horizontal_eq_hseg h, min_eq_left hle, max_eq_right hle]
  rfl

omit C in
/-- Membership in a vertical segment traversed bottom to top. -/
theorem mem_segment_vertical_iff {u v p : Point} (h : u.1 = v.1) (hle : u.2 ≤ v.2) :
    p ∈ Chazelle.segment u v ↔ p.1 = u.1 ∧ u.2 ≤ p.2 ∧ p.2 ≤ v.2 := by
  constructor
  · intro hp
    refine ⟨fst_eq_of_mem_segment_vertical h hp, ?_⟩
    obtain ⟨t, ht0, ht1, rfl⟩ := hp
    simp only
    constructor <;> nlinarith
  · rintro ⟨h1, h2, h3⟩
    exact mem_segment_of_vertical h h1 h2 h3

omit C in
/-- A horizontal edge crosses the upward ray from `z` iff it straddles the abscissa of `z` and
`z` is strictly below it. -/
theorem crosses_horizontal_iff {z u v : Point} (h : u.2 = v.2) :
    crosses z u v ↔ straddles z u v ∧ z.2 < u.2 := by
  unfold crosses straddles
  rw [← h]
  simp only [sub_self, zero_mul]
  constructor
  · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
    · refine ⟨Or.inl ⟨h1, h2⟩, ?_⟩
      by_contra hc
      push Not at hc
      nlinarith
    · refine ⟨Or.inr ⟨h1, h2⟩, ?_⟩
      by_contra hc
      push Not at hc
      nlinarith
  · rintro ⟨⟨h1, h2⟩ | ⟨h1, h2⟩, h3⟩
    · exact Or.inl ⟨h1, h2, by nlinarith⟩
    · exact Or.inr ⟨h1, h2, by nlinarith⟩

omit C in
theorem crossInd_eq_ite {z u v : Point} {P : Prop} [Decidable P] (h : crosses z u v ↔ P) :
    crossInd z u v = if P then 1 else 0 := by
  unfold crossInd
  by_cases hP : P
  · rw [ite_eq_left (h.2 hP), ite_eq_left hP]
  · rw [ite_eq_right (fun hc => hP (h.1 hc)), ite_eq_right hP]

/-! ### The box polygon -/

omit C in
/-- The perimeter of the square `box r`. -/
def boxPerimeter (r : ℝ) : Set Point := {p | |p.1| ≤ r ∧ |p.2| ≤ r ∧ (|p.1| = r ∨ |p.2| = r)}

/-- The vertex list of the box polygon: the top end of the slit, then the corners
`(-R, R), (-R, -R), (R, -R), (R, R)` (counterclockwise). -/
noncomputable def boxList : List Point :=
  [C.slitTop, (-C.radius, C.radius), (-C.radius, -C.radius), (C.radius, -C.radius),
    (C.radius, C.radius)]

/-- The box polygon: the perimeter of `box C.radius`, with the top end of the slit as an extra
vertex on its top side. -/
noncomputable def boxPoly : Polygon := ⟨C.boxList⟩

theorem abs_top_fst_lt_radius : |C.top.1| < C.radius :=
  lt_of_le_of_lt C.abs_top_fst_le C.coordBound_lt_radius

omit C in
/-- The vertex list of the square of half-side `R` with an extra vertex `(t, R)` on its top
side: `(t, R), (-R, R), (-R, -R), (R, -R), (R, R)`. -/
def squareList (t R : ℝ) : List Point := [(t, R), (-R, R), (-R, -R), (R, -R), (R, R)]

theorem boxList_eq : C.boxList = squareList C.top.1 C.radius := rfl

omit C in
/-- The boundary of the square polygon is the perimeter of the square. -/
theorem boundary_squareList {t R : ℝ} (ht1 : -R < t) (ht2 : t < R) :
    (⟨squareList t R⟩ : Polygon).boundary = boxPerimeter R := by
  have hR : 0 < R := by linarith
  rw [squareList, boundary_eq_pathSet]
  simp only [List.cons_append, List.nil_append, pathSet_cons_cons, pathSet_singleton,
    union_empty]
  rw [segment_comm (t, R) (-R, R), segment_comm (-R, R) (-R, -R), segment_comm (R, R) (t, R)]
  ext p
  have hA := mem_segment_horizontal_iff (u := (-R, R)) (v := (t, R)) (p := p) rfl
    (by simp only; linarith)
  have hB := mem_segment_vertical_iff (u := (-R, -R)) (v := (-R, R)) (p := p) rfl
    (by simp only; linarith)
  have hC := mem_segment_horizontal_iff (u := (-R, -R)) (v := (R, -R)) (p := p) rfl
    (by simp only; linarith)
  have hD := mem_segment_vertical_iff (u := (R, -R)) (v := (R, R)) (p := p) rfl
    (by simp only; linarith)
  have hE := mem_segment_horizontal_iff (u := (t, R)) (v := (R, R)) (p := p) rfl
    (by simp only; linarith)
  simp only [mem_union]
  rw [hA, hB, hC, hD, hE]
  simp only
  unfold boxPerimeter
  rw [mem_ofPred_eq, abs_le, abs_le, abs_eq hR.le, abs_eq hR.le]
  constructor
  · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
    · exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, Or.inr (Or.inl h1)⟩
    · exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, Or.inl (Or.inr h1)⟩
    · exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, Or.inr (Or.inr h1)⟩
    · exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, Or.inl (Or.inl h1)⟩
    · exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, Or.inr (Or.inl h1)⟩
  · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩, (h5 | h5) | (h5 | h5)⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h5, h3, h4⟩)))
    · exact Or.inr (Or.inl ⟨h5, h3, h4⟩)
    · rcases le_total p.1 t with h6 | h6
      · exact Or.inl ⟨h5, h1, h6⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h5, h6, h2⟩)))
    · exact Or.inr (Or.inr (Or.inl ⟨h5, h1, h2⟩))

omit C in
/-- The crossing sum of the square polygon: `1` exactly on the half-open square
`[-R, R) × [-R, R)`. -/
theorem crossSum_squareList {t R : ℝ} (ht1 : -R < t) (ht2 : t < R) (z : Point) :
    crossSum ⟨squareList t R⟩ z =
      if (-R ≤ z.1 ∧ z.1 < R ∧ -R ≤ z.2 ∧ z.2 < R) then 1 else 0 := by
  rw [squareList, crossSum_eq_pathSum]
  simp only [List.cons_append, List.nil_append, pathSum_cons_cons, pathSum_singleton, add_zero]
  have h1 : crossInd z (-R, R) (-R, -R) = 0 := crossInd_of_not_crosses (not_crosses_of_eq rfl)
  have h3 : crossInd z (R, -R) (R, R) = 0 := crossInd_of_not_crosses (not_crosses_of_eq rfl)
  have h0 : crossInd z (t, R) (-R, R) = if (-R ≤ z.1 ∧ z.1 < t ∧ z.2 < R) then 1 else 0 := by
    apply crossInd_eq_ite
    rw [crosses_horizontal_iff (u := (t, R)) (v := (-R, R)) rfl]
    unfold straddles
    simp only
    constructor
    · rintro ⟨⟨h4, h5⟩ | ⟨h4, h5⟩, h6⟩
      · exact absurd (h4.trans_lt h5) (by linarith)
      · exact ⟨h4, h5, h6⟩
    · rintro ⟨h4, h5, h6⟩
      exact ⟨Or.inr ⟨h4, h5⟩, h6⟩
  have h2 : crossInd z (-R, -R) (R, -R) = if (-R ≤ z.1 ∧ z.1 < R ∧ z.2 < -R) then 1 else 0 := by
    apply crossInd_eq_ite
    rw [crosses_horizontal_iff (u := (-R, -R)) (v := (R, -R)) rfl]
    unfold straddles
    simp only
    constructor
    · rintro ⟨⟨h4, h5⟩ | ⟨h4, h5⟩, h6⟩
      · exact ⟨h4, h5, h6⟩
      · exact absurd (h4.trans_lt h5) (by linarith)
    · rintro ⟨h4, h5, h6⟩
      exact ⟨Or.inl ⟨h4, h5⟩, h6⟩
  have h4 : crossInd z (R, R) (t, R) = if (t ≤ z.1 ∧ z.1 < R ∧ z.2 < R) then 1 else 0 := by
    apply crossInd_eq_ite
    rw [crosses_horizontal_iff (u := (R, R)) (v := (t, R)) rfl]
    unfold straddles
    simp only
    constructor
    · rintro ⟨⟨h4, h5⟩ | ⟨h4, h5⟩, h6⟩
      · exact absurd (h4.trans_lt h5) (by linarith)
      · exact ⟨h4, h5, h6⟩
    · rintro ⟨h4, h5, h6⟩
      exact ⟨Or.inr ⟨h4, h5⟩, h6⟩
  rw [h0, h1, h2, h3, h4]
  rcases lt_or_ge z.1 (-R) with ha | ha
  · have : ¬ (-R ≤ z.1) := not_le.2 ha
    have : ¬ (t ≤ z.1) := not_le.2 (by linarith)
    simp [*]
  rcases lt_or_ge z.1 R with hb | hb
  · rcases lt_or_ge z.2 (-R) with hc | hc
    · have hc' : z.2 < R := by linarith
      have : ¬ (-R ≤ z.2) := not_le.2 hc
      rcases lt_or_ge z.1 t with hd | hd
      · have : ¬ (t ≤ z.1) := not_le.2 hd
        simp only [*, and_true, and_false, ↓reduceIte]
        decide
      · have : ¬ (z.1 < t) := not_lt.2 hd
        simp only [*, and_true, and_false, ↓reduceIte]
        decide
    rcases lt_or_ge z.2 R with he | he
    · have : ¬ (z.2 < -R) := not_lt.2 hc
      rcases lt_or_ge z.1 t with hd | hd
      · have : ¬ (t ≤ z.1) := not_le.2 hd
        simp only [*, and_true, and_false, ↓reduceIte]
        decide
      · have : ¬ (z.1 < t) := not_lt.2 hd
        simp only [*, and_true, and_false, ↓reduceIte]
        decide
    · have : ¬ (z.2 < R) := not_lt.2 he
      have : ¬ (z.2 < -R) := not_lt.2 (by linarith)
      simp [*]
  · have : ¬ (z.1 < R) := not_lt.2 hb
    have : ¬ (z.1 < t) := not_lt.2 (by linarith)
    simp [*]

/-- The boundary of the box polygon is the perimeter of the box. -/
theorem boxPoly_boundary : C.boxPoly.boundary = boxPerimeter C.radius := by
  obtain ⟨ht1, ht2⟩ := abs_lt.1 C.abs_top_fst_lt_radius
  rw [boxPoly, boxList_eq, boundary_squareList ht1 ht2]

/-- The crossing sum of the box polygon: `1` exactly on the half-open square
`[-R, R) × [-R, R)`. -/
theorem crossSum_boxPoly (z : Point) :
    crossSum C.boxPoly z = if (-C.radius ≤ z.1 ∧ z.1 < C.radius ∧ -C.radius ≤ z.2 ∧
      z.2 < C.radius) then 1 else 0 := by
  obtain ⟨ht1, ht2⟩ := abs_lt.1 C.abs_top_fst_lt_radius
  rw [boxPoly, boxList_eq, crossSum_squareList ht1 ht2]

/-- **Parity of the box polygon**: off the perimeter, the parity is `true` exactly in the open
box. -/
theorem parity_boxPoly_iff {z : Point} (hz : z ∉ boxPerimeter C.radius) :
    parity C.boxPoly z = true ↔ z ∈ box C.radius := by
  rw [parity_eq_true_iff, crossSum_boxPoly, mem_box_iff]
  have hR := C.radius_pos
  unfold boxPerimeter at hz
  rw [mem_ofPred_eq] at hz
  constructor
  · intro h
    by_cases hc : (-C.radius ≤ z.1 ∧ z.1 < C.radius ∧ -C.radius ≤ z.2 ∧ z.2 < C.radius)
    · obtain ⟨h1, h2, h3, h4⟩ := hc
      rw [abs_lt, abs_lt]
      refine ⟨⟨lt_of_le_of_ne h1 ?_, h2⟩, ⟨lt_of_le_of_ne h3 ?_, h4⟩⟩
      · intro heq
        apply hz
        refine ⟨abs_le.2 ⟨h1, h2.le⟩, abs_le.2 ⟨h3, h4.le⟩, Or.inl ?_⟩
        rw [← heq, abs_neg, abs_of_pos hR]
      · intro heq
        apply hz
        refine ⟨abs_le.2 ⟨h1, h2.le⟩, abs_le.2 ⟨h3, h4.le⟩, Or.inr ?_⟩
        rw [← heq, abs_neg, abs_of_pos hR]
    · rw [ite_eq_right hc] at h
      exact absurd h (by decide)
  · rintro ⟨h1, h2⟩
    obtain ⟨h1, h1'⟩ := abs_lt.1 h1
    obtain ⟨h2, h2'⟩ := abs_lt.1 h2
    rw [ite_eq_left ⟨h1.le, h1', h2.le, h2'⟩]

/-! ### The boundary walk of the domain -/

omit C in
/-- A path with a new first vertex `a` and a new last vertex `b`. -/
theorem pathSum_cons_append_singleton (z a b : Point) {L : List Point} {h t : Point}
    (hh : L.head? = some h) (ht : L.getLast? = some t) :
    pathSum z (a :: (L ++ [b])) = crossInd z a h + pathSum z L + crossInd z t b := by
  obtain ⟨w, rfl⟩ := List.head?_eq_some_iff.1 hh
  have hg : (h :: w).getLast? = ([t, b] : List Point).head? := by rw [ht]; rfl
  have := pathSum_glue z hg
  simp only [List.tail_cons] at this
  rw [List.cons_append, pathSum_cons_cons, ← List.cons_append, this, pathSum_cons_cons,
    pathSum_singleton, add_zero, add_assoc]

omit C in
/-- A path with a new first vertex `a` and a new last vertex `b` (point sets). -/
theorem pathSet_cons_append_singleton (a b : Point) {L : List Point} {h t : Point}
    (hh : L.head? = some h) (ht : L.getLast? = some t) :
    pathSet (a :: (L ++ [b])) = Chazelle.segment a h ∪ pathSet L ∪ Chazelle.segment t b := by
  obtain ⟨w, rfl⟩ := List.head?_eq_some_iff.1 hh
  have hg : (h :: w).getLast? = ([t, b] : List Point).head? := by rw [ht]; rfl
  have := pathSet_glue hg
  simp only [List.tail_cons] at this
  rw [List.cons_append, pathSet_cons_cons, ← List.cons_append, this, pathSet_cons_cons,
    pathSet_singleton, union_empty, union_assoc]

/-- **The boundary walk of `dom C`**: from the top end of the slit around the box perimeter back
to the top end of the slit, down the slit to the top vertex, around the double boundary of the
chain (`chainWalk`) back to the top vertex, and (closing edge) up the slit.  The chain part is
Chazelle's double boundary `∂C`; each chain edge and the slit are traversed twice, once in each
direction. -/
noncomputable def boundaryWalk : Polygon := ⟨C.boxList ++ C.slitTop :: C.chainWalk⟩

theorem boundaryWalk_eq :
    C.boundaryWalk = ⟨C.slitTop :: (C.boxList.tail ++ C.slitTop :: C.chainWalk)⟩ := rfl

theorem boundaryWalk_closed_eq :
    (C.slitTop :: (C.boxList.tail ++ C.slitTop :: C.chainWalk)) ++ [C.slitTop] =
      (C.boxList ++ [C.slitTop]) ++ (C.slitTop :: (C.chainWalk ++ [C.slitTop])).tail := by
  simp [boxList]

theorem boundaryWalk_glue :
    (C.boxList ++ [C.slitTop]).getLast? = (C.slitTop :: (C.chainWalk ++ [C.slitTop])).head? := by
  simp

/-- **The crossing sum of the boundary walk equals that of the box polygon, for every point**:
the doubled chain and the doubled slit contribute each edge twice (once per direction), and
`crossInd z u v = crossInd z v u`, so their contributions cancel in `ZMod 2`. -/
theorem crossSum_boundaryWalk (z : Point) :
    crossSum C.boundaryWalk z = crossSum C.boxPoly z := by
  rw [boundaryWalk_eq, crossSum_eq_pathSum, boundaryWalk_closed_eq, pathSum_glue z
    C.boundaryWalk_glue, pathSum_cons_append_singleton z _ _ C.chainWalk_head?
    C.chainWalk_getLast?, C.pathSum_chainWalk, add_zero,
    crossInd_comm (z := z) (u := C.top), zmod_two_add_self, add_zero, boxPoly, boxList,
    crossSum_eq_pathSum]

/-- **Parity of the boundary walk**: it is the parity of the box polygon, at every point. -/
theorem parity_boundaryWalk (z : Point) : parity C.boundaryWalk z = parity C.boxPoly z := by
  unfold parity
  rw [crossSum_boundaryWalk]

/-- **The boundary walk traces the chain, the slit and the box perimeter.** -/
theorem boundaryWalk_boundary :
    C.boundaryWalk.boundary = C.set ∪ C.slit ∪ boxPerimeter C.radius := by
  have hb : pathSet (C.boxList ++ [C.slitTop]) = boxPerimeter C.radius := by
    rw [← C.boxPoly_boundary, boxPoly, boxList, boundary_eq_pathSet]
  rw [boundaryWalk_eq, boundary_eq_pathSet, boundaryWalk_closed_eq,
    pathSet_glue C.boundaryWalk_glue, pathSet_cons_append_singleton _ _ C.chainWalk_head?
    C.chainWalk_getLast?, C.pathSet_chainWalk, hb, segment_comm C.slitTop C.top]
  have hs : C.slit = Chazelle.segment C.top C.slitTop := rfl
  rw [← hs]
  ext p
  simp only [mem_union]
  tauto

theorem not_mem_boxPerimeter_of_mem_box {r : ℝ} {z : Point} (hz : z ∈ box r) :
    z ∉ boxPerimeter r := by
  rintro ⟨-, -, h | h⟩
  · exact absurd hz.1 (by rw [h]; exact lt_irrefl _)
  · exact absurd hz.2 (by rw [h]; exact lt_irrefl _)

/-- **The domain is the odd-parity side of its boundary walk**: `dom C` is exactly the set of
points off the boundary walk with odd crossing parity.  So the double boundary (together with
the box perimeter and the doubled slit) is the boundary walk of the domain. -/
theorem dom_eq_walk_interior :
    C.dom = {z | z ∉ C.boundaryWalk.boundary ∧ parity C.boundaryWalk z = true} := by
  ext z
  rw [mem_ofPred_eq, C.boundaryWalk_boundary, C.parity_boundaryWalk, mem_dom_iff]
  constructor
  · rintro ⟨hbox, hset, hslit⟩
    have hper := not_mem_boxPerimeter_of_mem_box hbox
    refine ⟨?_, (C.parity_boxPoly_iff hper).2 hbox⟩
    simp only [mem_union, not_or]
    exact ⟨⟨hset, hslit⟩, hper⟩
  · rintro ⟨hnot, hpar⟩
    simp only [mem_union, not_or] at hnot
    obtain ⟨⟨hset, hslit⟩, hper⟩ := hnot
    exact ⟨(C.parity_boxPoly_iff hper).1 hpar, hset, hslit⟩

/-- Points off the boundary walk and outside the domain have even parity. -/
theorem parity_boundaryWalk_eq_false {z : Point} (hz : z ∉ C.boundaryWalk.boundary)
    (hzd : z ∉ C.dom) : parity C.boundaryWalk z = false := by
  by_contra h
  rw [Bool.not_eq_false] at h
  exact hzd (C.dom_eq_walk_interior ▸ ⟨hz, h⟩)

/-! ### Splitting a closed walk at two points -/

omit C in
/-- Subdividing an edge at a point `a` of it does not change its crossing indicator
(left-to-right orientation). -/
theorem crossInd_split_of_lt {z u v a : Point} (huv : u.1 < v.1)
    (ha : a ∈ Chazelle.segment u v) : crossInd z u a + crossInd z a v = crossInd z u v := by
  obtain ⟨s, hs0, hs1, rfl⟩ := ha
  rcases hs0.lt_or_eq with hs0 | rfl
  · rcases hs1.lt_or_eq with hs1 | rfl
    · set a : Point := (u.1 + s * (v.1 - u.1), u.2 + s * (v.2 - u.2)) with ha_def
      have hd : 0 < v.1 - u.1 := sub_pos.2 huv
      have hua : u.1 < a.1 := by simp only [ha_def]; nlinarith
      have hav : a.1 < v.1 := by simp only [ha_def]; nlinarith
      have hdet1 : det u a z = s * det u v z := by simp only [det, ha_def]; ring
      have hdet2 : det a v z = (1 - s) * det u v z := by simp only [det, ha_def]; ring
      have e1 := crosses_iff_det_of_lt (z := z) hua
      have e2 := crosses_iff_det_of_lt (z := z) hav
      have e3 := crosses_iff_det_of_lt (z := z) huv
      rw [hdet1] at e1
      rw [hdet2] at e2
      have hs' : 0 < 1 - s := by linarith
      by_cases hdz : det u v z < 0
      · have hd1 : s * det u v z < 0 := mul_neg_of_pos_of_neg hs0 hdz
        have hd2 : (1 - s) * det u v z < 0 := mul_neg_of_pos_of_neg hs' hdz
        rcases lt_or_ge z.1 u.1 with h1 | h1
        · rw [crossInd_of_not_crosses (fun h => by rw [e1] at h; linarith [h.1]),
            crossInd_of_not_crosses (fun h => by rw [e2] at h; linarith [h.1]),
            crossInd_of_not_crosses (fun h => by rw [e3] at h; linarith [h.1]), add_zero]
        rcases lt_or_ge z.1 a.1 with h2 | h2
        · rw [crossInd_of_crosses (e1.2 ⟨h1, h2, hd1⟩),
            crossInd_of_not_crosses (fun h => by rw [e2] at h; linarith [h.1]),
            crossInd_of_crosses (e3.2 ⟨h1, h2.trans hav, hdz⟩), add_zero]
        rcases lt_or_ge z.1 v.1 with h3 | h3
        · rw [crossInd_of_not_crosses (fun h => by rw [e1] at h; linarith [h.2.1]),
            crossInd_of_crosses (e2.2 ⟨h2, h3, hd2⟩),
            crossInd_of_crosses (e3.2 ⟨h1, h3, hdz⟩), zero_add]
        · rw [crossInd_of_not_crosses (fun h => by rw [e1] at h; linarith [h.2.1]),
            crossInd_of_not_crosses (fun h => by rw [e2] at h; linarith [h.2.1]),
            crossInd_of_not_crosses (fun h => by rw [e3] at h; linarith [h.2.1]), add_zero]
      · push Not at hdz
        rw [crossInd_of_not_crosses (fun h => by rw [e1] at h; nlinarith [h.2.2]),
          crossInd_of_not_crosses (fun h => by rw [e2] at h; nlinarith [h.2.2]),
          crossInd_of_not_crosses (fun h => by rw [e3] at h; linarith [h.2.2]), add_zero]
    · have hv : ((u.1 + 1 * (v.1 - u.1), u.2 + 1 * (v.2 - u.2)) : Point) = v := by
        ext <;> simp
      rw [hv, crossInd_of_not_crosses (not_crosses_of_eq rfl), add_zero]
  · have hu : ((u.1 + 0 * (v.1 - u.1), u.2 + 0 * (v.2 - u.2)) : Point) = u := by
      ext <;> simp
    rw [hu, crossInd_of_not_crosses (not_crosses_of_eq rfl), zero_add]

omit C in
/-- **Subdividing an edge** at a point `a` of it does not change the crossing indicator:
`crossInd z u a + crossInd z a v = crossInd z u v` for every `z`. -/
theorem crossInd_split {z u v a : Point} (ha : a ∈ Chazelle.segment u v) :
    crossInd z u a + crossInd z a v = crossInd z u v := by
  rcases lt_trichotomy u.1 v.1 with h | h | h
  · exact crossInd_split_of_lt h ha
  · have ha1 : a.1 = u.1 := fst_eq_of_mem_segment_vertical h ha
    rw [crossInd_of_not_crosses (not_crosses_of_eq ha1.symm),
      crossInd_of_not_crosses (not_crosses_of_eq (ha1.trans h)),
      crossInd_of_not_crosses (not_crosses_of_eq h), add_zero]
  · have := crossInd_split_of_lt (z := z) h (segment_comm u v ▸ ha)
    calc crossInd z u a + crossInd z a v = crossInd z v a + crossInd z a u := by
          rw [crossInd_comm (z := z) (u := u) (v := a), crossInd_comm (z := z) (u := a) (v := v),
            add_comm]
      _ = crossInd z v u := this
      _ = crossInd z u v := crossInd_comm

omit C in
/-- A sub-segment of a segment. -/
theorem segment_subset_segment {u v a b : Point} (ha : a ∈ Chazelle.segment u v)
    (hb : b ∈ Chazelle.segment u v) : Chazelle.segment a b ⊆ Chazelle.segment u v := by
  have hconv : Convex ℝ (Chazelle.segment u v) := by
    rw [Geometry.segment_eq]; exact convex_segment u v
  exact Geometry.segment_subset_of_convex hconv ha hb

omit C in
/-- Crossing sum of the closed walk `P ++ Q` as the sum over its pieces. -/
theorem crossSum_append (z : Point) {p₀ q₀ pr qs : Point} {P Q : List Point}
    (hP : P.head? = some p₀) (hP' : P.getLast? = some pr) (hQ : Q.head? = some q₀)
    (hQ' : Q.getLast? = some qs) :
    crossSum ⟨P ++ Q⟩ z = pathSum z P + crossInd z pr q₀ + pathSum z Q + crossInd z qs p₀ := by
  obtain ⟨P', rfl⟩ := List.head?_eq_some_iff.1 hP
  have e : (p₀ :: P' ++ Q) = p₀ :: (P' ++ Q) := rfl
  rw [e, crossSum_eq_pathSum]
  have hg : ((p₀ :: P') ++ [q₀]).getLast? = (Q ++ [p₀]).head? := by
    obtain ⟨Q', rfl⟩ := List.head?_eq_some_iff.1 hQ
    rw [List.getLast?_concat]
    rfl
  have e2 : (p₀ :: (P' ++ Q)) ++ [p₀] = ((p₀ :: P') ++ [q₀]) ++ (Q ++ [p₀]).tail := by
    obtain ⟨Q', rfl⟩ := List.head?_eq_some_iff.1 hQ
    simp
  rw [e2, pathSum_glue z hg]
  have g1 : (p₀ :: P').getLast? = ([pr, q₀] : List Point).head? := by rw [hP']; rfl
  have g2 : Q.getLast? = ([qs, p₀] : List Point).head? := by rw [hQ']; rfl
  have h1 := pathSum_glue z g1
  have h2 := pathSum_glue z g2
  simp only [List.tail_cons, pathSum_cons_cons, pathSum_singleton, add_zero] at h1 h2
  rw [h1, h2]
  ring

omit C in
/-- Point set of the closed walk `P ++ Q` as the union of its pieces. -/
theorem boundary_append {p₀ q₀ pr qs : Point} {P Q : List Point}
    (hP : P.head? = some p₀) (hP' : P.getLast? = some pr) (hQ : Q.head? = some q₀)
    (hQ' : Q.getLast? = some qs) :
    (⟨P ++ Q⟩ : Polygon).boundary = pathSet P ∪ Chazelle.segment pr q₀ ∪ pathSet Q ∪
      Chazelle.segment qs p₀ := by
  obtain ⟨P', rfl⟩ := List.head?_eq_some_iff.1 hP
  have e : (p₀ :: P' ++ Q) = p₀ :: (P' ++ Q) := rfl
  rw [e, boundary_eq_pathSet]
  have hg : ((p₀ :: P') ++ [q₀]).getLast? = (Q ++ [p₀]).head? := by
    obtain ⟨Q', rfl⟩ := List.head?_eq_some_iff.1 hQ
    rw [List.getLast?_concat]
    rfl
  have e2 : (p₀ :: (P' ++ Q)) ++ [p₀] = ((p₀ :: P') ++ [q₀]) ++ (Q ++ [p₀]).tail := by
    obtain ⟨Q', rfl⟩ := List.head?_eq_some_iff.1 hQ
    simp
  rw [e2, pathSet_glue hg]
  have g1 : (p₀ :: P').getLast? = ([pr, q₀] : List Point).head? := by rw [hP']; rfl
  have g2 : Q.getLast? = ([qs, p₀] : List Point).head? := by rw [hQ']; rfl
  have h1 := pathSet_glue g1
  have h2 := pathSet_glue g2
  simp only [List.tail_cons, pathSet_cons_cons, pathSet_singleton, union_empty] at h1 h2
  rw [h1, h2]
  simp only [union_assoc]

omit C in
/-- **Splitting a closed walk.**  Cut the closed walk `P ++ Q` at a point `a` of the edge
joining the last vertex `pr` of `P` to the first vertex `q₀` of `Q`, and at a point `b` of the
closing edge joining the last vertex `qs` of `Q` to the first vertex `p₀` of `P`, and close
each piece with the segment `[a, b]`: `Γ₁ = a, Q, b` and `Γ₂ = b, P, a`.  Then the crossing
sums add up: `crossSum Γ₁ + crossSum Γ₂ = crossSum (P ++ Q)` (the segment `[a, b]` is traversed
once in each direction). -/
theorem crossSum_split (z : Point) {p₀ q₀ pr qs a b : Point} {P Q : List Point}
    (hP : P.head? = some p₀) (hP' : P.getLast? = some pr) (hQ : Q.head? = some q₀)
    (hQ' : Q.getLast? = some qs) (ha : a ∈ Chazelle.segment pr q₀)
    (hb : b ∈ Chazelle.segment qs p₀) :
    crossSum ⟨a :: (Q ++ [b])⟩ z + crossSum ⟨b :: (P ++ [a])⟩ z = crossSum ⟨P ++ Q⟩ z := by
  rw [crossSum_append z hP hP' hQ hQ', crossSum_eq_pathSum, crossSum_eq_pathSum,
    List.cons_append, List.cons_append]
  have hQb : (Q ++ [b]).head? = some q₀ := by
    obtain ⟨Q', rfl⟩ := List.head?_eq_some_iff.1 hQ; simp
  have hPa : (P ++ [a]).head? = some p₀ := by
    obtain ⟨P', rfl⟩ := List.head?_eq_some_iff.1 hP; simp
  rw [pathSum_cons_append_singleton (t := b) z a a hQb List.getLast?_concat,
    pathSum_cons_append_singleton (t := a) z b b hPa List.getLast?_concat]
  have g1 : Q.getLast? = ([qs, b] : List Point).head? := by rw [hQ']; rfl
  have g2 : P.getLast? = ([pr, a] : List Point).head? := by rw [hP']; rfl
  have h1 := pathSum_glue z g1
  have h2 := pathSum_glue z g2
  simp only [List.tail_cons, pathSum_cons_cons, pathSum_singleton, add_zero] at h1 h2
  rw [h1, h2, ← crossInd_split (z := z) ha, ← crossInd_split (z := z) hb,
    crossInd_comm (u := b) (v := a)]
  have hx : crossInd z a b + crossInd z a b = 0 := zmod_two_add_self _
  linear_combination hx

omit C in
/-- The pieces of a split closed walk lie on the walk and the cutting segment. -/
theorem boundary_split_subset {p₀ q₀ pr qs a b : Point} {P Q : List Point}
    (hP : P.head? = some p₀) (hP' : P.getLast? = some pr) (hQ : Q.head? = some q₀)
    (hQ' : Q.getLast? = some qs) (ha : a ∈ Chazelle.segment pr q₀)
    (hb : b ∈ Chazelle.segment qs p₀) :
    (⟨a :: (Q ++ [b])⟩ : Polygon).boundary ⊆
        (⟨P ++ Q⟩ : Polygon).boundary ∪ Chazelle.segment a b ∧
      (⟨b :: (P ++ [a])⟩ : Polygon).boundary ⊆
        (⟨P ++ Q⟩ : Polygon).boundary ∪ Chazelle.segment a b := by
  rw [boundary_append hP hP' hQ hQ', boundary_eq_pathSet, boundary_eq_pathSet,
    List.cons_append, List.cons_append]
  have hQb : (Q ++ [b]).head? = some q₀ := by
    obtain ⟨Q', rfl⟩ := List.head?_eq_some_iff.1 hQ; simp
  have hPa : (P ++ [a]).head? = some p₀ := by
    obtain ⟨P', rfl⟩ := List.head?_eq_some_iff.1 hP; simp
  rw [pathSet_cons_append_singleton (t := b) a a hQb List.getLast?_concat,
    pathSet_cons_append_singleton (t := a) b b hPa List.getLast?_concat]
  have g1 : Q.getLast? = ([qs, b] : List Point).head? := by rw [hQ']; rfl
  have g2 : P.getLast? = ([pr, a] : List Point).head? := by rw [hP']; rfl
  have h1 := pathSet_glue g1
  have h2 := pathSet_glue g2
  simp only [List.tail_cons, pathSet_cons_cons, pathSet_singleton, union_empty] at h1 h2
  rw [h1, h2]
  have s1 : Chazelle.segment a q₀ ⊆ Chazelle.segment pr q₀ :=
    segment_subset_segment ha (right_mem_segment _ _)
  have s2 : Chazelle.segment qs b ⊆ Chazelle.segment qs p₀ :=
    segment_subset_segment (left_mem_segment _ _) hb
  have s3 : Chazelle.segment b p₀ ⊆ Chazelle.segment qs p₀ :=
    segment_subset_segment hb (right_mem_segment _ _)
  have s4 : Chazelle.segment pr a ⊆ Chazelle.segment pr q₀ :=
    segment_subset_segment (left_mem_segment _ _) ha
  have s5 : Chazelle.segment b a ⊆ Chazelle.segment a b := (segment_comm b a).subset
  constructor
  · intro x hx
    have t1 := @s1 x
    have t2 := @s2 x
    have t5 := @s5 x
    simp only [mem_union] at hx ⊢
    tauto
  · intro x hx
    have t3 := @s3 x
    have t4 := @s4 x
    simp only [mem_union] at hx ⊢
    tauto

omit C in
/-- **Rotation invariance** of the crossing sum of a closed walk. -/
theorem crossSum_rotate (z : Point) (X Y : List Point) :
    crossSum ⟨X ++ Y⟩ z = crossSum ⟨Y ++ X⟩ z := by
  by_cases hX : X = []
  · subst hX; rw [List.nil_append, List.append_nil]
  by_cases hY : Y = []
  · subst hY; rw [List.nil_append, List.append_nil]
  rw [crossSum_append z (List.head?_eq_some_head hX) (List.getLast?_eq_some_getLast hX)
      (List.head?_eq_some_head hY) (List.getLast?_eq_some_getLast hY),
    crossSum_append z (List.head?_eq_some_head hY) (List.getLast?_eq_some_getLast hY)
      (List.head?_eq_some_head hX) (List.getLast?_eq_some_getLast hX)]
  ring

omit C in
/-- **Rotation invariance** of the boundary of a closed walk. -/
theorem boundary_rotate (X Y : List Point) :
    (⟨X ++ Y⟩ : Polygon).boundary = (⟨Y ++ X⟩ : Polygon).boundary := by
  by_cases hX : X = []
  · subst hX; rw [List.nil_append, List.append_nil]
  by_cases hY : Y = []
  · subst hY; rw [List.nil_append, List.append_nil]
  rw [boundary_append (List.head?_eq_some_head hX) (List.getLast?_eq_some_getLast hX)
      (List.head?_eq_some_head hY) (List.getLast?_eq_some_getLast hY),
    boundary_append (List.head?_eq_some_head hY) (List.getLast?_eq_some_getLast hY)
      (List.head?_eq_some_head hX) (List.getLast?_eq_some_getLast hX)]
  ext p
  simp only [mem_union]
  tauto

omit C in
/-- Cutting a vertex list after positions `i < j`: a rotation `P ++ Q` of `L` where `Q` is the
stretch `L[i+1], …, L[j]` and `P` is `L[j+1], …, L[n-1], L[0], …, L[i]`. -/
theorem exists_split_lists (L : List Point) {i j : ℕ} (hij : i < j) (hj : j < L.length) :
    ∃ P Q : List Point, (∃ X Y : List Point, L = X ++ Y ∧ P ++ Q = Y ++ X) ∧
      P.head? = some ((⟨L⟩ : Polygon).vtx ((j + 1) % L.length)) ∧
      P.getLast? = some ((⟨L⟩ : Polygon).vtx i) ∧
      Q.head? = some ((⟨L⟩ : Polygon).vtx (i + 1)) ∧
      Q.getLast? = some ((⟨L⟩ : Polygon).vtx j) := by
  have hvtx : ∀ k (hk : k < L.length), (⟨L⟩ : Polygon).vtx k = L[k] := fun k hk => by
    show L.getD k (0, 0) = L[k]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
    rfl
  set L₁ := L.take (i + 1) with hL₁
  set Q := (L.drop (i + 1)).take (j - i) with hQ
  set L₃ := L.drop (j + 1) with hL₃
  have hL : L = (L₁ ++ Q) ++ L₃ := by
    rw [hL₁, hQ, hL₃, List.append_assoc]
    conv_lhs => rw [← List.take_append_drop (i + 1) L]
    congr 1
    conv_lhs => rw [← List.take_append_drop (j - i) (L.drop (i + 1))]
    rw [List.drop_drop]
    congr 2
    omega
  have hlen1 : L₁.length = i + 1 := by rw [hL₁, List.length_take]; omega
  have hlenQ : Q.length = j - i := by rw [hQ, List.length_take, List.length_drop]; omega
  have hL₁last : L₁.getLast? = some L[i] := by
    rw [List.getLast?_eq_getElem?, hlen1, Nat.add_sub_cancel, hL₁,
      List.getElem?_take_of_lt (Nat.lt_succ_self i), List.getElem?_eq_getElem]
  refine ⟨L₃ ++ L₁, Q, ⟨L₁ ++ Q, L₃, hL, List.append_assoc _ _ _⟩, ?_, ?_, ?_, ?_⟩
  · rw [List.head?_append]
    rcases Nat.lt_or_ge (j + 1) L.length with h | h
    · rw [Nat.mod_eq_of_lt h, hvtx _ h, List.head?_eq_getElem?, hL₃, List.getElem?_drop]
      simp only [Nat.add_zero, List.getElem?_eq_getElem h, Option.some_or]
    · have h' : j + 1 = L.length := by omega
      have hnil : L₃ = [] := List.drop_eq_nil_of_le (by omega)
      rw [hnil, h', Nat.mod_self, hvtx 0 (by omega), List.head?_nil, Option.none_or,
        List.head?_eq_getElem?, hL₁, List.getElem?_take_of_lt (Nat.succ_pos i),
        List.getElem?_eq_getElem]
  · rw [List.getLast?_append, hL₁last, hvtx i (by omega)]
    rfl
  · rw [hvtx (i + 1) (by omega), List.head?_eq_getElem?, hQ,
      List.getElem?_take_of_lt (by omega), List.getElem?_drop]
    simp only [Nat.add_zero, List.getElem?_eq_getElem (show i + 1 < L.length by omega)]
  · rw [hvtx j hj, List.getLast?_eq_getElem?, hlenQ, hQ,
      List.getElem?_take_of_lt (by omega), List.getElem?_drop]
    have e : i + 1 + (j - i - 1) = j := by omega
    simp only [e, List.getElem?_eq_getElem hj]

omit C in
/-- **Cutting a closed walk at two points on distinct edges.**  If `a` lies on edge `i` and `b`
on edge `j` of the polygon `W`, with `i < j`, then `W` is (up to rotation) `P ++ Q` with `a` on
the edge from the end of `P` to the start of `Q` and `b` on the edge from the end of `Q` to the
start of `P`; the two pieces closed by `[a, b]`, `Γ₁ = a, Q, b` and `Γ₂ = b, P, a`, have
crossing sums adding up to that of `W`, and boundaries on `W.boundary ∪ [a, b]`. -/
theorem exists_walk_split (W : Polygon) {a b : Point} {i j : ℕ} (hj : j < W.n)
    (hij : i < j) (ha : a ∈ W.edge i) (hb : b ∈ W.edge j) :
    ∃ P Q : List Point, (∃ X Y : List Point, W.vertices = X ++ Y ∧ P ++ Q = Y ++ X) ∧
      (∃ pr q₀, P.getLast? = some pr ∧ Q.head? = some q₀ ∧ a ∈ Chazelle.segment pr q₀) ∧
      (∃ qs p₀, Q.getLast? = some qs ∧ P.head? = some p₀ ∧ b ∈ Chazelle.segment qs p₀) ∧
      (∀ z, crossSum ⟨a :: (Q ++ [b])⟩ z + crossSum ⟨b :: (P ++ [a])⟩ z = crossSum W z) ∧
      (⟨a :: (Q ++ [b])⟩ : Polygon).boundary ⊆ W.boundary ∪ Chazelle.segment a b ∧
      (⟨b :: (P ++ [a])⟩ : Polygon).boundary ⊆ W.boundary ∪ Chazelle.segment a b := by
  obtain ⟨P, Q, ⟨X, Y, hXY, hPQ⟩, hP, hP', hQ, hQ'⟩ := exists_split_lists W.vertices hij hj
  have hW : W = ⟨W.vertices⟩ := rfl
  have hn : W.n = W.vertices.length := rfl
  have ha' : a ∈ Chazelle.segment (W.vtx i) (W.vtx (i + 1)) := by
    have := ha
    unfold Polygon.edge at this
    rwa [Nat.mod_eq_of_lt (show i + 1 < W.n by omega)] at this
  have hb' : b ∈ Chazelle.segment (W.vtx j) (W.vtx ((j + 1) % W.vertices.length)) := hb
  have hsum : ∀ z, crossSum ⟨P ++ Q⟩ z = crossSum W z := fun z => by
    rw [hPQ, crossSum_rotate, ← hXY]
  have hbd : (⟨P ++ Q⟩ : Polygon).boundary = W.boundary := by
    rw [hPQ, boundary_rotate, ← hXY]
  refine ⟨P, Q, ⟨X, Y, hXY, hPQ⟩, ⟨_, _, hP', hQ, ha'⟩, ⟨_, _, hQ', hP, hb'⟩, fun z => ?_, ?_⟩
  · rw [crossSum_split z hP hP' hQ hQ' ha' hb', hsum]
  · have := boundary_split_subset hP hP' hQ hQ' ha' hb'
    rw [hbd] at this
    exact this

/-! ### Lemma 2.1, parity form: a chord cuts the boundary walk into two closed walks -/

/-- The boundary walk lies outside the domain. -/
theorem boundaryWalk_boundary_subset_dom_compl : C.boundaryWalk.boundary ⊆ C.domᶜ := by
  rw [boundaryWalk_boundary]
  rintro p ((hp | hp) | hp) hd
  · exact C.not_mem_set_of_mem_dom hd hp
  · exact C.not_mem_slit_of_mem_dom hd hp
  · exact not_mem_boxPerimeter_of_mem_box hd.1 hp

/-- Points of the domain have odd crossing sum with respect to the boundary walk. -/
theorem crossSum_boundaryWalk_of_mem_dom {z : Point} (hz : z ∈ C.dom) :
    crossSum C.boundaryWalk z = 1 := by
  rw [C.dom_eq_walk_interior] at hz
  exact parity_eq_true_iff.1 hz.2

/-- A chain vertex lies on the boundary walk. -/
theorem vertex_mem_boundaryWalk {k : ℕ} (hk : k ≤ C.m) :
    C.vertex k ∈ C.boundaryWalk.boundary := by
  rw [boundaryWalk_boundary]
  exact Or.inl (Or.inl (C.vertex_mem_set hk))

/-- The far endpoint of a vertex chord lies on the boundary walk. -/
theorem chordEnd_mem_boundaryWalk {k : ℕ} (hk : k ≤ C.m) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (h : C.DirFree k σ) : C.chordEnd k σ ∈ C.boundaryWalk.boundary := by
  rw [boundaryWalk_boundary]
  rcases C.chordEnd_cases hk hσ h with h1 | h1
  · exact Or.inl (Or.inl h1)
  · right
    have hy : (C.chordEnd k σ).2 = (C.vertex k).2 := C.chordEnd_snd k σ
    have hyb : |(C.vertex k).2| ≤ coordBound C.P :=
      (C.abs_le_coordBound_of_mem_set (C.vertex_mem_set hk)).2
    have hx : |(C.chordEnd k σ).1| = C.radius := by
      rw [h1, abs_mul, abs_of_pos C.radius_pos]
      rcases hσ with rfl | rfl <;> simp
    refine ⟨hx.le, ?_, Or.inl hx⟩
    rw [hy]
    linarith [C.coordBound_lt_radius]

omit C in
/-- In `ZMod 2`, if `x + y = 1` then exactly one of `x`, `y` is `1`. -/
theorem zmod_two_decide_ne {x y : ZMod 2} (h : x + y = 1) :
    decide (x = 1) ≠ decide (y = 1) := by
  revert x y
  decide

/-- **Lemma 2.1 (parity form): a chord cuts the boundary walk into two closed walks.**
For every chord `c ∈ C.chords` there are endpoints `a, b` with `c = [a, b]` and a rotation
`P ++ Q` of the vertex list of the boundary walk, cut at `a` (on the edge from the end of `P`
to the start of `Q`) and at `b` (on the edge from the end of `Q` to the start of `P`), such that
the two pieces closed by `c`, `Γ₁ = a, Q, b` and `Γ₂ = b, P, a`, satisfy:

* their crossing sums add up to that of the boundary walk (the chord is traversed once in each
  direction);
* their boundaries lie on the boundary walk and `c`;
* **every point of `dom C` off `c` has odd parity for exactly one of `Γ₁`, `Γ₂`** — the chord
  splits the domain into the two sides bounded by `c` and the two pieces of the double
  boundary (Chazelle: "together with `C₁` and `C₂`, the chord `c` subdivides the plane into
  three polygonal regions");
* **every other chord lies on one side**: the parity of `Γ₁` (and of `Γ₂`) is constant on the
  part in the domain of every chord `d ≠ c` of `C.chords`. -/
theorem chord_splits_walk {c : Set Point} (hc : c ∈ C.chords) :
    ∃ a b : Point, ∃ P Q : List Point, c = Chazelle.segment a b ∧
      (∃ X Y : List Point, C.boundaryWalk.vertices = X ++ Y ∧ P ++ Q = Y ++ X) ∧
      (∃ pr q₀, P.getLast? = some pr ∧ Q.head? = some q₀ ∧ a ∈ Chazelle.segment pr q₀) ∧
      (∃ qs p₀, Q.getLast? = some qs ∧ P.head? = some p₀ ∧ b ∈ Chazelle.segment qs p₀) ∧
      (∀ z, crossSum ⟨a :: (Q ++ [b])⟩ z + crossSum ⟨b :: (P ++ [a])⟩ z =
        crossSum C.boundaryWalk z) ∧
      (⟨a :: (Q ++ [b])⟩ : Polygon).boundary ⊆ C.boundaryWalk.boundary ∪ c ∧
      (⟨b :: (P ++ [a])⟩ : Polygon).boundary ⊆ C.boundaryWalk.boundary ∪ c ∧
      (∀ z ∈ C.dom, z ∉ c →
        parity ⟨a :: (Q ++ [b])⟩ z ≠ parity ⟨b :: (P ++ [a])⟩ z) ∧
      (∀ d ∈ C.chords, d ≠ c → ∀ x ∈ d ∩ C.dom, ∀ y ∈ d ∩ C.dom,
        parity ⟨a :: (Q ++ [b])⟩ x = parity ⟨a :: (Q ++ [b])⟩ y ∧
        parity ⟨b :: (P ++ [a])⟩ x = parity ⟨b :: (P ++ [a])⟩ y) := by
  -- the split itself
  have hsplit : ∃ a b : Point, ∃ P Q : List Point, c = Chazelle.segment a b ∧
      (∃ X Y : List Point, C.boundaryWalk.vertices = X ++ Y ∧ P ++ Q = Y ++ X) ∧
      (∃ pr q₀, P.getLast? = some pr ∧ Q.head? = some q₀ ∧ a ∈ Chazelle.segment pr q₀) ∧
      (∃ qs p₀, Q.getLast? = some qs ∧ P.head? = some p₀ ∧ b ∈ Chazelle.segment qs p₀) ∧
      (∀ z, crossSum ⟨a :: (Q ++ [b])⟩ z + crossSum ⟨b :: (P ++ [a])⟩ z =
        crossSum C.boundaryWalk z) ∧
      (⟨a :: (Q ++ [b])⟩ : Polygon).boundary ⊆ C.boundaryWalk.boundary ∪ c ∧
      (⟨b :: (P ++ [a])⟩ : Polygon).boundary ⊆ C.boundaryWalk.boundary ∪ c := by
    have hc' := hc
    obtain ⟨k, σ, hk, hσ, h, rfl⟩ := hc'
    obtain ⟨i, hi, hai⟩ := C.vertex_mem_boundaryWalk hk
    obtain ⟨j, hj, hbj⟩ := C.chordEnd_mem_boundaryWalk hk hσ h
    have hne : i ≠ j := by
      rintro rfl
      obtain ⟨z, hz⟩ := (C.chord_inter_dom_nonempty_isPreconnected hc).1
      have hsub : C.chordSet k σ ⊆ C.boundaryWalk.edge i := segment_subset_segment hai hbj
      exact C.boundaryWalk_boundary_subset_dom_compl ⟨i, hi, hsub hz.1⟩ hz.2
    rcases lt_or_gt_of_ne hne with hij | hij
    · obtain ⟨P, Q, hXY, hpq, hqp, hsum, h1, h2⟩ :=
        exists_walk_split C.boundaryWalk hj hij hai hbj
      exact ⟨_, _, P, Q, rfl, hXY, hpq, hqp, hsum, h1, h2⟩
    · obtain ⟨P, Q, hXY, hpq, hqp, hsum, h1, h2⟩ :=
        exists_walk_split C.boundaryWalk hi hij hbj hai
      have hcs : C.chordSet k σ = Chazelle.segment (C.chordEnd k σ) (C.vertex k) :=
        segment_comm _ _
      rw [hcs]
      exact ⟨_, _, P, Q, rfl, hXY, hpq, hqp, hsum, h1, h2⟩
  obtain ⟨a, b, P, Q, hcab, hXY, hpq, hqp, hsum, h1, h2⟩ := hsplit
  refine ⟨a, b, P, Q, hcab, hXY, hpq, hqp, hsum, h1, h2, ?_, ?_⟩
  · intro z hz _
    have h := hsum z
    rw [C.crossSum_boundaryWalk_of_mem_dom hz] at h
    exact zmod_two_decide_ne h
  · intro d hd hdc x hx y hy
    obtain ⟨_, hpre⟩ := C.chord_inter_dom_nonempty_isPreconnected hd
    have hoff : ∀ Γ : Polygon, Γ.boundary ⊆ C.boundaryWalk.boundary ∪ c →
        d ∩ C.dom ⊆ Γ.boundaryᶜ := by
      intro Γ hΓ p hp hpΓ
      rcases hΓ hpΓ with hpW | hpc
      · exact C.boundaryWalk_boundary_subset_dom_compl hpW hp.2
      · exact C.chords_inter_subset_dom_compl hd hc hdc ⟨hp.1, hpc⟩ hp.2
    exact ⟨parity_eq_of_isPreconnected _ hpre (hoff _ h1) hx hy,
      parity_eq_of_isPreconnected _ hpre (hoff _ h2) hx hy⟩

end

end Chazelle.Chain
