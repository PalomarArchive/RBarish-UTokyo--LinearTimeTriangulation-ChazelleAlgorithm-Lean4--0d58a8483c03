module

public import Chazelle.Separator.Perm
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic.Linarith

/-!
# Combinatorial maps (planar separators, part 1)

A *combinatorial map* is a finite set of darts `D` with

* an involution `opp` without fixed points (the two darts of an edge),
* a permutation `rot` (the cyclic order of the darts around their vertex),

with *vertices* the cycles of `rot`, *edges* the cycles of `opp`, and *faces* the cycles of the
face permutation `fperm = rot * opp`, i.e. `fperm d = rot (opp d)`.  The face walk through `d`
goes along `d` to the head of `d` and continues with the next dart around that vertex.

To keep the vertex and face bookkeeping explicit, the structure `CombMap V F D` carries labels
`vert : D → V` and `face : D → F` whose fibres are exactly the `rot`- and `fperm`-cycles
(and which are onto).  Thus the numbers of vertices and faces are `Fintype.card V` and
`Fintype.card F`, and the number of edges is `Fintype.card D / 2`.

Main definitions and facts:

* `CombMap`, `fperm`, `head`, `numE`, `euler` (`χ = V - E + F`), `Connected`,
  `Planar := Connected ∧ χ = 2`, `faceDeg`, the underlying simple graph `graph`;
* `two_mul_numE : 2 * numE = |D|`, `card_darts_eq_sum_faceDeg : |D| = Σ faceDeg`;
* `numE_le_of_faceDeg` (**E ≤ 3V − 6** for planar maps whose faces have degree ≥ 3);
* `three_le_faceDeg_of_simple` (a connected loopless map without multiple edges on at least three
  vertices has all faces of degree ≥ 3), hence `numE_le_of_simple`;
* the dual map `dual` (vertices ↔ faces, rotation `fperm`), `Planar.dual`, and
  `dual_graph_adj` (its graph is the dual graph: faces sharing an edge);
* `ofPerm`: the map of two bare permutations (vertices, faces = quotient types of cycles).
-/

namespace Chazelle.Separator

@[expose] public section

open Equiv Finset

/-- A combinatorial map with labelled vertices `V`, faces `F` and darts `D`. -/
structure CombMap (V F D : Type*) where
  /-- rotation of the darts around their vertex -/
  rot : Perm D
  /-- the opposite dart of the same edge -/
  opp : Perm D
  /-- the vertex (tail) of a dart -/
  vert : D → V
  /-- the face to the left of a dart (the face cycle of `rot * opp` through it) -/
  face : D → F
  opp_opp : ∀ d, opp (opp d) = d
  opp_ne : ∀ d, opp d ≠ d
  vert_rot : ∀ d, vert (rot d) = vert d
  sameCycle_of_vert : ∀ d e, vert d = vert e → rot.SameCycle d e
  face_fperm : ∀ d, face (rot (opp d)) = face d
  sameCycle_of_face : ∀ d e, face d = face e → (rot * opp).SameCycle d e
  vert_surj : Function.Surjective vert
  face_surj : Function.Surjective face

namespace CombMap

variable {V F D : Type*} (M : CombMap V F D)

/-- The face permutation `fperm d = rot (opp d)`. -/
def fperm : Perm D := M.rot * M.opp

/-- The head of a dart: the vertex of the opposite dart. -/
def head (d : D) : V := M.vert (M.opp d)

/-- The face permutation: `fperm d = rot (opp d)`. -/
theorem fperm_apply (d : D) : M.fperm d = M.rot (M.opp d) := rfl

/-- The face permutation preserves faces. -/
theorem face_fperm_apply (d : D) : M.face (M.fperm d) = M.face d := M.face_fperm d

/-- The next dart along the face starts at the head of `d`. -/
theorem vert_fperm (d : D) : M.vert (M.fperm d) = M.head d := M.vert_rot _

/-- The head of the opposite dart is the tail. -/
theorem head_opp (d : D) : M.head (M.opp d) = M.vert d := by
  simp [head, M.opp_opp]

/-- `opp` is injective. -/
theorem opp_injective : Function.Injective M.opp := M.opp.injective

/-- `opp` is an involution. -/
theorem opp_eq_iff {d e : D} : M.opp d = e ↔ d = M.opp e := by
  constructor
  · rintro rfl; rw [M.opp_opp]
  · rintro rfl; rw [M.opp_opp]

/-- The rotation in terms of the face permutation. -/
theorem rot_eq_fperm_opp (d : D) : M.rot d = M.fperm (M.opp d) := by
  rw [fperm_apply, M.opp_opp]

section Finite

variable [Finite D]

/-- Vertices are the cycles of the rotation. -/
theorem vert_eq_iff_sameCycle {d e : D} : M.vert d = M.vert e ↔ M.rot.SameCycle d e :=
  ⟨M.sameCycle_of_vert d e, fun h => eq_of_sameCycle M.rot M.vert M.vert_rot h⟩

/-- Faces are the cycles of the face permutation. -/
theorem face_eq_iff_sameCycle {d e : D} : M.face d = M.face e ↔ M.fperm.SameCycle d e :=
  ⟨M.sameCycle_of_face d e, fun h => eq_of_sameCycle M.fperm M.face M.face_fperm h⟩

/-- Darts in one rotation cycle have the same vertex. -/
theorem vert_eq_of_sameCycle {d e : D} (h : M.rot.SameCycle d e) : M.vert d = M.vert e :=
  eq_of_sameCycle M.rot M.vert M.vert_rot h

end Finite

/-! ### Maps from bare permutations -/

/-- A combinatorial map built from bare permutations: the vertices and faces are the cycles of
`rot` and of `rot * opp` (as quotient types). -/
def ofPerm (rot opp : Perm D) (h1 : ∀ d, opp (opp d) = d) (h2 : ∀ d, opp d ≠ d) :
    CombMap (Quotient (Perm.SameCycle.setoid rot)) (Quotient (Perm.SameCycle.setoid (rot * opp)))
      D where
  rot := rot
  opp := opp
  vert := Quotient.mk _
  face := Quotient.mk _
  opp_opp := h1
  opp_ne := h2
  vert_rot d := Quotient.sound (show rot.SameCycle (rot d) d from
    ⟨-1, by rw [zpow_neg_one, Perm.inv_eq_iff_eq]⟩)
  sameCycle_of_vert _ _ h := Quotient.exact h
  face_fperm d := Quotient.sound (show (rot * opp).SameCycle (rot (opp d)) d from
    ⟨-1, by rw [zpow_neg_one, Perm.inv_eq_iff_eq]; rfl⟩)
  sameCycle_of_face _ _ h := Quotient.exact h
  vert_surj := Quotient.mk_surjective
  face_surj := Quotient.mk_surjective

/-! ### Counting -/

section Counting

variable [Fintype V] [Fintype F] [Fintype D]

/-- The number of edges. -/
def numE (_M : CombMap V F D) : ℕ := Fintype.card D / 2

/-- The Euler characteristic `V - E + F`. -/
def euler (M : CombMap V F D) : ℤ := (Fintype.card V : ℤ) - M.numE + Fintype.card F

omit [Fintype V] [Fintype F] in
/-- The number of darts is even. -/
theorem card_darts_even (M : CombMap V F D) : 2 ∣ Fintype.card D := by
  classical
  have h2 : M.opp ^ 2 = 1 := by
    ext d; simp [pow_two, M.opp_opp]
  have hs : M.opp.support = Finset.univ := by
    ext d; simp [Perm.mem_support, M.opp_ne]
  have := Perm.two_dvd_card_support h2
  rwa [hs, Finset.card_univ] at this

omit [Fintype V] [Fintype F] in
/-- Every edge has two darts: `|D| = 2E`. -/
theorem two_mul_numE : 2 * M.numE = Fintype.card D := by
  have := M.card_darts_even
  unfold numE; omega

/-- The Euler characteristic in dart form: `2χ = 2V - |D| + 2F`. -/
theorem two_mul_euler : 2 * M.euler =
    2 * (Fintype.card V : ℤ) - Fintype.card D + 2 * Fintype.card F := by
  have := M.two_mul_numE
  unfold euler; push_cast [← this]; ring

variable [DecidableEq F]

/-- The degree of a face: its number of darts. -/
def faceDeg (g : F) : ℕ := (Finset.univ.filter (fun d => M.face d = g)).card

omit [Fintype V] [Fintype F] in
/-- Every face has a dart. -/
theorem faceDeg_pos (g : F) : 0 < M.faceDeg g := by
  obtain ⟨d, rfl⟩ := M.face_surj g
  exact Finset.card_pos.mpr ⟨d, by simp⟩

omit [Fintype V] in
/-- Double counting: the face degrees sum to the number of darts. -/
theorem card_darts_eq_sum_faceDeg : Fintype.card D = ∑ g, M.faceDeg g := by
  rw [← Finset.card_univ]
  exact Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)

end Counting

/-! ### Connectivity and planarity -/

/-- A map is connected when the only nonempty dart set closed under `rot` and `opp` is
everything (the group generated by `rot` and `opp` acts transitively). -/
def Connected : Prop :=
  ∀ S : Set D, (∀ d ∈ S, M.rot d ∈ S) → (∀ d ∈ S, M.opp d ∈ S) → ∀ d ∈ S, ∀ e, e ∈ S

/-- A planar map: connected with Euler characteristic `2`. -/
def Planar [Fintype V] [Fintype F] [Fintype D] : Prop := M.Connected ∧ M.euler = 2

/-- Connectivity through faces: a nonempty dart set closed under `fperm` and `opp` is
everything. -/
theorem Connected.of_fperm {M : CombMap V F D} (hM : M.Connected) (S : Set D)
    (hf : ∀ d ∈ S, M.fperm d ∈ S)
    (ho : ∀ d ∈ S, M.opp d ∈ S) {d : D} (hd : d ∈ S) (e : D) : e ∈ S :=
  hM S (fun x hx => by rw [M.rot_eq_fperm_opp]; exact hf _ (ho _ hx)) ho d hd e

/-- Connectivity through labels: a set of darts that is a union of vertices, closed under `opp`
and nonempty is everything. -/
theorem Connected.of_vert {M : CombMap V F D} (hM : M.Connected) (S : Set D)
    (hv : ∀ d e, M.vert d = M.vert e → d ∈ S → e ∈ S)
    (ho : ∀ d ∈ S, M.opp d ∈ S) {d : D} (hd : d ∈ S) (e : D) : e ∈ S :=
  hM S (fun x hx => hv x _ (M.vert_rot x).symm hx) ho d hd e

/-- Connectivity through face labels. -/
theorem Connected.of_face {M : CombMap V F D} (hM : M.Connected) (S : Set D)
    (hv : ∀ d e, M.face d = M.face e → d ∈ S → e ∈ S)
    (ho : ∀ d ∈ S, M.opp d ∈ S) {d : D} (hd : d ∈ S) (e : D) : e ∈ S :=
  hM.of_fperm S (fun x hx => hv x _ (M.face_fperm_apply x).symm hx) ho hd e

/-! ### The underlying simple graph -/

/-- The underlying simple graph: distinct vertices joined by some dart. -/
def graph : SimpleGraph V where
  Adj u w := u ≠ w ∧ ∃ d, M.vert d = u ∧ M.head d = w
  symm := ⟨by
    rintro u w ⟨hne, d, rfl, rfl⟩
    exact ⟨hne.symm, M.opp d, rfl, M.head_opp d⟩⟩
  loopless := ⟨fun u h => h.1 rfl⟩

/-- Adjacency in the underlying simple graph. -/
theorem graph_adj {u w : V} : M.graph.Adj u w ↔ u ≠ w ∧ ∃ d, M.vert d = u ∧ M.head d = w :=
  Iff.rfl

/-! ### The dual map -/

/-- `fperm * opp = rot`. -/
theorem fperm_mul_opp : M.fperm * M.opp = M.rot := by
  ext d; simp [fperm, M.opp_opp]

/-- The **dual map**: vertices and faces exchanged, the rotation of the dual is the face
permutation `fperm` and the edges are the same (`opp`). -/
def dual : CombMap F V D where
  rot := M.fperm
  opp := M.opp
  vert := M.face
  face := M.vert
  opp_opp := M.opp_opp
  opp_ne := M.opp_ne
  vert_rot := M.face_fperm_apply
  sameCycle_of_vert := M.sameCycle_of_face
  face_fperm d := by
    show M.vert (M.fperm (M.opp d)) = M.vert d
    rw [fperm_apply, M.opp_opp, M.vert_rot]
  sameCycle_of_face d e h := by rw [M.fperm_mul_opp]; exact M.sameCycle_of_vert d e h
  vert_surj := M.face_surj
  face_surj := M.vert_surj

/-- The vertices of the dual are the faces. -/
@[simp] theorem dual_vert (d : D) : M.dual.vert d = M.face d := rfl

/-- The faces of the dual are the vertices. -/
@[simp] theorem dual_face (d : D) : M.dual.face d = M.vert d := rfl

/-- The dual has the same edges. -/
@[simp] theorem dual_opp (d : D) : M.dual.opp d = M.opp d := rfl

/-- Adjacency in the dual graph: two distinct faces sharing an edge. -/
theorem dual_graph_adj {f g : F} :
    M.dual.graph.Adj f g ↔ f ≠ g ∧ ∃ d, M.face d = f ∧ M.face (M.opp d) = g := Iff.rfl

/-- The dual of a connected map is connected. -/
theorem Connected.dual {M : CombMap V F D} (hM : M.Connected) : M.dual.Connected :=
  fun S hrot hopp _ hd e => hM.of_fperm S hrot hopp hd e

/-! ### Edge bounds -/

section Bounds

variable [Fintype V] [Fintype F] [Fintype D] [DecidableEq F]

/-- **`E ≤ 3V − 6`.**  In a planar map all of whose faces have degree at least `3`
(double counting: `2E = Σ deg ≥ 3F`, and `V − E + F = 2`). -/
theorem numE_le_of_faceDeg (hM : M.Planar) (h3 : ∀ g, 3 ≤ M.faceDeg g) :
    (M.numE : ℤ) ≤ 3 * Fintype.card V - 6 := by
  have hsum : 3 * Fintype.card F ≤ Fintype.card D := by
    rw [M.card_darts_eq_sum_faceDeg]
    calc 3 * Fintype.card F = ∑ _g : F, 3 := by simp [mul_comm]
      _ ≤ ∑ g, M.faceDeg g := Finset.sum_le_sum (fun g _ => h3 g)
  have h2 := M.two_mul_numE
  have he := hM.2
  unfold euler at he
  have : (3 : ℤ) * Fintype.card F ≤ 2 * M.numE := by exact_mod_cast (h2 ▸ hsum)
  linarith

omit [DecidableEq F] in
/-- The dual map has the same Euler characteristic. -/
theorem euler_dual : M.dual.euler = M.euler := by
  unfold euler numE; ring

omit [DecidableEq F] in
/-- **The dual of a planar map is planar.** -/
theorem Planar.dual {M : CombMap V F D} (hM : M.Planar) : M.dual.Planar :=
  ⟨hM.1.dual, M.euler_dual.trans hM.2⟩

/-- A map is *loopless* if no dart joins a vertex to itself. -/
def Loopless : Prop := ∀ d, M.head d ≠ M.vert d

/-- A map has *no multiple edges* if a dart is determined by its two endpoints. -/
def NoMultiEdge : Prop := ∀ d e, M.vert d = M.vert e → M.head d = M.head e → d = e

omit [Fintype V] [Fintype F] [Fintype D] [DecidableEq F] in
/-- In a face of degree one or two some dart is a loop, a parallel edge, or both endpoints of the
edge have a single dart. -/
theorem fperm_fperm_ne_of_simple (hM : M.Connected) (hl : M.Loopless) (hm : M.NoMultiEdge)
    (hV : ∃ x y z : V, x ≠ y ∧ y ≠ z ∧ x ≠ z) (d : D) :
    M.fperm d ≠ d ∧ M.fperm (M.fperm d) ≠ d := by
  have hne1 : M.fperm d ≠ d := by
    intro h
    apply hl d
    rw [← M.vert_fperm, h]
  refine ⟨hne1, fun h2 => ?_⟩
  set e := M.fperm d with he
  have h_he : M.head e = M.vert d := by rw [← M.vert_fperm, h2]
  have h_hd : M.head d = M.vert e := by rw [he, M.vert_fperm]
  -- `opp e` joins `vert d` to `vert e`, as does `d`
  have hoe : M.opp e = d := by
    apply hm
    · exact h_he
    · rw [M.head_opp]; exact h_hd.symm
  have he' : e = M.opp d := by rw [← hoe, M.opp_opp]
  -- both endpoints have a single dart
  have hr1 : M.rot (M.opp d) = M.opp d := by
    have : M.fperm d = M.opp d := he'
    rwa [fperm_apply] at this
  have hr2 : M.rot d = d := by
    have : M.fperm e = d := h2
    rwa [fperm_apply, hoe] at this
  -- so the whole map is one edge
  have hall : ∀ x, x = d ∨ x = M.opp d := by
    intro x
    refine hM {y | y = d ∨ y = M.opp d} ?_ ?_ d (Or.inl rfl) x
    · rintro y (rfl | rfl)
      · exact Or.inl hr2
      · exact Or.inr hr1
    · rintro y (rfl | rfl)
      · exact Or.inr rfl
      · exact Or.inl (M.opp_opp _)
  have hvall : ∀ v : V, v = M.vert d ∨ v = M.vert (M.opp d) := by
    intro v
    obtain ⟨x, rfl⟩ := M.vert_surj v
    rcases hall x with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  obtain ⟨x, y, z, hxy, hyz, hxz⟩ := hV
  rcases hvall x with rfl | rfl <;> rcases hvall y with rfl | rfl <;>
    rcases hvall z with rfl | rfl <;> simp_all

omit [Fintype F] in
/-- In a connected loopless map without multiple edges on at least three vertices, every face has
degree at least `3`. -/
theorem three_le_faceDeg_of_simple (hM : M.Connected) (hl : M.Loopless) (hm : M.NoMultiEdge)
    (hV : 3 ≤ Fintype.card V) (g : F) : 3 ≤ M.faceDeg g := by
  classical
  have hV' : ∃ x y z : V, x ≠ y ∧ y ≠ z ∧ x ≠ z := by
    obtain ⟨s, -, hs⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset V)) (n := 3)
      (by simpa using hV)
    obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.mp hs
    exact ⟨x, y, z, hxy, hyz, hxz⟩
  obtain ⟨d, rfl⟩ := M.face_surj g
  obtain ⟨h1, h2⟩ := M.fperm_fperm_ne_of_simple hM hl hm hV' d
  have h3 : M.fperm (M.fperm d) ≠ M.fperm d := fun h => h1 (M.fperm.injective h)
  unfold faceDeg
  have hsub : ({d, M.fperm d, M.fperm (M.fperm d)} : Finset D) ⊆
      Finset.univ.filter (fun x => M.face x = M.face d) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hx with rfl | rfl | rfl <;> simp [face_fperm_apply]
  refine le_trans ?_ (Finset.card_le_card hsub)
  rw [Finset.card_insert_of_notMem, Finset.card_pair h3.symm]
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
  exact ⟨h1.symm, h2.symm⟩

/-- **`E ≤ 3V − 6` for simple planar maps** with at least three vertices. -/
theorem numE_le_of_simple (hM : M.Planar) (hl : M.Loopless) (hm : M.NoMultiEdge)
    (hV : 3 ≤ Fintype.card V) : (M.numE : ℤ) ≤ 3 * Fintype.card V - 6 :=
  M.numE_le_of_faceDeg hM (M.three_le_faceDeg_of_simple hM.1 hl hm hV)

end Bounds

end CombMap

end

end Chazelle.Separator
