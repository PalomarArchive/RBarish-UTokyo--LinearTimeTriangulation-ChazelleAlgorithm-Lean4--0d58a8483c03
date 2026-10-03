module

public import Chazelle.Hardening.Combinatorics.TriLocal
public import Chazelle.Existence.SplitDiagonal

/-!
# A triangulation uses every vertex

The specification's `Polygon.Triangulates` asks for exactly `n − 2` triangles, and its comment
claims that the count together with conformity forces every one of the `n` vertices (including
straight-angle vertices) to be a corner of some triangle.  This file proves that claim.

## The counting lemma

We work with triangles given by their three corner *points* (`PtTri`), so that cutting a polygon
into two arcs needs no relabelling.  `PtTriangulates Q L` says: the triangles of `L` are
nondegenerate, their corners are vertices of `Q`, they cover exactly `Q.filled`, they have
pairwise disjoint interiors and they are pairwise conforming (no count is assumed).

**Counting lemma** (`PtTriangulates.length_add_two`): for a simple `Q`,
`L.length + 2 = #(corner points of L)`.

Proof, by strong induction on the number of vertices of `Q`:

* one triangle has three corners;
* with two or more triangles, connectedness of the open interior region
  (`Chazelle.Jordan.filled_sdiff_boundary_connected`) produces two triangles sharing two corners
  `a ≠ b` (`exists_shared_pair`): otherwise one triangle would meet the union of the others only
  in vertices of `Q`, which lie on the boundary, disconnecting the interior;
* the two triangles lie on opposite sides of `a b`, so the open chord `a b` is interior to the
  filled region (`chord_mem_interior`), and `a b` is an interior diagonal of `Q`
  (`exists_isDiagonal`);
* cutting `Q` along it (`Chazelle.Existence`: the two arcs are simple, their filled regions cover
  `Q.filled` and meet only on the chord), every triangle lies in one of the two pieces (its open
  interior is connected and misses the chord), the triangles of each piece triangulate it in the
  same sense, and the corner sets of the two pieces meet exactly in `{a, b}`; the induction
  hypothesis then adds up.

## Every vertex is used

* `Polygon.UsesAllVertices P T`: every index below `n` is a corner index of some triangle;
* `Polygon.TriangulatesAll P T := P.Triangulates T ∧ P.UsesAllVertices T`;
* `Hardening.usesAllVertices_of_triangulates`, `Hardening.triangulates_iff_triangulatesAll`:
  for a simple polygon the two contracts are equivalent.
-/

namespace Chazelle.Hardening.Combinatorics

@[expose] public section

open Set Topology
open Chazelle.Geometry
open Chazelle.Jordan (interior_filled filled_sdiff_boundary_connected isOpen_filled_sdiff_boundary
  boundary_subset_closure_interior isClosed_filled lerp_ne_left lerp_ne_right simple_vtx_succ_ne
  simple_vtx_inj succIdx_lt)
open Chazelle.Existence (IsDiagonal simple_arc simple_arc_compl filled_eq_union_arcs
  filled_arcs_meet_on_chord interior_arcs_disjoint boundary_arc_subset chord_subset_boundary_arc
  compl_arc_last_index n_arc vtx_eq_chord_endpoint exists_arc_vertex_of_mem_filled
  exists_arc_compl_vertex_of_mem_filled vtx_mem_boundary edge_subset_boundary)

/-! ### Triangles given by points -/

/-- A triangle given by its three corner points. -/
abbrev PtTri : Type := Point × Point × Point

/-- The corner points of a triangle. -/
def ptVerts (t : PtTri) : Set Point := {t.1, t.2.1, t.2.2}

/-- The closed triangle. -/
def ptSet (t : PtTri) : Set Point := convexHull ℝ (ptVerts t)

/-- The corner points as a list. -/
def ptCorners (t : PtTri) : List Point := [t.1, t.2.1, t.2.2]

/-- The set of all corner points of a list of triangles. -/
noncomputable def cornerSet (L : List PtTri) : Finset Point := (L.flatMap ptCorners).toFinset

theorem mem_cornerSet {L : List PtTri} {x : Point} :
    x ∈ cornerSet L ↔ ∃ t ∈ L, x ∈ ptVerts t := by
  simp [cornerSet, ptCorners, ptVerts, List.mem_flatMap]

/-- `L` triangulates `Q` in the point sense, without a count: nondegenerate triangles with corners
at vertices of `Q`, covering exactly the filled region, with pairwise disjoint interiors, pairwise
conforming. -/
structure PtTriangulates (Q : Polygon) (L : List PtTri) : Prop where
  valid : ∀ t ∈ L, det t.1 t.2.1 t.2.2 ≠ 0
  vert : ∀ t ∈ L, ∀ p ∈ ptVerts t, ∃ i, i < Q.n ∧ Q.vtx i = p
  cover : {p | ∃ t ∈ L, p ∈ ptSet t} = Q.filled
  disj : L.Pairwise (fun s t => Disjoint (interior (ptSet s)) (interior (ptSet t)))
  conf : L.Pairwise (fun s t => ptSet s ∩ ptSet t = convexHull ℝ (ptVerts s ∩ ptVerts t))

/-- A pairwise relation that is symmetric holds between any two distinct members. -/
theorem pairwise_rel_of_ne {α : Type*} {R : α → α → Prop} (hR : ∀ a b, R a b → R b a)
    {l : List α} (hl : l.Pairwise R) {a b : α} (ha : a ∈ l) (hb : b ∈ l) (hab : a ≠ b) :
    R a b := by
  induction l with
  | nil => simp at ha
  | cons x l ih =>
    rw [List.pairwise_cons] at hl
    simp only [List.mem_cons] at ha hb
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · exact absurd rfl hab
    · exact hl.1 b hb
    · exact hR _ _ (hl.1 a ha)
    · exact ih hl.2 ha hb

namespace PtTriangulates

variable {Q : Polygon} {L : List PtTri}

theorem nodup (h : PtTriangulates Q L) : L.Nodup := by
  refine h.disj.imp_of_mem ?_
  intro s t hs _ hst heq
  subst heq
  obtain ⟨x, hx⟩ := interior_triangle_nonempty (h.valid s hs)
  exact Set.disjoint_left.1 hst hx hx

theorem disj' (h : PtTriangulates Q L) {s t : PtTri} (hs : s ∈ L) (ht : t ∈ L) (hst : s ≠ t) :
    Disjoint (interior (ptSet s)) (interior (ptSet t)) :=
  pairwise_rel_of_ne (fun _ _ h => h.symm) h.disj hs ht hst

theorem conf' (h : PtTriangulates Q L) {s t : PtTri} (hs : s ∈ L) (ht : t ∈ L) (hst : s ≠ t) :
    ptSet s ∩ ptSet t = convexHull ℝ (ptVerts s ∩ ptVerts t) :=
  pairwise_rel_of_ne (fun _ _ h => by rw [Set.inter_comm, h, Set.inter_comm]) h.conf hs ht hst

theorem subset_filled (h : PtTriangulates Q L) {t : PtTri} (ht : t ∈ L) : ptSet t ⊆ Q.filled :=
  fun x hx => h.cover ▸ ⟨t, ht, hx⟩

theorem interior_subset (hQ : Q.Simple) (h : PtTriangulates Q L) {t : PtTri} (ht : t ∈ L) :
    interior (ptSet t) ⊆ Q.filled \ Q.boundary := by
  rw [← interior_filled hQ]; exact interior_mono (h.subset_filled ht)

theorem vert_mem_boundary (h : PtTriangulates Q L) {t : PtTri} (ht : t ∈ L) {p : Point}
    (hp : p ∈ ptVerts t) : p ∈ Q.boundary := by
  obtain ⟨i, hi, rfl⟩ := h.vert t ht p hp
  exact vtx_mem_boundary Q hi

/-- The interior of a triangle misses every other closed triangle. -/
theorem interior_disjoint (h : PtTriangulates Q L) {s t : PtTri} (hs : s ∈ L) (ht : t ∈ L)
    (hst : s ≠ t) : Disjoint (interior (ptSet s)) (ptSet t) :=
  disjoint_interior_triangle (h.valid t ht) (h.disj' hs ht hst)

/-- **Vertex condition.**  A corner of some triangle lying in a triangle is a corner of it. -/
theorem mem_ptVerts_of_mem (h : PtTriangulates Q L) {w t : PtTri} (hw : w ∈ L) (ht : t ∈ L)
    {x : Point} (hxw : x ∈ ptVerts w) (hxt : x ∈ ptSet t) : x ∈ ptVerts t := by
  by_cases hwt : w = t
  · exact hwt ▸ hxw
  have hx : x ∈ ptSet w ∩ ptSet t := ⟨subset_convexHull ℝ _ hxw, hxt⟩
  rw [h.conf' hw ht hwt] at hx
  exact (mem_of_mem_convexHull_of_subset (h.valid w hw) Set.inter_subset_left hxw hx).2

end PtTriangulates

/-- The interior of a closed triangle is convex, hence preconnected. -/
theorem isPreconnected_interior_ptSet (t : PtTri) : IsPreconnected (interior (ptSet t)) :=
  (convex_convexHull ℝ _).interior.isPreconnected

/-- A finite union of triangles is closed. -/
theorem isClosed_biUnion_ptSet (S : Set PtTri) (hS : S.Finite) :
    IsClosed (⋃ t ∈ S, ptSet t) :=
  hS.isClosed_biUnion fun t _ => isClosed_triangle _ _ _

/-! ### Two triangles sharing two corners -/

/-- **Connectedness produces a shared side.**  If `L` has a member `t₁ ≠ t₀`, some member
`u ≠ t₀` shares two distinct corners with `t₀`. -/
theorem exists_shared_pair {Q : Polygon} {L : List PtTri} (hQ : Q.Simple)
    (h : PtTriangulates Q L) {t₀ t₁ : PtTri} (h₀ : t₀ ∈ L) (h₁ : t₁ ∈ L) (h01 : t₀ ≠ t₁) :
    ∃ u ∈ L, u ≠ t₀ ∧ ∃ a b, a ≠ b ∧ a ∈ ptVerts t₀ ∧ b ∈ ptVerts t₀ ∧ a ∈ ptVerts u ∧
      b ∈ ptVerts u := by
  by_contra hcon
  have hsub : ∀ u ∈ L, u ≠ t₀ → (ptVerts t₀ ∩ ptVerts u).Subsingleton := by
    intro u hu hne a ha b hb
    by_contra hab
    exact hcon ⟨u, hu, hne, a, b, hab, ha.1, hb.1, ha.2, hb.2⟩
  set V : Set Point := ⋃ u ∈ {u | u ∈ L ∧ u ≠ t₀}, ptSet u with hV
  have hVc : IsClosed V := isClosed_biUnion_ptSet _ (L.finite_toSet.subset fun u hu => hu.1)
  have hmemV : ∀ x, x ∈ V ↔ ∃ u, (u ∈ L ∧ u ≠ t₀) ∧ x ∈ ptSet u := by
    intro x; simp only [hV, Set.mem_iUnion, Set.mem_setOf_eq, exists_prop]
  have hconn := filled_sdiff_boundary_connected hQ
  have hcov' : Q.filled \ Q.boundary ⊆ ptSet t₀ ∪ V := by
    rintro x ⟨hx, -⟩
    rw [← h.cover] at hx
    obtain ⟨u, hu, hxu⟩ := hx
    by_cases hut : u = t₀
    · exact Or.inl (hut ▸ hxu)
    · exact Or.inr ((hmemV x).2 ⟨u, ⟨hu, hut⟩, hxu⟩)
  have hempty : (Q.filled \ Q.boundary) ∩ (ptSet t₀ ∩ V) = ∅ := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_diff, Set.mem_empty_iff_false, iff_false]
    rintro ⟨⟨-, hxb⟩, hx0, hxV⟩
    obtain ⟨u, ⟨hu, hne⟩, hxu⟩ := (hmemV x).1 hxV
    have hx : x ∈ ptSet t₀ ∩ ptSet u := ⟨hx0, hxu⟩
    rw [h.conf' h₀ hu (Ne.symm hne), convexHull_subsingleton (hsub u hu hne)] at hx
    exact hxb (h.vert_mem_boundary h₀ hx.1)
  rcases (isPreconnected_iff_subset_of_disjoint_closed.1 hconn) (ptSet t₀) V
      (isClosed_triangle _ _ _) hVc hcov' hempty with hS | hS
  · -- the interior of `t₁` would lie in `t₀`
    obtain ⟨x, hx⟩ := interior_triangle_nonempty (h.valid t₁ h₁)
    exact Set.disjoint_left.1 (h.interior_disjoint h₁ h₀ h01.symm) hx
      (hS (h.interior_subset hQ h₁ hx))
  · obtain ⟨x, hx⟩ := interior_triangle_nonempty (h.valid t₀ h₀)
    obtain ⟨u, ⟨hu, hne⟩, hxu⟩ := (hmemV x).1 (hS (h.interior_subset hQ h₀ hx))
    exact Set.disjoint_left.1 (h.interior_disjoint h₀ hu hne.symm) hx hxu

/-- A point of the closed segment other than its endpoints is `lerp a b τ` with `0 < τ < 1`. -/
theorem exists_lerp_of_mem_segment {a b p : Point} (hp : p ∈ Chazelle.segment a b) (hpa : p ≠ a)
    (hpb : p ≠ b) : ∃ τ : ℝ, 0 < τ ∧ τ < 1 ∧ p = lerp a b τ := by
  obtain ⟨τ, h0, h1, rfl⟩ := mem_segment_iff_lerp.1 hp
  refine ⟨τ, lt_of_le_of_ne h0 ?_, lt_of_le_of_ne h1 ?_, rfl⟩
  · rintro rfl; exact hpa (lerp_zero a b)
  · rintro rfl; exact hpb (lerp_one a b)

/-- **The open common side is interior.**  If two distinct triangles of `L` share the corners
`a ≠ b`, every point of the open segment `a b` is an interior point of `Q.filled`. -/
theorem chord_mem_interior {Q : Polygon} {L : List PtTri} (h : PtTriangulates Q L)
    {t u : PtTri} (ht : t ∈ L) (hu : u ∈ L) (htu : t ≠ u) {a b : Point} (hab : a ≠ b)
    (hat : a ∈ ptVerts t) (hbt : b ∈ ptVerts t) (hau : a ∈ ptVerts u) (hbu : b ∈ ptVerts u)
    {p : Point} (hp : p ∈ Chazelle.segment a b) (hpa : p ≠ a) (hpb : p ≠ b) :
    p ∈ interior Q.filled := by
  obtain ⟨c, hc, hdc⟩ := exists_third_vertex hat hbt hab
  obtain ⟨d, hd, hdd⟩ := exists_third_vertex hau hbu hab
  have hdc' := hdc (h.valid t ht)
  have hdd' := hdd (h.valid u hu)
  have hts : ptSet t = convexHull ℝ ({a, b, c} : Set Point) := by
    unfold ptSet ptVerts; rw [hc]
  have hus : ptSet u = convexHull ℝ ({a, b, d} : Set Point) := by
    unfold ptSet ptVerts; rw [hd]
  have hneg := det_mul_det_neg_of_disjoint hdc' hdd' (by
    rw [← hts, ← hus]; exact h.disj' ht hu htu)
  obtain ⟨τ, h0, h1, rfl⟩ := exists_lerp_of_mem_segment hp hpa hpb
  refine interior_mono ?_ (lerp_mem_interior_union hdc' hdd' hneg h0 h1)
  rintro x (hx | hx)
  · exact h.subset_filled ht (hts ▸ hx)
  · exact h.subset_filled hu (hus ▸ hx)

/-! ### The diagonal -/

/-- The chord of an edge contains boundary points other than its endpoints. -/
theorem not_chord_edge {Q : Polygon} (hQ : Q.Simple) {k : ℕ} (hk : k < Q.n) {i j : ℕ}
    (hij : (i = k ∧ j = (k + 1) % Q.n) ∨ (i = (k + 1) % Q.n ∧ j = k))
    (hch : ∀ p ∈ Chazelle.segment (Q.vtx i) (Q.vtx j), p ≠ Q.vtx i → p ≠ Q.vtx j →
      p ∉ Q.boundary) : False := by
  have hne := simple_vtx_succ_ne hQ hk
  have hm : lerp (Q.vtx k) (Q.vtx ((k + 1) % Q.n)) (1 / 2) ∈ Q.boundary :=
    edge_subset_boundary Q hk (lerp_mem_segment _ _ (by norm_num) (by norm_num))
  have h1 := lerp_ne_left hne (t := 1 / 2) (by norm_num)
  have h2 := lerp_ne_right hne (t := 1 / 2) (by norm_num)
  rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hch _ (lerp_mem_segment _ _ (by norm_num) (by norm_num)) h1 h2 hm
  · refine hch _ ?_ h2 h1 hm
    rw [Chazelle.Geometry.segment_comm]
    exact lerp_mem_segment _ _ (by norm_num) (by norm_num)

/-- **Two vertices joined by an open chord avoiding the boundary name a diagonal.** -/
theorem exists_isDiagonal {Q : Polygon} (hQ : Q.Simple) {i j : ℕ} (hi : i < Q.n) (hj : j < Q.n)
    (hij : i ≠ j)
    (hch : ∀ p ∈ Chazelle.segment (Q.vtx i) (Q.vtx j), p ≠ Q.vtx i → p ≠ Q.vtx j →
      p ∉ Q.boundary) :
    ∃ L, IsDiagonal Q i L ∧ i % Q.n = i ∧ (i + L) % Q.n = j := by
  have hn : 3 ≤ Q.n := hQ.1
  have him : i % Q.n = i := Nat.mod_eq_of_lt hi
  rcases Nat.lt_or_gt_of_ne hij with hlt | hgt
  · -- `L = j - i`
    have hL : (i + (j - i)) % Q.n = j := by rw [Nat.add_sub_cancel' hlt.le, Nat.mod_eq_of_lt hj]
    refine ⟨j - i, ⟨?_, ?_, ?_⟩, him, hL⟩
    · by_contra h2
      have hj' : j = i + 1 := by omega
      exact not_chord_edge hQ hi (Or.inl ⟨rfl, by rw [hj', Nat.mod_eq_of_lt (by omega)]⟩) hch
    · by_contra h2
      have hi0 : i = 0 := by omega
      have hjn : j = Q.n - 1 := by omega
      refine not_chord_edge hQ (k := Q.n - 1) (by omega) (Or.inr ⟨?_, hjn⟩) hch
      rw [show Q.n - 1 + 1 = Q.n by omega, Nat.mod_self, hi0]
    · rw [him, hL]; exact hch
  · -- `L = j + n - i`
    have hL : (i + (j + Q.n - i)) % Q.n = j := by
      rw [show i + (j + Q.n - i) = j + Q.n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
    refine ⟨j + Q.n - i, ⟨?_, ?_, ?_⟩, him, hL⟩
    · by_contra h2
      have hj0 : j = 0 := by omega
      have hin : i = Q.n - 1 := by omega
      refine not_chord_edge hQ (k := Q.n - 1) (by omega) (Or.inl ⟨hin, ?_⟩) hch
      rw [show Q.n - 1 + 1 = Q.n by omega, Nat.mod_self, hj0]
    · by_contra h2
      have hi' : i = j + 1 := by omega
      exact not_chord_edge hQ hj (Or.inr ⟨by rw [hi', Nat.mod_eq_of_lt (by omega)], rfl⟩) hch
    · rw [him, hL]; exact hch

/-! ### Cover of a piece -/

/-- Triangles inside the filled region of a simple polygon `R` that cover its open interior cover
all of it. -/
theorem cover_of_interior {R : Polygon} (hR : R.Simple) {L : List PtTri}
    (hsub : ∀ t ∈ L, ptSet t ⊆ R.filled)
    (hint : ∀ y ∈ R.filled \ R.boundary, ∃ t ∈ L, y ∈ ptSet t) :
    {p | ∃ t ∈ L, p ∈ ptSet t} = R.filled := by
  apply Set.Subset.antisymm
  · rintro x ⟨t, ht, hx⟩; exact hsub t ht hx
  · have hU : {p | ∃ t ∈ L, p ∈ ptSet t} = ⋃ t ∈ {t | t ∈ L}, ptSet t := by
      ext x; simp [Set.mem_iUnion]
    have hcl : IsClosed {p | ∃ t ∈ L, p ∈ ptSet t} := by
      rw [hU]; exact isClosed_biUnion_ptSet _ L.finite_toSet
    have hin : R.filled \ R.boundary ⊆ {p | ∃ t ∈ L, p ∈ ptSet t} := hint
    intro x hx
    by_cases hxb : x ∈ R.boundary
    · exact closure_minimal hin hcl (boundary_subset_closure_interior hR hxb)
    · exact hin ⟨hx, hxb⟩

/-! ### The counting lemma -/

/-- One step: cutting along a shared side.  Packaged so that the induction hypothesis is used
on the two arcs. -/
theorem length_add_two_split {Q : Polygon} {L : List PtTri} (hQ : Q.Simple)
    (h : PtTriangulates Q L) {t₀ u : PtTri} (h₀ : t₀ ∈ L) (hu : u ∈ L) (hne : u ≠ t₀)
    {a b : Point} (hab : a ≠ b) (ha₀ : a ∈ ptVerts t₀) (hb₀ : b ∈ ptVerts t₀)
    (hau : a ∈ ptVerts u) (hbu : b ∈ ptVerts u)
    (ih : ∀ R : Polygon, R.n < Q.n → R.Simple → ∀ L' : List PtTri, PtTriangulates R L' →
      L'.length + 2 = (cornerSet L').card) :
    L.length + 2 = (cornerSet L).card := by
  classical
  obtain ⟨i, hi, rfl⟩ := h.vert t₀ h₀ a ha₀
  obtain ⟨j, hj, rfl⟩ := h.vert t₀ h₀ b hb₀
  have hij : i ≠ j := fun e => hab (by rw [e])
  have hch : ∀ p ∈ Chazelle.segment (Q.vtx i) (Q.vtx j), p ≠ Q.vtx i → p ≠ Q.vtx j →
      p ∉ Q.boundary := by
    intro p hp hpa hpb hpB
    have hpI := chord_mem_interior h h₀ hu hne.symm hab ha₀ hb₀ hau hbu hp hpa hpb
    rw [interior_filled hQ] at hpI
    exact hpI.2 hpB
  obtain ⟨Lc, hd, him, hjm⟩ := exists_isDiagonal hQ hi hj hij hch
  set C := Chazelle.segment (Q.vtx i) (Q.vtx j) with hC
  have hn : 0 < Q.n := by have := hQ.1; omega
  have hLn : Lc ≤ Q.n := by have := hd.2.1; omega
  -- the chord lies in both triangles
  have hC₀ : C ⊆ ptSet t₀ := Chazelle.Geometry.segment_subset_convexHull ha₀ hb₀
  have hCu : C ⊆ ptSet u := Chazelle.Geometry.segment_subset_convexHull hau hbu
  have hin : Chazelle.segment (Q.vtx (i % Q.n)) (Q.vtx ((i + Lc) % Q.n)) ⊆ Q.filled := by
    rw [him, hjm]; exact hC₀.trans (h.subset_filled h₀)
  set A₁ := Q.arc i Lc with hA₁
  set A₂ := Q.arc ((i + Lc) % Q.n) (Q.n - Lc) with hA₂
  have hS₁ : A₁.Simple := simple_arc Q i Lc hQ hd
  have hS₂ : A₂.Simple := simple_arc_compl Q i Lc hQ hd
  have hcov : Q.filled = A₁.filled ∪ A₂.filled := filled_eq_union_arcs Q i Lc hQ hd hin
  have hmeet := filled_arcs_meet_on_chord Q i Lc hQ hd hin
  have hmeet' : ∀ p, p ∈ A₁.filled → p ∈ A₂.filled → p ∈ C := by
    intro p h1 h2; have := hmeet p h1 h2; rwa [him, hjm] at this
  have hdisjA : Disjoint (A₁.filled \ A₁.boundary) (A₂.filled \ A₂.boundary) := by
    have := interior_arcs_disjoint Q i Lc hQ hd hin
    rwa [interior_filled hS₁, interior_filled hS₂] at this
  have hb₁ : A₁.boundary ⊆ Q.boundary ∪ C := by
    intro p hp
    rcases boundary_arc_subset Q i Lc hn hp with h' | h'
    · exact Or.inl h'
    · rw [hjm, him, Chazelle.Geometry.segment_comm] at h'; exact Or.inr h'
  have hb₂ : A₂.boundary ⊆ Q.boundary ∪ C := by
    intro p hp
    rcases boundary_arc_subset Q _ _ hn hp with h' | h'
    · exact Or.inl h'
    · rw [compl_arc_last_index Q i Lc hLn, Nat.mod_mod, him, hjm] at h'; exact Or.inr h'
  have hc₁ : C ⊆ A₁.boundary := by
    intro p hp
    have := chord_subset_boundary_arc Q i Lc
    rw [hjm, him, Chazelle.Geometry.segment_comm] at this
    exact this hp
  have hc₂ : C ⊆ A₂.boundary := by
    intro p hp
    have := chord_subset_boundary_arc Q ((i + Lc) % Q.n) (Q.n - Lc)
    have e1 : Q.vtx (((i + Lc) % Q.n + (Q.n - Lc)) % Q.n) = Q.vtx i := by
      rw [compl_arc_last_index Q i Lc hLn, him]
    have e2 : Q.vtx ((i + Lc) % Q.n % Q.n) = Q.vtx j := by rw [Nat.mod_mod, hjm]
    rw [e1, e2] at this
    exact this hp
  -- every triangle lies in one of the two pieces
  have hside : ∀ t ∈ L, ptSet t ⊆ A₁.filled ∨ ptSet t ⊆ A₂.filled := by
    intro t ht
    have hIC : Disjoint (interior (ptSet t)) C := by
      by_cases ht₀ : t = t₀
      · have hut : t ≠ u := fun e => hne (e.symm.trans ht₀)
        exact (h.interior_disjoint ht hu hut).mono_right hCu
      · exact (h.interior_disjoint ht h₀ ht₀).mono_right hC₀
    have hsplit : interior (ptSet t) ⊆ (A₁.filled \ A₁.boundary) ∪ (A₂.filled \ A₂.boundary) := by
      intro x hx
      have hxQ := h.interior_subset hQ ht hx
      have hxC : x ∉ C := Set.disjoint_left.1 hIC hx
      rcases (hcov ▸ hxQ.1 : x ∈ A₁.filled ∪ A₂.filled) with h' | h'
      · refine Or.inl ⟨h', fun hb => ?_⟩
        rcases hb₁ hb with h'' | h''
        · exact hxQ.2 h''
        · exact hxC h''
      · refine Or.inr ⟨h', fun hb => ?_⟩
        rcases hb₂ hb with h'' | h''
        · exact hxQ.2 h''
        · exact hxC h''
    have hcl : ptSet t = closure (interior (ptSet t)) :=
      (closure_interior_triangle (h.valid t ht)).symm
    rcases (isPreconnected_interior_ptSet t).subset_or_subset (isOpen_filled_sdiff_boundary hS₁)
        (isOpen_filled_sdiff_boundary hS₂) hdisjA hsplit with h' | h'
    · left; rw [hcl]
      exact closure_minimal (h'.trans Set.diff_subset) (isClosed_filled _)
    · right; rw [hcl]
      exact closure_minimal (h'.trans Set.diff_subset) (isClosed_filled _)
  -- the two sublists
  set p : PtTri → Bool := fun t => decide (ptSet t ⊆ A₁.filled) with hp
  set L₁ := L.filter p with hL₁
  set L₂ := L.filter (fun t => !p t) with hL₂
  have hm₁ : ∀ t, t ∈ L₁ ↔ t ∈ L ∧ ptSet t ⊆ A₁.filled := by
    intro t; simp [hL₁, hp]
  have hm₂ : ∀ t, t ∈ L₂ ↔ t ∈ L ∧ ¬ ptSet t ⊆ A₁.filled := by
    intro t; simp [hL₂, hp]
  have hsub₂ : ∀ t ∈ L₂, ptSet t ⊆ A₂.filled := by
    intro t ht
    obtain ⟨ht, hn1⟩ := (hm₂ t).1 ht
    exact (hside t ht).resolve_left hn1
  have hT₁ : PtTriangulates A₁ L₁ := by
    refine ⟨fun t ht => h.valid t ((hm₁ t).1 ht).1, ?_, ?_,
      h.disj.sublist List.filter_sublist, h.conf.sublist List.filter_sublist⟩
    · intro t ht x hx
      obtain ⟨ht, hsub⟩ := (hm₁ t).1 ht
      obtain ⟨k, hk, rfl⟩ := h.vert t ht x hx
      obtain ⟨k', hk', he⟩ := exists_arc_vertex_of_mem_filled Q i Lc hd hmeet hk
        (hsub (subset_convexHull ℝ _ hx))
      exact ⟨k', by rw [hA₁, n_arc]; omega, he⟩
    · refine cover_of_interior hS₁ (fun t ht => ((hm₁ t).1 ht).2) ?_
      rintro y ⟨hy, hyb⟩
      obtain ⟨t, ht, hyt⟩ : y ∈ {p | ∃ t ∈ L, p ∈ ptSet t} := by
        rw [h.cover, hcov]; exact Or.inl hy
      by_cases hpt : ptSet t ⊆ A₁.filled
      · exact ⟨t, (hm₁ t).2 ⟨ht, hpt⟩, hyt⟩
      · have hy2 : y ∈ A₂.filled := (hside t ht).resolve_left hpt hyt
        exact absurd (hc₁ (hmeet' y hy hy2)) hyb
  have hT₂ : PtTriangulates A₂ L₂ := by
    refine ⟨fun t ht => h.valid t ((hm₂ t).1 ht).1, ?_, ?_,
      h.disj.sublist List.filter_sublist, h.conf.sublist List.filter_sublist⟩
    · intro t ht x hx
      obtain ⟨k, hk, rfl⟩ := h.vert t ((hm₂ t).1 ht).1 x hx
      obtain ⟨k', hk', he⟩ := exists_arc_compl_vertex_of_mem_filled Q i Lc hd hmeet hk
        (hsub₂ t ht (subset_convexHull ℝ _ hx))
      exact ⟨k', by rw [hA₂, n_arc]; omega, he⟩
    · refine cover_of_interior hS₂ hsub₂ ?_
      rintro y ⟨hy, hyb⟩
      obtain ⟨t, ht, hyt⟩ : y ∈ {p | ∃ t ∈ L, p ∈ ptSet t} := by
        rw [h.cover, hcov]; exact Or.inr hy
      by_cases hpt : ptSet t ⊆ A₁.filled
      · exact absurd (hc₂ (hmeet' y (hpt hyt) hy)) hyb
      · exact ⟨t, (hm₂ t).2 ⟨ht, hpt⟩, hyt⟩
  -- induction hypothesis
  have hd2 := hd.1
  have hd3 := hd.2.1
  have ih₁ := ih A₁ (by rw [hA₁, n_arc]; omega) hS₁ L₁ hT₁
  have ih₂ := ih A₂ (by rw [hA₂, n_arc]; omega) hS₂ L₂ hT₂
  -- corner sets
  have hunion : cornerSet L = cornerSet L₁ ∪ cornerSet L₂ := by
    ext x
    simp only [Finset.mem_union, mem_cornerSet]
    constructor
    · rintro ⟨t, ht, hx⟩
      by_cases hpt : ptSet t ⊆ A₁.filled
      · exact Or.inl ⟨t, (hm₁ t).2 ⟨ht, hpt⟩, hx⟩
      · exact Or.inr ⟨t, (hm₂ t).2 ⟨ht, hpt⟩, hx⟩
    · rintro (⟨t, ht, hx⟩ | ⟨t, ht, hx⟩)
      · exact ⟨t, ((hm₁ t).1 ht).1, hx⟩
      · exact ⟨t, ((hm₂ t).1 ht).1, hx⟩
  have hinter : cornerSet L₁ ∩ cornerSet L₂ = {Q.vtx i, Q.vtx j} := by
    ext x
    simp only [Finset.mem_inter, mem_cornerSet, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨t₁, ht₁, hx₁⟩, ⟨t₂, ht₂, hx₂⟩⟩
      obtain ⟨ht₁, hs₁⟩ := (hm₁ t₁).1 ht₁
      have hxC := hmeet' x (hs₁ (subset_convexHull ℝ _ hx₁))
        (hsub₂ t₂ ht₂ (subset_convexHull ℝ _ hx₂))
      obtain ⟨k, hk, rfl⟩ := h.vert t₁ ht₁ x hx₁
      have := vtx_eq_chord_endpoint Q i Lc hd hk (by rw [him, hjm]; exact hxC)
      rwa [him, hjm] at this
    · have key : ∀ y ∈ ptVerts t₀, y ∈ C →
          (∃ t ∈ L₁, y ∈ ptVerts t) ∧ (∃ t ∈ L₂, y ∈ ptVerts t) := by
        intro y hy hyC
        constructor
        · obtain ⟨t, ht, hyt⟩ : y ∈ {p | ∃ t ∈ L₁, p ∈ ptSet t} := by
            rw [hT₁.cover]; exact Or.inl (hc₁ hyC)
          exact ⟨t, ht, h.mem_ptVerts_of_mem h₀ ((hm₁ t).1 ht).1 hy hyt⟩
        · obtain ⟨t, ht, hyt⟩ : y ∈ {p | ∃ t ∈ L₂, p ∈ ptSet t} := by
            rw [hT₂.cover]; exact Or.inl (hc₂ hyC)
          exact ⟨t, ht, h.mem_ptVerts_of_mem h₀ ((hm₂ t).1 ht).1 hy hyt⟩
      rintro (rfl | rfl)
      · exact key _ ha₀ (Chazelle.Geometry.left_mem_segment _ _)
      · exact key _ hb₀ (Chazelle.Geometry.right_mem_segment _ _)
  have hcard := Finset.card_union_add_card_inter (cornerSet L₁) (cornerSet L₂)
  rw [← hunion, hinter, Finset.card_pair hab] at hcard
  have hlen := List.length_eq_length_filter_add (l := L) p
  rw [← hL₁, ← hL₂] at hlen
  omega

/-- **The counting lemma.**  A family of nondegenerate, pairwise conforming triangles with
disjoint interiors and corners at vertices of a simple polygon `Q`, covering exactly its filled
region, has exactly `#corners − 2` members. -/
theorem PtTriangulates.length_add_two {Q : Polygon} {L : List PtTri} (hQ : Q.Simple)
    (h : PtTriangulates Q L) : L.length + 2 = (cornerSet L).card := by
  suffices H : ∀ m : ℕ, ∀ Q : Polygon, Q.n = m → Q.Simple → ∀ L : List PtTri,
      PtTriangulates Q L → L.length + 2 = (cornerSet L).card from H Q.n Q rfl hQ L h
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro Q hQm hQ L h
  match L, h with
  | [], h =>
    exfalso
    have h0 : Q.vtx 0 ∈ Q.filled :=
      Chazelle.Existence.boundary_subset_filled Q (vtx_mem_boundary Q (by have := hQ.1; omega))
    rw [← h.cover] at h0
    obtain ⟨t, ht, -⟩ := h0
    simp at ht
  | [t], h =>
    have hv := h.valid t (by simp)
    obtain ⟨h12, h23, h13⟩ := ne_of_det_ne_zero hv
    have hnd : (ptCorners t).Nodup := by
      simp [ptCorners, h12, h23, h13]
    simp only [cornerSet, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.length_cons, List.length_nil]
    rw [List.toFinset_card_of_nodup hnd]
    rfl
  | t₀ :: t₁ :: rest, h =>
    have h₀ : t₀ ∈ t₀ :: t₁ :: rest := by simp
    have h₁ : t₁ ∈ t₀ :: t₁ :: rest := by simp
    have h01 : t₀ ≠ t₁ := by
      have := h.nodup
      simp only [List.nodup_cons, List.mem_cons, not_or] at this
      exact this.1.1
    obtain ⟨u, hu, hne, a, b, hab, ha₀, hb₀, hau, hbu⟩ := exists_shared_pair hQ h h₀ h₁ h01
    exact length_add_two_split hQ h h₀ hu hne hab ha₀ hb₀ hau hbu
      (fun R hR hRs L' hL' => ih R.n (hQm ▸ hR) R rfl hRs L' hL')

end

end Chazelle.Hardening.Combinatorics
