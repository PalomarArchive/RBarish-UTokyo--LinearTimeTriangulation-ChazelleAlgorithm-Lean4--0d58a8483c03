module

public import Chazelle.Chain.Contraction

/-!
# Edge sides of the double boundary and the regions they face (Chazelle §2.2)

Chazelle (p. 490) thickens the chain `C` into an infinitesimally thin polygon whose boundary
is the *double boundary* `∂C`; every edge of `C` contributes two edges of `∂C`, one on each
side.  The boundary of a region of a submap alternates *exit chords* and *arcs* (pieces of
`∂C`), and the *weight* of a region counts the edges of `∂C` on its arcs (p. 494).

This file gives a Euclidean meaning to "the side `β` of the chain edge `k` near the point of
parameter `t` belongs to the region `R`", in the box model of `docs/design-subchain-model.md`,
and cuts the sides of the chain edges into the pieces that bound the regions of a submap.

## Edge-side offsets

For the chain edge `k` (from `vertex k` to `vertex (k+1)`), a parameter `t` and a side
`b : Bool` (`true` = left of the direction of the edge, `false` = right) the *side point*
`edgeOffset k b t δ = offset (vertex k) (vertex (k+1)) t (± δ)` is the point of the edge at
parameter `t` pushed by `δ` to the side `b` (`Chazelle.Jordan.offset`).

* `eventually_edgeOffset_mem_dom`: for every `t ∈ (0, 1)` and both sides, the side points are
  in `dom C` for all small `δ > 0` — no point of the relative interior of a chain edge is on the
  slit (the slit meets the chain only at the topmost vertex) or on another edge.
* `exists_free_nbhd`: **near a point of the relative interior of a chain edge that is not an
  endpoint of a chord of `S`, all side points are in the free set of `S`** (in the box, off the
  chain, off the slit and off the chords), uniformly for nearby parameters and small `δ > 0`.
  The exceptional parameters are the *cut parameters* `cutSet S k`, the parameters of the chord
  endpoints on the open edge (`exists_ball_free`, `exists_free_nbhd_side` for the one-sided
  versions).

## Facing a region

The side `(k, b)` *faces* the region `R` at the parameter `t` (`FacesAt k b t R`) if the side
points `edgeOffset k b t δ` lie in `R` for all small `δ > 0`.

* `facesAt_unique`: a side faces at most one region at a given parameter;
* `exists_facesAt_nbhd`: off the cut parameters it faces some region, and the same region at
  all nearby parameters (the side points of a small parallelogram along the edge form a
  connected subset of the free set); `existsUnique_facesAt`: **off the cut parameters a side
  faces exactly one region**;
* `exists_facesAt_Ioo`: on an open interval of parameters free of cuts, a side faces a single
  region.

## Pieces and incidences

The cut parameters of edge `k` are finitely many (`cutSet_finite`): a chord meets the chain
only at its two endpoints.  They cut each side of the edge into *pieces*: a piece is a triple
`(k, b, a)` with `a = 0` or `a` a cut parameter, and covers the open parameter interval
`Ioo a (nextCut S k a)` up to the next cut parameter (or `1`).

* `exists_pieceFaces`, `pieceFaces_unique`: **each piece faces exactly one region**;
* `facesAt_iff_exists_piece`: **structure of the facing set** — off the cut parameters, the side
  `(k, b)` faces `R` at `t` iff `t` lies in a piece facing `R`; so the set of parameters at which
  a side faces `R` is, up to the finitely many cut parameters, a finite union of open intervals
  whose endpoints are cut parameters (chord endpoints) or edge endpoints (`0`, `1`)
  (`facesSet_eq`, `startsFacing_finite`).
* The *incidences* `incidences S` are the pairs `(R, x)` of a region and a piece facing it;
  `ncard_incidences_eq : #incidences = #pieces`.
  `ncard_incidences_le`: **`#incidences ≤ 2m + 4|S|`**, via
  `ncard_incidences_le_chordEnds : #incidences ≤ 2 m + 2 #(chord endpoints on C)` (every cut
  parameter starts one new piece on each side of its edge) and
  `ncard_chordEndsOn_le : #(chord endpoints on C) ≤ 2 |S|`.

## Chords arriving at a cut parameter

A chord of `S` through the point of parameter `t` of edge `k` *arrives from the side `b`*
(`ChordFromSide S k b t`) if it has a point strictly on the side `b` of the line of the edge.

* `exists_facesAt_nbhd_side`: if no chord arrives from the side `b` at `t`, the side `b` faces a
  single region at all parameters near `t` (the cut at `t` is invisible from that side);
* `facesAt_ne_of_chordFromSide`: if a chord arrives from the side `b` at `t₀`, the side `b` faces
  different regions just before and just after `t₀` (the chord separates, Lemma 2.1 /
  `chord_separates`, and each side of it near `t₀` is joined to the side points by a free
  quarter-disk);
* `pieceFaces_next_iff`: hence two consecutive pieces of the same side face the same region iff
  no chord arrives from that side at the cut parameter between them.
-/

namespace Chazelle.Chain

@[expose] public section

open Set Filter Topology Metric
open Chazelle.Jordan
open Chazelle.Geometry (lerp)

/-! ### Sides -/

/-- The sign of a side: `true` (left side) `↦ 1`, `false` (right side) `↦ -1`. -/
def boolSgn (b : Bool) : ℝ := if b then 1 else -1

theorem boolSgn_ne_zero (b : Bool) : boolSgn b ≠ 0 := by
  cases b <;> norm_num [boolSgn]

theorem boolSgn_not (b : Bool) : boolSgn (!b) = -boolSgn b := by
  cases b <;> norm_num [boolSgn]

theorem boolSgn_mul_self (b : Bool) : boolSgn b * boolSgn b = 1 := by
  cases b <;> norm_num [boolSgn]

theorem abs_boolSgn (b : Bool) : |boolSgn b| = 1 := by
  cases b <;> norm_num [boolSgn]

variable (C : Chain)

/-- The point of the chain edge `k` at parameter `t`. -/
def edgeLerp (k : ℕ) (t : ℝ) : Point := lerp (C.vertex k) (C.vertex (k + 1)) t

/-- The *side point* of the chain edge `k` at parameter `t`, pushed by `δ` to the side `b`
(`true`: left of the direction `vertex k → vertex (k+1)`, `false`: right). -/
def edgeOffset (k : ℕ) (b : Bool) (t δ : ℝ) : Point :=
  offset (C.vertex k) (C.vertex (k + 1)) t (boolSgn b * δ)

theorem vertex_succ_eq (k : ℕ) : C.vertex (k + 1) = C.P.vtx ((C.edgeIdx k + 1) % C.P.n) := by
  unfold vertex
  rw [edgeIdx_succ]

/-- Consecutive vertices of the chain are distinct. -/
theorem vertex_ne_vertex_succ (hP : C.P.Simple) (k : ℕ) : C.vertex k ≠ C.vertex (k + 1) := by
  rw [vertex_succ_eq]
  exact simple_vtx_succ_ne hP (C.edgeIdx_lt k)

theorem edgeLerp_eq (k : ℕ) (t : ℝ) :
    C.edgeLerp k t = lerp (C.P.vtx (C.edgeIdx k)) (C.P.vtx ((C.edgeIdx k + 1) % C.P.n)) t := by
  unfold edgeLerp
  rw [vertex_succ_eq]
  rfl

theorem edgeOffset_zero (k : ℕ) (b : Bool) (t : ℝ) : C.edgeOffset k b t 0 = C.edgeLerp k t := by
  simp [edgeOffset, edgeLerp]

theorem edgeOffset_eq (k : ℕ) (b : Bool) (t δ : ℝ) :
    C.edgeOffset k b t δ =
      ((C.vertex k).1 + t * ((C.vertex (k + 1)).1 - (C.vertex k).1) -
          boolSgn b * δ * ((C.vertex (k + 1)).2 - (C.vertex k).2),
        (C.vertex k).2 + t * ((C.vertex (k + 1)).2 - (C.vertex k).2) +
          boolSgn b * δ * ((C.vertex (k + 1)).1 - (C.vertex k).1)) := by
  unfold edgeOffset
  exact Prod.ext (offset_fst _ _ _ _) (offset_snd _ _ _ _)

/-- The side points depend continuously on the parameter and the offset. -/
theorem continuous_edgeOffset (k : ℕ) (b : Bool) :
    Continuous fun q : ℝ × ℝ => C.edgeOffset k b q.1 q.2 := by
  simp only [edgeOffset_eq]
  fun_prop

/-- A side point with `δ ≠ 0` is off the line of the edge. -/
theorem det_edgeOffset (k : ℕ) (b : Bool) (t δ : ℝ) :
    det (C.vertex k) (C.vertex (k + 1)) (C.edgeOffset k b t δ) =
      boolSgn b * δ * sqLen (C.vertex k) (C.vertex (k + 1)) :=
  det_offset _ _ _ _

theorem edgeLerp_mem_chainEdge (k : ℕ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    C.edgeLerp k t ∈ C.chainEdge k := by
  rw [chainEdge_eq]
  exact Geometry.lerp_mem_segment _ _ ht0 ht1

theorem edgeLerp_mem_set {k : ℕ} (hk : k < C.m) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    C.edgeLerp k t ∈ C.set :=
  ⟨k, hk, C.edgeLerp_mem_chainEdge k ht0 ht1⟩

/-- A point of the open chain edge `k` lies on no other edge of `P`. -/
theorem edgeLerp_not_mem_edge (hP : C.P.Simple) (k : ℕ) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    {j : ℕ} (hj : j < C.P.n) (hji : j ≠ C.edgeIdx k) : C.edgeLerp k t ∉ C.P.edge j := by
  rw [edgeLerp_eq]
  exact simple_openEdge_not_mem_other hP (C.edgeIdx_lt k) ht hj hji

/-- A point of the open chain edge `k` is not a vertex of `P`. -/
theorem edgeLerp_ne_vtx (hP : C.P.Simple) (k : ℕ) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    {j : ℕ} (hj : j < C.P.n) : C.edgeLerp k t ≠ C.P.vtx j := by
  rw [edgeLerp_eq]
  exact simple_openEdge_ne_vtx hP (C.edgeIdx_lt k) ht hj

/-- No point of an open chain edge is on the slit (the slit meets the chain only at the
topmost vertex). -/
theorem edgeLerp_not_mem_slit (hP : C.P.Simple) {k : ℕ} (hk : k < C.m) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) : C.edgeLerp k t ∉ C.slit := by
  intro h
  rw [mem_slit_iff] at h
  have hle := C.snd_le_top_of_mem_set (C.edgeLerp_mem_set hk ht.1.le ht.2.le)
  have heq : C.edgeLerp k t = C.top := Prod.ext h.1 (le_antisymm hle h.2.1)
  exact C.edgeLerp_ne_vtx hP k ht (C.edgeIdx_lt C.topIdx) heq

/-- The chain edges have distinct indices in `P`. -/
theorem edgeIdx_inj {j k : ℕ} (hj : j < C.m) (hk : k < C.m) (h : C.edgeIdx j = C.edgeIdx k) :
    j = k := by
  unfold edgeIdx at h
  have h1 : C.s + j ≡ C.s + k [MOD C.P.n] := h
  have h2 : j ≡ k [MOD C.P.n] := Nat.ModEq.add_left_cancel' C.s h1
  exact Nat.ModEq.eq_of_lt_of_lt h2 (by have := C.m_lt; omega) (by have := C.m_lt; omega)

/-- The points of distinct open chain edges are distinct, and so are the points of one open
edge at distinct parameters. -/
theorem edgeLerp_injOn (hP : C.P.Simple) {j k : ℕ} (hj : j < C.m) (hk : k < C.m) {s t : ℝ}
    (hs : s ∈ Ioo (0 : ℝ) 1) (ht : t ∈ Ioo (0 : ℝ) 1) (h : C.edgeLerp j s = C.edgeLerp k t) :
    j = k ∧ s = t := by
  have hjk : j = k := by
    by_contra hne
    have hidx : C.edgeIdx k ≠ C.edgeIdx j := fun h' => hne (C.edgeIdx_inj hj hk h'.symm)
    apply C.edgeLerp_not_mem_edge hP j hs (C.edgeIdx_lt k) hidx
    rw [h]
    exact C.edgeLerp_mem_chainEdge k ht.1.le ht.2.le
  subst hjk
  exact ⟨rfl, Geometry.lerp_injective (C.vertex_ne_vertex_succ hP j) h⟩

/-! ### Cut parameters -/

/-- The *cut parameters* of the chain edge `k` for the submap `S`: the parameters `t ∈ (0, 1)`
of the points of the open edge lying on a chord of `S` (necessarily chord endpoints). -/
def cutSet (S : Set (Set Point)) (k : ℕ) : Set ℝ :=
  {t | t ∈ Ioo (0 : ℝ) 1 ∧ C.edgeLerp k t ∈ ⋃₀ S}

theorem cutSet_mono {S T : Set (Set Point)} (h : S ⊆ T) (k : ℕ) : C.cutSet S k ⊆ C.cutSet T k :=
  fun _ ht => ⟨ht.1, sUnion_mono h ht.2⟩

/-- A chord of `S` *arrives from the side `b`* at the point of parameter `t` of the chain
edge `k`: it passes through that point and has a point strictly on the side `b` of the line of
the edge. -/
def ChordFromSide (S : Set (Set Point)) (k : ℕ) (b : Bool) (t : ℝ) : Prop :=
  ∃ c ∈ S, C.edgeLerp k t ∈ c ∧ ∃ p ∈ c, 0 < boolSgn b * det (C.vertex k) (C.vertex (k + 1)) p

theorem not_chordFromSide_of_not_cut {S : Set (Set Point)} {k : ℕ} {b : Bool} {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) (htc : t ∉ C.cutSet S k) : ¬ C.ChordFromSide S k b t := by
  rintro ⟨c, hc, hqc, -⟩
  exact htc ⟨ht, c, hc, hqc⟩

/-! ### Side points near an open edge are free -/

/-- Near a point `q` of an open chain edge, every point off the line of the edge and off the
chords of `S` through `q` is in the free set of `S`. -/
theorem exists_ball_free (hP : C.P.Simple) {S : Set (Set Point)} (hS : S ⊆ C.chords)
    {k : ℕ} (hk : k < C.m) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    ∃ r > 0, ∀ x ∈ ball (C.edgeLerp k t) r, det (C.vertex k) (C.vertex (k + 1)) x ≠ 0 →
      (∀ c ∈ S, C.edgeLerp k t ∈ c → x ∉ c) → x ∈ C.freeOf S := by
  set i := C.edgeIdx k with hi_def
  have hi : i < C.P.n := C.edgeIdx_lt k
  set p := C.edgeLerp k t with hp
  set S' : Set (Set Point) := {c | c ∈ S ∧ p ∉ c} with hS'
  have hS'S : S' ⊆ C.chords := fun c hc => hS hc.1
  set K : Set Point := (⋃ j ∈ (Finset.range C.P.n).erase i, C.P.edge j) ∪ C.slit ∪ ⋃₀ S' ∪
    (box C.radius)ᶜ with hK
  have hKc : IsClosed K :=
    (((isClosed_biUnion_finset fun j _ => isClosed_edge C.P j).union
      (Geometry.isClosed_segment _ _)).union (C.isClosed_sUnion_of_subset_chords hS'S)).union
      (isOpen_box _).isClosed_compl
  have hpK : p ∉ K := by
    rintro (((h | h) | h) | h)
    · simp only [mem_iUnion, Finset.mem_erase, Finset.mem_range] at h
      obtain ⟨j, ⟨hji, hj⟩, hmem⟩ := h
      exact C.edgeLerp_not_mem_edge hP k ht hj hji hmem
    · exact C.edgeLerp_not_mem_slit hP hk ht h
    · obtain ⟨c, hc, hpc⟩ := h
      exact hc.2 hpc
    · exact h (C.set_subset_box (C.edgeLerp_mem_set hk ht.1.le ht.2.le))
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 hKc.isOpen_compl p hpK
  refine ⟨r, hr, fun x hx hdet hch => ?_⟩
  have hxK : x ∉ K := hsub hx
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · by_contra h
    exact hxK (Or.inr h)
  · rintro (⟨j, hj, hxj⟩ | h)
    · by_cases hji : C.edgeIdx j = i
      · have hxk : x ∈ C.chainEdge k := by
          unfold chainEdge
          rw [← hi_def, ← hji]
          exact hxj
        rw [chainEdge_eq] at hxk
        exact hdet (Geometry.det_eq_zero_of_mem_segment hxk)
      · apply hxK
        left; left; left
        simp only [mem_iUnion, Finset.mem_erase, Finset.mem_range]
        exact ⟨C.edgeIdx j, ⟨hji, C.edgeIdx_lt j⟩, hxj⟩
    · exact hxK (Or.inl (Or.inl (Or.inr h)))
  · rintro ⟨c, hc, hxc⟩
    by_cases hpc : p ∈ c
    · exact hch c hc hpc hxc
    · exact hxK (Or.inl (Or.inr ⟨c, ⟨hc, hpc⟩, hxc⟩))

/-- The side points are strictly on their side of the line of the edge. -/
theorem boolSgn_mul_det_edgeOffset_pos (hP : C.P.Simple) (k : ℕ) (b : Bool) (t : ℝ) {δ : ℝ}
    (hδ : 0 < δ) :
    0 < boolSgn b * det (C.vertex k) (C.vertex (k + 1)) (C.edgeOffset k b t δ) := by
  rw [det_edgeOffset, ← mul_assoc, ← mul_assoc, boolSgn_mul_self, one_mul]
  exact mul_pos hδ (sqLen_pos (C.vertex_ne_vertex_succ hP k))

/-- **Side points near an open chain edge are free (one side).**  Let `t ∈ (0, 1)` be a
parameter of the chain edge `k` at which no chord of `S` arrives from the side `b`.  Then there
is `ε > 0` such that every side point `edgeOffset k b t' δ` with `|t' - t| < ε` and `0 < δ < ε`
lies in the free set of `S` (in the box, off the chain, off the slit, off the chords of `S`). -/
theorem exists_free_nbhd_side (hP : C.P.Simple) {S : Set (Set Point)} (hS : S ⊆ C.chords)
    {k : ℕ} (hk : k < C.m) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (b : Bool)
    (hside : ¬ C.ChordFromSide S k b t) :
    ∃ ε > 0, ∀ t' δ : ℝ, |t' - t| < ε → 0 < δ → δ < ε → C.edgeOffset k b t' δ ∈ C.freeOf S := by
  obtain ⟨r, hr, hfree⟩ := C.exists_ball_free hP hS hk ht
  obtain ⟨ε, hε, hball⟩ := (Metric.continuousAt_iff (a := ((t, 0) : ℝ × ℝ))).1
    (C.continuous_edgeOffset k b).continuousAt r hr
  refine ⟨ε, hε, fun t' δ ht' hδ0 hδε => ?_⟩
  have hd : dist ((t', δ) : ℝ × ℝ) (t, 0) < ε := by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, abs_of_pos hδ0]
    exact max_lt ht' hδε
  have hx := hball hd
  simp only [edgeOffset_zero] at hx
  have hsgn := C.boolSgn_mul_det_edgeOffset_pos hP k b t' hδ0
  refine hfree _ hx (fun h => by rw [h, mul_zero] at hsgn; exact lt_irrefl _ hsgn) ?_
  intro c hc hqc hxc
  exact hside ⟨c, hc, hqc, _, hxc, hsgn⟩

/-- **Side points near an open chain edge are free.**  Let `t ∈ (0, 1)` be a parameter of the
chain edge `k` that is not a cut parameter of `S`.  Then there is `ε > 0` such that every side
point `edgeOffset k b t' δ` with `|t' - t| < ε` and `0 < δ < ε` lies in the free set of `S`. -/
theorem exists_free_nbhd (hP : C.P.Simple) {S : Set (Set Point)} (hS : S ⊆ C.chords)
    {k : ℕ} (hk : k < C.m) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (htc : t ∉ C.cutSet S k)
    (b : Bool) :
    ∃ ε > 0, ∀ t' δ : ℝ, |t' - t| < ε → 0 < δ → δ < ε → C.edgeOffset k b t' δ ∈ C.freeOf S :=
  C.exists_free_nbhd_side hP hS hk ht b (C.not_chordFromSide_of_not_cut ht htc)

theorem cutSet_empty (k : ℕ) : C.cutSet ∅ k = ∅ := by
  ext t
  simp [cutSet]

/-- **Side points of an open chain edge are in the domain.**  For `t ∈ (0, 1)` the side points
`edgeOffset k b t δ` lie in `dom C` for all small `δ > 0`, on either side `b` (there is no
exceptional parameter: no point of an open chain edge is on the slit or on another edge). -/
theorem eventually_edgeOffset_mem_dom (hP : C.P.Simple) {k : ℕ} (hk : k < C.m) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) (b : Bool) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), C.edgeOffset k b t δ ∈ C.dom := by
  obtain ⟨ε, hε, h⟩ := C.exists_free_nbhd hP (empty_subset _) hk ht
    (by rw [cutSet_empty]; exact fun h => h) b
  filter_upwards [Ioo_mem_nhdsGT hε] with δ hδ
  have := h t δ (by simpa using hε) hδ.1 hδ.2
  rwa [freeOf_empty] at this

/-! ### Facing a region -/

/-- The side `b` of the chain edge `k` *faces* the set `R` at the parameter `t`: the side points
`edgeOffset k b t δ` lie in `R` for all small `δ > 0`. -/
def FacesAt (k : ℕ) (b : Bool) (t : ℝ) (R : Set Point) : Prop :=
  ∀ᶠ δ in 𝓝[>] (0 : ℝ), C.edgeOffset k b t δ ∈ R

theorem FacesAt.mono {k : ℕ} {b : Bool} {t : ℝ} {R R' : Set Point} (h : C.FacesAt k b t R)
    (hRR' : R ⊆ R') : C.FacesAt k b t R' :=
  Filter.Eventually.mono h fun _ hδ => hRR' hδ

/-- **A side faces at most one region** at a given parameter. -/
theorem facesAt_unique {S : Set (Set Point)} {k : ℕ} {b : Bool} {t : ℝ} {R R' : Set Point}
    (hR : R ∈ C.regionsOf S) (hR' : R' ∈ C.regionsOf S) (h : C.FacesAt k b t R)
    (h' : C.FacesAt k b t R') : R = R' := by
  obtain ⟨δ, h1, h2⟩ := (h.and h').exists
  exact (regionsIn_eq_or_disjoint (D := C.dom) hR hR').resolve_right
    (not_disjoint_iff.2 ⟨_, h1, h2⟩)

/-- **Local constancy (one side).**  If no chord of `S` arrives at the parameter `t ∈ (0, 1)`
of the chain edge `k` from the side `b`, then that side faces some region of `S` at all
parameters near `t` (including `t`). -/
theorem exists_facesAt_nbhd_side (hP : C.P.Simple) {S : Set (Set Point)} (hS : S ⊆ C.chords)
    {k : ℕ} (hk : k < C.m) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (b : Bool)
    (hside : ¬ C.ChordFromSide S k b t) :
    ∃ R ∈ C.regionsOf S, ∃ ε > 0, ∀ t', |t' - t| < ε → C.FacesAt k b t' R := by
  obtain ⟨ε, hε, hfree⟩ := C.exists_free_nbhd_side hP hS hk ht b hside
  set f : ℝ × ℝ → Point := fun q => C.edgeOffset k b q.1 q.2 with hf
  set Q := f '' (Ioo (t - ε) (t + ε) ×ˢ Ioo 0 ε) with hQ
  have hQpre : IsPreconnected Q :=
    ((convex_Ioo _ _).prod (convex_Ioo _ _)).isPreconnected.image _
      (C.continuous_edgeOffset k b).continuousOn
  have hQfree : Q ⊆ C.freeOf S := by
    rintro _ ⟨⟨t', δ⟩, ⟨ht', hδ⟩, rfl⟩
    exact hfree t' δ (abs_sub_lt_iff.2 ⟨by linarith [ht'.2], by linarith [ht'.1]⟩) hδ.1 hδ.2
  set z := C.edgeOffset k b t (ε / 2) with hz
  have hzQ : z ∈ Q := ⟨(t, ε / 2), ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩, rfl⟩
  have hsubQ : Q ⊆ connectedComponentIn (C.freeOf S) z :=
    hQpre.subset_connectedComponentIn hzQ hQfree
  refine ⟨connectedComponentIn (C.freeOf S) z, ⟨z, hQfree hzQ, rfl⟩, ε, hε, fun t' ht' => ?_⟩
  filter_upwards [Ioo_mem_nhdsGT hε] with δ hδ
  have h1 := (abs_sub_lt_iff.1 ht').1
  have h2 := (abs_sub_lt_iff.1 ht').2
  exact hsubQ ⟨(t', δ), ⟨⟨by linarith, by linarith⟩, hδ⟩, rfl⟩

/-- **Local constancy.**  Off the cut parameters, a side faces some region of `S`, and the same
region at all nearby parameters. -/
theorem exists_facesAt_nbhd (hP : C.P.Simple) {S : Set (Set Point)} (hS : S ⊆ C.chords)
    {k : ℕ} (hk : k < C.m) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (htc : t ∉ C.cutSet S k)
    (b : Bool) :
    ∃ R ∈ C.regionsOf S, ∃ ε > 0, ∀ t', |t' - t| < ε → C.FacesAt k b t' R :=
  C.exists_facesAt_nbhd_side hP hS hk ht b (C.not_chordFromSide_of_not_cut ht htc)

/-- Off the cut parameters, a side faces some region. -/
theorem exists_facesAt (hP : C.P.Simple) {S : Set (Set Point)} (hS : S ⊆ C.chords)
    {k : ℕ} (hk : k < C.m) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (htc : t ∉ C.cutSet S k)
    (b : Bool) : ∃ R ∈ C.regionsOf S, C.FacesAt k b t R := by
  obtain ⟨R, hR, ε, hε, h⟩ := C.exists_facesAt_nbhd hP hS hk ht htc b
  exact ⟨R, hR, h t (by simpa using hε)⟩

/-- **Off the cut parameters, a side faces exactly one region.** -/
theorem existsUnique_facesAt (hP : C.P.Simple) {S : Set (Set Point)} (hS : S ⊆ C.chords)
    {k : ℕ} (hk : k < C.m) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (htc : t ∉ C.cutSet S k)
    (b : Bool) : ∃! R, R ∈ C.regionsOf S ∧ C.FacesAt k b t R := by
  obtain ⟨R, hR, h⟩ := C.exists_facesAt hP hS hk ht htc b
  exact ⟨R, ⟨hR, h⟩, fun R' ⟨hR', h'⟩ => C.facesAt_unique hR' hR h' h⟩

/-- If a side faces a region at a parameter off the cuts, it faces it at all nearby
parameters. -/
theorem facesAt_eventually (hP : C.P.Simple) {S : Set (Set Point)} (hS : S ⊆ C.chords)
    {k : ℕ} (hk : k < C.m) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (htc : t ∉ C.cutSet S k)
    {b : Bool} {R : Set Point} (hR : R ∈ C.regionsOf S) (h : C.FacesAt k b t R) :
    ∀ᶠ t' in 𝓝 t, C.FacesAt k b t' R := by
  obtain ⟨R', hR', ε, hε, h'⟩ := C.exists_facesAt_nbhd hP hS hk ht htc b
  have hRR' : R = R' := C.facesAt_unique hR hR' h (h' t (by simpa using hε))
  subst hRR'
  filter_upwards [Metric.ball_mem_nhds t hε] with t' ht'
  exact h' t' (by rwa [Metric.mem_ball, Real.dist_eq] at ht')

/-- **Constancy on cut-free intervals.**  On an open interval `(a, c) ⊆ (0, 1)` containing no
cut parameter, a side faces a single region of `S` at every parameter. -/
theorem exists_facesAt_Ioo (hP : C.P.Simple) {S : Set (Set Point)} (hS : S ⊆ C.chords)
    {k : ℕ} (hk : k < C.m) {a c : ℝ} (ha : 0 ≤ a) (hc : c ≤ 1) (hac : a < c)
    (hcut : ∀ t ∈ Ioo a c, t ∉ C.cutSet S k) (b : Bool) :
    ∃ R ∈ C.regionsOf S, ∀ t ∈ Ioo a c, C.FacesAt k b t R := by
  have hIoo : ∀ t ∈ Ioo a c, t ∈ Ioo (0 : ℝ) 1 := fun t ht =>
    ⟨lt_of_le_of_lt ha ht.1, lt_of_lt_of_le ht.2 hc⟩
  set t₀ := (a + c) / 2 with ht₀
  have ht₀I : t₀ ∈ Ioo a c := ⟨by linarith, by linarith⟩
  obtain ⟨R, hR, hR₀⟩ := C.exists_facesAt hP hS hk (hIoo t₀ ht₀I) (hcut t₀ ht₀I) b
  refine ⟨R, hR, ?_⟩
  set u := {t : ℝ | ∀ᶠ t' in 𝓝 t, C.FacesAt k b t' R} with hu
  set v := {t : ℝ | ∀ᶠ t' in 𝓝 t, ¬ C.FacesAt k b t' R} with hv
  have huo : IsOpen u := isOpen_setOfPred_eventually_nhds
  have hvo : IsOpen v := isOpen_setOfPred_eventually_nhds
  have hcover : Ioo a c ⊆ u ∪ v := by
    intro t ht
    obtain ⟨R', hR', hR'f⟩ := C.exists_facesAt hP hS hk (hIoo t ht) (hcut t ht) b
    have hev := C.facesAt_eventually hP hS hk (hIoo t ht) (hcut t ht) hR' hR'f
    by_cases hRR' : R' = R
    · subst hRR'
      exact Or.inl hev
    · right
      filter_upwards [hev] with t' ht' hfR
      exact hRR' (C.facesAt_unique hR' hR ht' hfR)
  have hsub : Ioo a c ⊆ u := by
    intro t ht
    by_contra htu
    have htv : t ∈ v := (hcover ht).resolve_left htu
    obtain ⟨s, hsI, hsu, hsv⟩ := isPreconnected_Ioo u v huo hvo hcover
      ⟨t₀, ht₀I, C.facesAt_eventually hP hS hk (hIoo t₀ ht₀I) (hcut t₀ ht₀I) hR hR₀⟩ ⟨t, ht, htv⟩
    obtain ⟨t', h1, h2⟩ := ((hsu : ∀ᶠ t' in 𝓝 s, C.FacesAt k b t' R).and
      (hsv : ∀ᶠ t' in 𝓝 s, ¬ C.FacesAt k b t' R)).exists
    exact h2 h1
  intro t ht
  exact (hsub ht : ∀ᶠ t' in 𝓝 t, C.FacesAt k b t' R).self_of_nhds

/-! ### Chord endpoints on the chain -/

/-- The cardinality of a finite union is at most the sum of the cardinalities. -/
theorem ncard_biUnion_finset_le {ι α : Type*} (T : Finset ι) (s : ι → Set α) :
    (⋃ i ∈ T, s i).ncard ≤ ∑ i ∈ T, (s i).ncard := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | insert a T haT ih =>
    rw [Finset.sum_insert haT, Finset.set_biUnion_insert]
    exact (Set.ncard_union_le _ _).trans (Nat.add_le_add_left ih _)

/-- The points of the chain on chords of `S`: the chord endpoints lying on `C`. -/
def chordEndsOn (S : Set (Set Point)) : Set Point := ⋃₀ S ∩ C.set

theorem chordEndsOn_mono {S T : Set (Set Point)} (h : S ⊆ T) :
    C.chordEndsOn S ⊆ C.chordEndsOn T :=
  fun _ hp => ⟨sUnion_mono h hp.1, hp.2⟩

/-- A chord meets the complement of the domain in at most its two endpoints. -/
theorem chord_sdiff_dom_subset {c : Set Point} (hc : c ∈ C.chords) :
    ∃ p q : Point, c \ C.dom ⊆ {p, q} := by
  obtain ⟨k, σ, hk, hσ, h, rfl⟩ := hc
  refine ⟨C.vertex k, C.chordEnd k σ, fun x hx => ?_⟩
  rcases C.mem_chordSet_cases hk hσ h hx.1 with h1 | h1 | h1
  · exact Or.inl h1
  · exact Or.inr h1
  · exact absurd h1 hx.2

theorem chord_sdiff_dom_finite {c : Set Point} (hc : c ∈ C.chords) : (c \ C.dom).Finite := by
  obtain ⟨p, q, h⟩ := C.chord_sdiff_dom_subset hc
  exact (Set.toFinite {p, q}).subset h

theorem ncard_chord_sdiff_dom_le {c : Set Point} (hc : c ∈ C.chords) : (c \ C.dom).ncard ≤ 2 := by
  obtain ⟨p, q, h⟩ := C.chord_sdiff_dom_subset hc
  calc (c \ C.dom).ncard ≤ ({p, q} : Set Point).ncard := Set.ncard_le_ncard h (Set.toFinite _)
    _ ≤ ({q} : Set Point).ncard + 1 := Set.ncard_insert_le _ _
    _ = 2 := by rw [Set.ncard_singleton]

theorem chordEndsOn_subset_biUnion {S : Set (Set Point)} (hS : S ⊆ C.chords) :
    C.chordEndsOn S ⊆ ⋃ c ∈ ((C.chords_finite.subset hS).toFinset), (c \ C.dom) := by
  rintro p ⟨⟨c, hc, hpc⟩, hpC⟩
  simp only [mem_iUnion, Set.Finite.mem_toFinset]
  exact ⟨c, hc, hpc, fun hd => C.not_mem_set_of_mem_dom hd hpC⟩

/-- There are finitely many chord endpoints on the chain. -/
theorem chordEndsOn_finite {S : Set (Set Point)} (hS : S ⊆ C.chords) :
    (C.chordEndsOn S).Finite := by
  refine Set.Finite.subset ?_ (C.chordEndsOn_subset_biUnion hS)
  exact (Finset.finite_toSet _).biUnion fun c hc =>
    C.chord_sdiff_dom_finite (hS ((Set.Finite.mem_toFinset _).1 hc))

/-- **At most two chord endpoints per chord.** -/
theorem ncard_chordEndsOn_le {S : Set (Set Point)} (hS : S ⊆ C.chords) :
    (C.chordEndsOn S).ncard ≤ 2 * S.ncard := by
  set T := (C.chords_finite.subset hS).toFinset with hT
  have hfin : (⋃ c ∈ T, (c \ C.dom)).Finite :=
    (Finset.finite_toSet _).biUnion fun c hc =>
      C.chord_sdiff_dom_finite (hS ((Set.Finite.mem_toFinset _).1 hc))
  calc (C.chordEndsOn S).ncard ≤ (⋃ c ∈ T, (c \ C.dom)).ncard :=
        Set.ncard_le_ncard (C.chordEndsOn_subset_biUnion hS) hfin
    _ ≤ ∑ c ∈ T, (c \ C.dom).ncard := ncard_biUnion_finset_le T _
    _ ≤ ∑ _c ∈ T, 2 := Finset.sum_le_sum fun c hc =>
        C.ncard_chord_sdiff_dom_le (hS ((Set.Finite.mem_toFinset _).1 hc))
    _ = 2 * S.ncard := by
        rw [Finset.sum_const, smul_eq_mul, mul_comm, hT,
          ← Set.ncard_eq_toFinset_card S (C.chords_finite.subset hS)]

/-- **Finitely many cut parameters** on each chain edge. -/
theorem cutSet_finite (hP : C.P.Simple) {S : Set (Set Point)} (hS : S ⊆ C.chords) {k : ℕ}
    (hk : k < C.m) : (C.cutSet S k).Finite := by
  have hinj : Function.Injective (C.edgeLerp k) :=
    Geometry.lerp_injective (C.vertex_ne_vertex_succ hP k)
  refine ((C.chordEndsOn_finite hS).preimage hinj.injOn).subset ?_
  intro t ht
  exact ⟨ht.2, C.edgeLerp_mem_set hk ht.1.1.le ht.1.2.le⟩

/-- The pairs `(k, t)` of a chain edge and a cut parameter on it. -/
def cutPairs (S : Set (Set Point)) : Set (ℕ × ℝ) := {x | x.1 < C.m ∧ x.2 ∈ C.cutSet S x.1}

theorem cutPairs_injOn (hP : C.P.Simple) (S : Set (Set Point)) :
    InjOn (fun x : ℕ × ℝ => C.edgeLerp x.1 x.2) (C.cutPairs S) := by
  rintro ⟨j, s⟩ ⟨hj, hs⟩ ⟨k, t⟩ ⟨hk, ht⟩ h
  obtain ⟨rfl, rfl⟩ := C.edgeLerp_injOn hP hj hk hs.1 ht.1 h
  rfl

theorem cutPairs_mapsTo (S : Set (Set Point)) {x : ℕ × ℝ} (hx : x ∈ C.cutPairs S) :
    C.edgeLerp x.1 x.2 ∈ C.chordEndsOn S :=
  ⟨hx.2.2, C.edgeLerp_mem_set hx.1 hx.2.1.1.le hx.2.1.2.le⟩

theorem cutPairs_finite (hP : C.P.Simple) {S : Set (Set Point)} (hS : S ⊆ C.chords) :
    (C.cutPairs S).Finite := by
  refine Set.Finite.of_finite_image ?_ (C.cutPairs_injOn hP S)
  exact (C.chordEndsOn_finite hS).subset (by rintro _ ⟨x, hx, rfl⟩; exact C.cutPairs_mapsTo S hx)

/-- Distinct cut parameters are distinct chord endpoints: `#cutPairs ≤ #chord endpoints`. -/
theorem ncard_cutPairs_le (hP : C.P.Simple) {S : Set (Set Point)} (hS : S ⊆ C.chords) :
    (C.cutPairs S).ncard ≤ (C.chordEndsOn S).ncard :=
  Set.ncard_le_ncard_of_injOn _ (fun _ hx => C.cutPairs_mapsTo S hx) (C.cutPairs_injOn hP S)
    (C.chordEndsOn_finite hS)

/-! ### Pieces -/

/-- The next cut parameter after `a` on the chain edge `k` (or `1` if there is none). -/
noncomputable def nextCut (S : Set (Set Point)) (k : ℕ) (a : ℝ) : ℝ :=
  sInf (insert 1 {c | c ∈ C.cutSet S k ∧ a < c})

section NextCut

variable {S : Set (Set Point)} {k : ℕ}

theorem nextCut_set_finite (hfin : (C.cutSet S k).Finite) (a : ℝ) :
    (insert (1 : ℝ) {c | c ∈ C.cutSet S k ∧ a < c}).Finite :=
  (hfin.subset fun _ hc => hc.1).insert 1

theorem nextCut_mem (hfin : (C.cutSet S k).Finite) (a : ℝ) :
    C.nextCut S k a ∈ insert (1 : ℝ) {c | c ∈ C.cutSet S k ∧ a < c} :=
  Set.Nonempty.csInf_mem ⟨1, mem_insert _ _⟩ (C.nextCut_set_finite hfin a)

theorem nextCut_le_one (hfin : (C.cutSet S k).Finite) (a : ℝ) : C.nextCut S k a ≤ 1 :=
  csInf_le (C.nextCut_set_finite hfin a).bddBelow (mem_insert _ _)

theorem nextCut_le_of_cut (hfin : (C.cutSet S k).Finite) {a c : ℝ} (hc : c ∈ C.cutSet S k)
    (hac : a < c) : C.nextCut S k a ≤ c :=
  csInf_le (C.nextCut_set_finite hfin a).bddBelow (Or.inr ⟨hc, hac⟩)

theorem lt_nextCut (hfin : (C.cutSet S k).Finite) {a : ℝ} (ha : a < 1) : a < C.nextCut S k a := by
  rcases C.nextCut_mem hfin a with h | h
  · rw [h]; exact ha
  · exact h.2

/-- Removing chords can only move the next cut further away. -/
theorem nextCut_anti {T : Set (Set Point)} (hST : S ⊆ T) (hfin : (C.cutSet T k).Finite) (a : ℝ) :
    C.nextCut T k a ≤ C.nextCut S k a :=
  csInf_le_csInf (C.nextCut_set_finite hfin a).bddBelow ⟨1, mem_insert _ _⟩
    (insert_subset_insert fun _ hc => ⟨C.cutSet_mono hST k hc.1, hc.2⟩)

end NextCut

/-- The *pieces* of the sides of the chain edges cut by the chord endpoints of `S`: a piece is
a triple `(k, b, a)` (edge `k < m`, side `b`, start parameter `a`) where `a = 0` or `a` is a cut
parameter; it covers the parameters `Ioo a (nextCut S k a)`. -/
def pieces (S : Set (Set Point)) : Set (ℕ × Bool × ℝ) :=
  {x | x.1 < C.m ∧ (x.2.2 = 0 ∨ x.2.2 ∈ C.cutSet S x.1)}

/-- The open parameter interval covered by a piece. -/
noncomputable def pieceSet (S : Set (Set Point)) (x : ℕ × Bool × ℝ) : Set ℝ :=
  Ioo x.2.2 (C.nextCut S x.1 x.2.2)

theorem pieces_mono {S T : Set (Set Point)} (h : S ⊆ T) : C.pieces S ⊆ C.pieces T := by
  rintro x ⟨hk, ha⟩
  exact ⟨hk, ha.imp_right fun h' => C.cutSet_mono h x.1 h'⟩

section PieceFacts

variable {S : Set (Set Point)} {x : ℕ × Bool × ℝ}

theorem piece_start_nonneg (hx : x ∈ C.pieces S) : 0 ≤ x.2.2 := by
  rcases hx.2 with h | h
  · rw [h]
  · exact h.1.1.le

theorem piece_start_lt_one (hx : x ∈ C.pieces S) : x.2.2 < 1 := by
  rcases hx.2 with h | h
  · rw [h]; exact one_pos
  · exact h.1.2

theorem pieceSet_subset (hP : C.P.Simple) (hS : S ⊆ C.chords) (hx : x ∈ C.pieces S) :
    C.pieceSet S x ⊆ Ioo (0 : ℝ) 1 := fun _ ht =>
  ⟨lt_of_le_of_lt (C.piece_start_nonneg hx) ht.1,
    lt_of_lt_of_le ht.2 (C.nextCut_le_one (C.cutSet_finite hP hS hx.1) _)⟩

theorem pieceSet_nonempty (hP : C.P.Simple) (hS : S ⊆ C.chords) (hx : x ∈ C.pieces S) :
    (C.pieceSet S x).Nonempty :=
  nonempty_Ioo.2 (C.lt_nextCut (C.cutSet_finite hP hS hx.1) (C.piece_start_lt_one hx))

/-- A piece contains no cut parameter. -/
theorem pieceSet_not_cut (hP : C.P.Simple) (hS : S ⊆ C.chords) (hx : x ∈ C.pieces S) {t : ℝ}
    (ht : t ∈ C.pieceSet S x) : t ∉ C.cutSet S x.1 := fun htc =>
  absurd (C.nextCut_le_of_cut (C.cutSet_finite hP hS hx.1) htc ht.1) (not_le.2 ht.2)

end PieceFacts

/-- The piece `x` faces the region `R`: at every parameter of the piece, the side of the piece
faces `R`. -/
def PieceFaces (S : Set (Set Point)) (x : ℕ × Bool × ℝ) (R : Set Point) : Prop :=
  ∀ t ∈ C.pieceSet S x, C.FacesAt x.1 x.2.1 t R

/-- **Each piece faces a region.** -/
theorem exists_pieceFaces (hP : C.P.Simple) {S : Set (Set Point)} (hS : S ⊆ C.chords)
    {x : ℕ × Bool × ℝ} (hx : x ∈ C.pieces S) : ∃ R ∈ C.regionsOf S, C.PieceFaces S x R :=
  C.exists_facesAt_Ioo hP hS hx.1 (C.piece_start_nonneg hx)
    (C.nextCut_le_one (C.cutSet_finite hP hS hx.1) _)
    (C.lt_nextCut (C.cutSet_finite hP hS hx.1) (C.piece_start_lt_one hx))
    (fun _ ht => C.pieceSet_not_cut hP hS hx ht) x.2.1

/-- **Each piece faces at most one region.** -/
theorem pieceFaces_unique (hP : C.P.Simple) {S : Set (Set Point)} (hS : S ⊆ C.chords)
    {x : ℕ × Bool × ℝ} (hx : x ∈ C.pieces S) {R R' : Set Point} (hR : R ∈ C.regionsOf S)
    (hR' : R' ∈ C.regionsOf S) (h : C.PieceFaces S x R) (h' : C.PieceFaces S x R') : R = R' := by
  obtain ⟨t, ht⟩ := C.pieceSet_nonempty hP hS hx
  exact C.facesAt_unique hR hR' (h t ht) (h' t ht)

/-- **Structure of the facing set.**  Off the cut parameters, the side `b` of the chain edge `k`
faces the region `R` at `t` iff `t` lies in a piece of that side facing `R`.  Hence the set of
parameters at which a side faces `R` is, up to the finitely many cut parameters, the union of
the intervals `Ioo a (nextCut S k a)` of the pieces facing `R` — finitely many open intervals
whose endpoints are cut parameters (chord endpoints) or the edge endpoints `0`, `1`. -/
theorem facesAt_iff_exists_piece (hP : C.P.Simple) {S : Set (Set Point)} (hS : S ⊆ C.chords)
    {k : ℕ} (hk : k < C.m) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (htc : t ∉ C.cutSet S k) (b : Bool)
    {R : Set Point} (hR : R ∈ C.regionsOf S) :
    C.FacesAt k b t R ↔
      ∃ a, (k, b, a) ∈ C.pieces S ∧ t ∈ C.pieceSet S (k, b, a) ∧ C.PieceFaces S (k, b, a) R := by
  have hfin := C.cutSet_finite hP hS hk
  constructor
  · intro hf
    set A := insert (0 : ℝ) {c | c ∈ C.cutSet S k ∧ c < t} with hA
    have hAfin : A.Finite := (hfin.subset fun _ hc => hc.1).insert 0
    set a := sSup A with ha
    have haA : a ∈ A := Set.Nonempty.csSup_mem ⟨0, mem_insert _ _⟩ hAfin
    have hmem : (k, b, a) ∈ C.pieces S := by
      refine ⟨hk, ?_⟩
      rcases haA with h | h
      · exact Or.inl h
      · exact Or.inr h.1
    have hat : a < t := by
      rcases haA with h | h
      · rw [h]; exact ht.1
      · exact h.2
    have htn : t < C.nextCut S k a := by
      rcases C.nextCut_mem hfin a with h | ⟨hc, hac⟩
      · rw [h]; exact ht.2
      · rcases lt_trichotomy (C.nextCut S k a) t with hlt | heq | hgt
        · have hle : C.nextCut S k a ≤ a := le_csSup hAfin.bddAbove (Or.inr ⟨hc, hlt⟩)
          exact absurd hac (not_lt.2 hle)
        · exact absurd (heq ▸ hc) htc
        · exact hgt
    obtain ⟨R', hR', hR'f⟩ := C.exists_pieceFaces hP hS hmem
    have htI : t ∈ C.pieceSet S (k, b, a) := ⟨hat, htn⟩
    have hRR' : R' = R := C.facesAt_unique hR' hR (hR'f t htI) hf
    exact ⟨a, hmem, htI, hRR' ▸ hR'f⟩
  · rintro ⟨a, -, htI, hfa⟩
    exact hfa t htI

/-- The start parameters of the pieces of the side `b` of edge `k` facing `R` are finitely
many. -/
theorem startsFacing_finite (hP : C.P.Simple) {S : Set (Set Point)} (hS : S ⊆ C.chords)
    {k : ℕ} (hk : k < C.m) (b : Bool) (R : Set Point) :
    {a | (k, b, a) ∈ C.pieces S ∧ C.PieceFaces S (k, b, a) R}.Finite := by
  refine ((C.cutSet_finite hP hS hk).insert 0).subset ?_
  rintro a ⟨⟨-, h⟩, -⟩
  rcases h with h | h
  · exact Or.inl h
  · exact Or.inr h

/-- **The facing set as a finite union of intervals.**  Off the cut parameters, the set of
parameters at which the side `b` of the chain edge `k` faces the region `R` is the union of the
open intervals `Ioo a (nextCut S k a)` of the (finitely many, `startsFacing_finite`) pieces facing
`R`; their endpoints are cut parameters or `0`, `1`. -/
theorem facesSet_eq (hP : C.P.Simple) {S : Set (Set Point)} (hS : S ⊆ C.chords) {k : ℕ}
    (hk : k < C.m) (b : Bool) {R : Set Point} (hR : R ∈ C.regionsOf S) :
    {t | t ∈ Ioo (0 : ℝ) 1 ∧ t ∉ C.cutSet S k ∧ C.FacesAt k b t R} =
      (⋃ a ∈ {a | (k, b, a) ∈ C.pieces S ∧ C.PieceFaces S (k, b, a) R},
        Ioo a (C.nextCut S k a)) \ C.cutSet S k := by
  ext t
  simp only [mem_ofPred_eq, Set.mem_sdiff, mem_iUnion, exists_prop]
  constructor
  · rintro ⟨ht, htc, hf⟩
    obtain ⟨a, ha, htI, hfa⟩ := (C.facesAt_iff_exists_piece hP hS hk ht htc b hR).1 hf
    exact ⟨⟨a, ⟨ha, hfa⟩, htI⟩, htc⟩
  · rintro ⟨⟨a, ⟨ha, hfa⟩, htI⟩, htc⟩
    exact ⟨C.pieceSet_subset hP hS ha htI, htc, hfa t htI⟩

/-! ### Chords arriving at a cut parameter -/

/-- **A chord arriving from the side `b` separates that side.**  If a chord of `S` arrives from
the side `b` at the point of parameter `t₀ ∈ (0, 1)` of the chain edge `k`, then, near `t₀`, the
regions faced by the side `b` before `t₀` and after `t₀` are different. -/
theorem facesAt_ne_of_chordFromSide (hP : C.P.Simple) {S : Set (Set Point)} (hS : S ⊆ C.chords)
    {k : ℕ} (hk : k < C.m) {t₀ : ℝ} (ht₀ : t₀ ∈ Ioo (0 : ℝ) 1) {b : Bool}
    (hside : C.ChordFromSide S k b t₀) :
    ∃ ε > 0, ∀ t t', t₀ - ε < t → t < t₀ → t₀ < t' → t' < t₀ + ε →
      ∀ R ∈ C.regionsOf S, ∀ R' ∈ C.regionsOf S, C.FacesAt k b t R → C.FacesAt k b t' R' →
        R ≠ R' := by
  obtain ⟨c, hc, hqc, p, hpc, hp⟩ := hside
  obtain ⟨y, a', b', hch, hceq⟩ := C.chordSystem.hchord c (hS hc)
  set u := C.vertex k with hu
  set v := C.vertex (k + 1) with hv
  set q := C.edgeLerp k t₀ with hq
  set σ := boolSgn b with hσ
  have hq1 : q.1 = u.1 + t₀ * (v.1 - u.1) := rfl
  have hq2 : q.2 = u.2 + t₀ * (v.2 - u.2) := rfl
  have hqc' := hqc
  rw [hceq] at hqc hpc
  obtain ⟨hqy, hqa, hqb⟩ := hqc
  obtain ⟨hpy, hpa, hpb⟩ := hpc
  -- `q` is an endpoint of the chord
  have hqnd : q ∉ C.dom := fun hd =>
    C.not_mem_set_of_mem_dom hd (C.edgeLerp_mem_set hk ht₀.1.le ht₀.2.le)
  have hqend : q.1 = a' ∨ q.1 = b' := by
    by_contra h
    push Not at h
    apply hqnd
    have := hch.open_mem q.1 (lt_of_le_of_ne hqa (Ne.symm h.1)) (lt_of_le_of_ne hqb h.2)
    rw [← hqy] at this
    exact this
  -- the determinant along the height of the chord
  set D1 := v.1 - u.1 with hD1
  set D2 := v.2 - u.2 with hD2
  set w := p.1 - q.1 with hw
  have hdet : ∀ x : Point, det u v x = D1 * (x.2 - u.2) - (x.1 - u.1) * D2 := fun x => rfl
  have hμ : 0 < σ * -(D2 * w) := by
    have h1 : det u v p = -(D2 * w) := by
      rw [hdet, hpy, ← hqy, hq2, hw, hq1]; ring
    rw [h1] at hp
    exact hp
  set μ := σ * -(D2 * w) with hμdef
  have hw0 : w ≠ 0 := by
    intro h
    rw [hμdef, h, mul_zero, neg_zero, mul_zero] at hμ
    exact lt_irrefl _ hμ
  have hD20 : D2 ≠ 0 := by
    intro h
    rw [hμdef, h, zero_mul, neg_zero, mul_zero] at hμ
    exact lt_irrefl _ hμ
  -- a free ball around `q`, and two free quarter-disks on the side `b`
  obtain ⟨r, hr, hfree⟩ := C.exists_ball_free hP hS hk ht₀
  set Qp : Set Point := ball q r ∩ {x | 0 < σ * det u v x} ∩ {x | q.2 < x.2} with hQp
  set Qm : Set Point := ball q r ∩ {x | 0 < σ * det u v x} ∩ {x | x.2 < q.2} with hQm
  have hQp_pre : IsPreconnected Qp :=
    (((convex_ball q r).inter (convex_det_pos u v σ)).inter (convex_snd_gt _)).isPreconnected
  have hQm_pre : IsPreconnected Qm :=
    (((convex_ball q r).inter (convex_det_pos u v σ)).inter (convex_snd_lt _)).isPreconnected
  have hQ_free : ∀ x ∈ ball q r, 0 < σ * det u v x → x.2 ≠ q.2 → x ∈ C.freeOf S := by
    intro x hxb hxs hxy
    refine hfree x hxb (fun h => by rw [h, mul_zero] at hxs; exact lt_irrefl _ hxs) ?_
    intro c' hc' hqc'' hxc'
    exact hxy (C.chords_snd_eq (hS hc') hxc' hqc'')
  have hQp_free : Qp ⊆ C.freeOf S := fun x hx =>
    hQ_free x hx.1.1 hx.1.2 (ne_of_gt (hx.2 : q.2 < x.2))
  have hQm_free : Qm ⊆ C.freeOf S := fun x hx =>
    hQ_free x hx.1.1 hx.1.2 (ne_of_lt (hx.2 : x.2 < q.2))
  -- an interior point `z` of the chord close to `q`
  have hw_abs : 0 < |w| := abs_pos.2 hw0
  set s : ℝ := min (1 / 2) (r / (2 * |w|)) with hs
  have hs0 : 0 < s := lt_min (by norm_num) (div_pos hr (by positivity))
  have hs1 : s < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hsw : s * |w| < r := by
    have h1 : s ≤ r / (2 * |w|) := min_le_right _ _
    calc s * |w| ≤ r / (2 * |w|) * |w| := by gcongr
      _ = r / 2 := by field_simp
      _ < r := by linarith
  set z : Point := (q.1 + s * w, q.2) with hz
  have hz1 : a' < z.1 ∧ z.1 < b' := by
    show a' < q.1 + s * w ∧ q.1 + s * w < b'
    rcases hqend with h | h
    · have hwpos : 0 < w := lt_of_le_of_ne (by rw [hw, h]; linarith) (Ne.symm hw0)
      have h1 : 0 < s * w := mul_pos hs0 hwpos
      have h2 : s * w < w := by nlinarith
      constructor
      · linarith
      · linarith [show p.1 = q.1 + w by rw [hw]; ring]
    · have hwneg : w < 0 := lt_of_le_of_ne (by rw [hw, h]; linarith) hw0
      have h1 : s * w < 0 := mul_neg_of_pos_of_neg hs0 hwneg
      have h2 : w < s * w := by nlinarith
      constructor
      · linarith [show p.1 = q.1 + w by rw [hw]; ring]
      · linarith
  have hzc : z ∈ c := by
    rw [hceq]
    exact ⟨hqy, hz1.1.le, hz1.2.le⟩
  have hzd : z ∈ C.dom := by
    have := hch.open_mem z.1 hz1.1 hz1.2
    rw [← hqy] at this
    exact this
  obtain ⟨ε₀, hε₀, hsep⟩ := C.chord_separates hS hc hzc hzd
  have hsμ : 0 < s * μ := mul_pos hs0 hμ
  set ε := min (ε₀ / 2) (min (r / 2) (s * μ / (2 * (|D1| + 1)))) with hεdef
  have hε0 : 0 < ε := lt_min (by linarith) (lt_min (by linarith) (div_pos hsμ (by positivity)))
  have hεε₀ : ε < ε₀ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hεr : ε < r := lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _)) (by linarith)
  have hεD : ε * |D1| < s * μ := by
    have h1 : ε ≤ s * μ / (2 * (|D1| + 1)) := (min_le_right _ _).trans (min_le_right _ _)
    have h2 : 0 ≤ |D1| := abs_nonneg _
    have h3 : s * μ / (2 * (|D1| + 1)) * |D1| < s * μ := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith
    calc ε * |D1| ≤ s * μ / (2 * (|D1| + 1)) * |D1| := by gcongr
      _ < s * μ := h3
  -- the points `z ± (0, e)` are near `q` and on the side `b`
  have hzpt : ∀ e : ℝ, |e| < r → |e| * |D1| < s * μ →
      ((z.1, z.2 + e) : Point) ∈ ball q r ∧ 0 < σ * det u v ((z.1, z.2 + e) : Point) := by
    intro e her heD
    constructor
    · rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      have e1 : z.1 - q.1 = s * w := by rw [hz]; ring
      have e2 : z.2 + e - q.2 = e := by rw [hz]; ring
      rw [e1, e2, abs_mul, abs_of_pos hs0]
      exact max_lt hsw her
    · have e3 : σ * det u v ((z.1, z.2 + e) : Point) = s * μ + σ * D1 * e := by
        rw [hdet, hμdef]
        simp only [hz]
        rw [hq1, hq2]
        ring
      rw [e3]
      have e4 : |σ * D1 * e| = |D1| * |e| := by
        rw [abs_mul, abs_mul, hσ, abs_boolSgn, one_mul]
      have e5 := neg_abs_le (σ * D1 * e)
      rw [e4] at e5
      linarith
  have hε_abs : |ε| = ε := abs_of_pos hε0
  have hzp : ((z.1, z.2 + ε) : Point) ∈ Qp := by
    obtain ⟨h1, h2⟩ := hzpt ε (by rwa [hε_abs]) (by rwa [hε_abs])
    exact ⟨⟨h1, h2⟩, show q.2 < z.2 + ε by rw [hz]; linarith⟩
  have hzm : ((z.1, z.2 - ε) : Point) ∈ Qm := by
    have heq : ((z.1, z.2 - ε) : Point) = ((z.1, z.2 + -ε) : Point) := by
      rw [sub_eq_add_neg]
    rw [heq]
    obtain ⟨h1, h2⟩ := hzpt (-ε) (by rwa [abs_neg, hε_abs]) (by rwa [abs_neg, hε_abs])
    exact ⟨⟨h1, h2⟩, show z.2 + -ε < q.2 by rw [hz]; linarith⟩
  obtain ⟨hzpf, hzmf, hne⟩ := hsep ε hε0 hεε₀
  set Rp := connectedComponentIn (C.freeOf S) ((z.1, z.2 + ε) : Point) with hRp
  set Rm := connectedComponentIn (C.freeOf S) ((z.1, z.2 - ε) : Point) with hRm
  have hQpR : Qp ⊆ Rp := hQp_pre.subset_connectedComponentIn hzp hQp_free
  have hQmR : Qm ⊆ Rm := hQm_pre.subset_connectedComponentIn hzm hQm_free
  have hRpr : Rp ∈ C.regionsOf S := ⟨_, hzpf, rfl⟩
  have hRmr : Rm ∈ C.regionsOf S := ⟨_, hzmf, rfl⟩
  -- the side points before and after `t₀`
  obtain ⟨ε₁, hε₁, hball⟩ := (Metric.continuousAt_iff (a := ((t₀, 0) : ℝ × ℝ))).1
    (C.continuous_edgeOffset k b).continuousAt r hr
  have hside_pt : ∀ t, |t - t₀| < ε₁ → t ≠ t₀ → ∀ R ∈ C.regionsOf S, C.FacesAt k b t R →
      (0 < (t - t₀) * D2 → R = Rp) ∧ ((t - t₀) * D2 < 0 → R = Rm) := by
    intro t ht htne R hR hf
    set η := (t - t₀) * D2 with hη
    have hη0 : η ≠ 0 := mul_ne_zero (sub_ne_zero.2 htne) hD20
    have hpos : 0 < min ε₁ (|η| / (|D1| + 1)) :=
      lt_min hε₁ (div_pos (abs_pos.2 hη0) (by positivity))
    obtain ⟨δ, hδR, hδ⟩ := (hf.and (Ioo_mem_nhdsGT hpos)).exists
    have hδ0 : 0 < δ := hδ.1
    have hδ1 : δ < ε₁ := lt_of_lt_of_le hδ.2 (min_le_left _ _)
    have hδ2 : δ < |η| / (|D1| + 1) := lt_of_lt_of_le hδ.2 (min_le_right _ _)
    set x := C.edgeOffset k b t δ with hx
    have hxb : x ∈ ball q r := by
      have hd : dist ((t, δ) : ℝ × ℝ) (t₀, 0) < ε₁ := by
        rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, abs_of_pos hδ0]
        exact max_lt ht hδ1
      have := hball hd
      simp only [edgeOffset_zero] at this
      exact this
    have hxs : 0 < σ * det u v x := C.boolSgn_mul_det_edgeOffset_pos hP k b t hδ0
    have hxh : x.2 - q.2 = η + σ * δ * D1 := by
      rw [hx, edgeOffset_eq, hq2, hη]
      ring
    have hsmall : |σ * δ * D1| < |η| := by
      rw [abs_mul, abs_mul, hσ, abs_boolSgn, one_mul, abs_of_pos hδ0]
      have h1 : δ * (|D1| + 1) < |η| := by
        rwa [lt_div_iff₀ (by positivity)] at hδ2
      nlinarith [abs_nonneg D1]
    have hl := neg_abs_le (σ * δ * D1)
    have hr' := le_abs_self (σ * δ * D1)
    constructor
    · intro hηp
      rw [abs_of_pos hηp] at hsmall
      have hxQ : x ∈ Qp := ⟨⟨hxb, hxs⟩, show q.2 < x.2 by linarith⟩
      exact (regionsIn_eq_or_disjoint (D := C.dom) hR hRpr).resolve_right
        (not_disjoint_iff.2 ⟨x, hδR, hQpR hxQ⟩)
    · intro hηn
      rw [abs_of_neg hηn] at hsmall
      have hxQ : x ∈ Qm := ⟨⟨hxb, hxs⟩, show x.2 < q.2 by linarith⟩
      exact (regionsIn_eq_or_disjoint (D := C.dom) hR hRmr).resolve_right
        (not_disjoint_iff.2 ⟨x, hδR, hQmR hxQ⟩)
  refine ⟨ε₁, hε₁, fun t t' h1 h2 h3 h4 R hR R' hR' hf hf' => ?_⟩
  have ht_abs : |t - t₀| < ε₁ := abs_sub_lt_iff.2 ⟨by linarith, by linarith⟩
  have ht'_abs : |t' - t₀| < ε₁ := abs_sub_lt_iff.2 ⟨by linarith, by linarith⟩
  obtain ⟨hA1, hA2⟩ := hside_pt t ht_abs h2.ne R hR hf
  obtain ⟨hB1, hB2⟩ := hside_pt t' ht'_abs h3.ne' R' hR' hf'
  rcases lt_or_gt_of_ne hD20 with hneg | hposD
  · rw [hA1 (mul_pos_of_neg_of_neg (by linarith) hneg),
      hB2 (mul_neg_of_pos_of_neg (by linarith) hneg)]
    exact hne
  · rw [hA2 (mul_neg_of_neg_of_pos (by linarith) hposD), hB1 (mul_pos (by linarith) hposD)]
    exact hne.symm

/-- **Consecutive pieces of a side across a cut parameter.**  Let `x = (k, b, a)` be a piece
whose next cut parameter `t₀ = nextCut S k a` is `< 1`, so that `(k, b, t₀)` is the following
piece of the same side.  If `x` faces `R` and the following piece faces `R'`, then `R = R'`
**iff no chord of `S` arrives at `t₀` from the side `b`**: the two pieces belong to the same arc
exactly when no chord separates them (Chazelle p. 494: "an arc never contains any chord"). -/
theorem pieceFaces_next_iff (hP : C.P.Simple) {S : Set (Set Point)} (hS : S ⊆ C.chords)
    {x : ℕ × Bool × ℝ} (hx : x ∈ C.pieces S) (hlt : C.nextCut S x.1 x.2.2 < 1)
    {R R' : Set Point} (hR : R ∈ C.regionsOf S) (hR' : R' ∈ C.regionsOf S)
    (hf : C.PieceFaces S x R) (hf' : C.PieceFaces S (x.1, x.2.1, C.nextCut S x.1 x.2.2) R') :
    R = R' ↔ ¬ C.ChordFromSide S x.1 x.2.1 (C.nextCut S x.1 x.2.2) := by
  obtain ⟨k, b, a⟩ := x
  simp only at hlt hf' ⊢
  have hk : k < C.m := hx.1
  have hfin := C.cutSet_finite hP hS hk
  set t₀ := C.nextCut S k a with ht₀
  have hat₀ : a < t₀ := C.lt_nextCut hfin (C.piece_start_lt_one hx)
  have ht₀cut : t₀ ∈ C.cutSet S k := by
    rcases C.nextCut_mem hfin a with h | h
    · exact absurd h (ne_of_lt hlt)
    · exact h.1
  have ht₀I : t₀ ∈ Ioo (0 : ℝ) 1 := ht₀cut.1
  have hy : (k, b, t₀) ∈ C.pieces S := ⟨hk, Or.inr ht₀cut⟩
  set t₁ := C.nextCut S k t₀ with ht₁
  have ht₀t₁ : t₀ < t₁ := C.lt_nextCut hfin ht₀I.2
  -- parameters just before and just after `t₀`
  have hbefore : ∀ ε > 0, ∃ t, t₀ - ε < t ∧ t ∈ C.pieceSet S (k, b, a) := fun ε hε =>
    ⟨max (t₀ - ε / 2) ((a + t₀) / 2), by
      constructor
      · exact lt_of_lt_of_le (by linarith) (le_max_left _ _)
      · exact ⟨lt_of_lt_of_le (by linarith) (le_max_right _ _),
          max_lt (by linarith) (by linarith)⟩⟩
  have hafter : ∀ ε > 0, ∃ t', t' < t₀ + ε ∧ t' ∈ C.pieceSet S (k, b, t₀) := fun ε hε =>
    ⟨min (t₀ + ε / 2) ((t₀ + t₁) / 2), by
      constructor
      · exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
      · exact ⟨lt_min (by linarith) (by linarith),
          lt_of_le_of_lt (min_le_right _ _) (by linarith)⟩⟩
  constructor
  · rintro rfl hside
    obtain ⟨ε, hε, hsep⟩ := C.facesAt_ne_of_chordFromSide hP hS hk ht₀I hside
    obtain ⟨t, ht1, ht2⟩ := hbefore ε hε
    obtain ⟨t', ht1', ht2'⟩ := hafter ε hε
    exact hsep t t' ht1 ht2.2 ht2'.1 ht1' R hR R hR' (hf t ht2) (hf' t' ht2') rfl
  · intro hns
    obtain ⟨R'', hR'', ε, hε, hnear⟩ := C.exists_facesAt_nbhd_side hP hS hk ht₀I b hns
    obtain ⟨t, ht1, ht2⟩ := hbefore ε hε
    obtain ⟨t', ht1', ht2'⟩ := hafter ε hε
    have e1 : R = R'' := C.facesAt_unique hR hR'' (hf t ht2)
      (hnear t (abs_sub_lt_iff.2 ⟨by linarith [ht2.2], by linarith⟩))
    have e2 : R' = R'' := C.facesAt_unique hR' hR'' (hf' t' ht2')
      (hnear t' (abs_sub_lt_iff.2 ⟨by linarith, by linarith [ht2'.1]⟩))
    rw [e1, e2]

/-! ### Incidences and their number -/

/-- The *incidences* of the submap `S`: pairs `(R, x)` of a region of `S` and a piece facing
it. -/
def incidences (S : Set (Set Point)) : Set (Set Point × (ℕ × Bool × ℝ)) :=
  {y | y.2 ∈ C.pieces S ∧ y.1 ∈ C.regionsOf S ∧ C.PieceFaces S y.2 y.1}

/-- Every piece is in exactly one incidence: `#incidences = #pieces`. -/
theorem ncard_incidences_eq (hP : C.P.Simple) {S : Set (Set Point)} (hS : S ⊆ C.chords) :
    (C.incidences S).ncard = (C.pieces S).ncard := by
  have hinj : InjOn Prod.snd (C.incidences S) := by
    rintro ⟨R, x⟩ ⟨hx, hR, hf⟩ ⟨R', x'⟩ ⟨-, hR', hf'⟩ (h : x = x')
    subst h
    have := C.pieceFaces_unique hP hS (x := x) hx (R := R) (R' := R') hR hR' hf hf'
    rw [this]
  have himg : Prod.snd '' C.incidences S = C.pieces S := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hy.1
    · intro hx
      obtain ⟨R, hR, hf⟩ := C.exists_pieceFaces hP hS hx
      exact ⟨(R, x), ⟨hx, hR, hf⟩, rfl⟩
  rw [← himg, hinj.ncard_image]

/-- **Counting pieces**: every side of every chain edge has one piece more than it has cut
parameters, so `#pieces ≤ 2 m + 2 #cutPairs`. -/
theorem ncard_pieces_le_cutPairs (hP : C.P.Simple) {S : Set (Set Point)} (hS : S ⊆ C.chords) :
    (C.pieces S).ncard ≤ 2 * C.m + 2 * (C.cutPairs S).ncard := by
  set A : Set (ℕ × Bool × ℝ) := (fun kb : ℕ × Bool => (kb.1, kb.2, (0 : ℝ))) ''
    ((↑(Finset.range C.m) : Set ℕ) ×ˢ (univ : Set Bool)) with hA
  set B : Set (ℕ × Bool × ℝ) := (fun y : (ℕ × ℝ) × Bool => (y.1.1, y.2, y.1.2)) ''
    (C.cutPairs S ×ˢ (univ : Set Bool)) with hB
  have hsub : C.pieces S ⊆ A ∪ B := by
    rintro ⟨k, b, a⟩ ⟨hk, h | h⟩
    · left
      exact ⟨(k, b), ⟨by simpa using hk, mem_univ _⟩, by simp only at h; rw [h]⟩
    · right
      exact ⟨((k, a), b), ⟨⟨hk, h⟩, mem_univ _⟩, rfl⟩
  have hAc : A.ncard = C.m * 2 := by
    rw [hA, Set.ncard_image_of_injective _ (by
      rintro ⟨k, b⟩ ⟨k', b'⟩ h
      simp only [Prod.mk.injEq] at h
      rw [h.1, h.2.1]), Set.ncard_prod, Set.ncard_coe_finset, Finset.card_range,
      Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_bool]
  have hBc : B.ncard = (C.cutPairs S).ncard * 2 := by
    rw [hB, Set.ncard_image_of_injective _ (by
      rintro ⟨⟨k, a⟩, b⟩ ⟨⟨k', a'⟩, b'⟩ h
      simp only [Prod.mk.injEq] at h
      rw [h.1, h.2.1, h.2.2]), Set.ncard_prod, Set.ncard_univ, Nat.card_eq_fintype_card,
      Fintype.card_bool]
  have hAfin : A.Finite := ((Finset.finite_toSet _).prod (Set.toFinite _)).image _
  have hBfin : B.Finite := ((C.cutPairs_finite hP hS).prod (Set.toFinite _)).image _
  calc (C.pieces S).ncard ≤ (A ∪ B).ncard := Set.ncard_le_ncard hsub (hAfin.union hBfin)
    _ ≤ A.ncard + B.ncard := Set.ncard_union_le _ _
    _ = 2 * C.m + 2 * (C.cutPairs S).ncard := by rw [hAc, hBc]; ring

/-- The pieces are finitely many. -/
theorem pieces_finite (hP : C.P.Simple) {S : Set (Set Point)} (hS : S ⊆ C.chords) :
    (C.pieces S).Finite := by
  refine Set.Finite.subset (s := (fun kb : ℕ × Bool => (kb.1, kb.2, (0 : ℝ))) ''
      ((↑(Finset.range C.m) : Set ℕ) ×ˢ (univ : Set Bool)) ∪
    (fun y : (ℕ × ℝ) × Bool => (y.1.1, y.2, y.1.2)) '' (C.cutPairs S ×ˢ (univ : Set Bool)))
    ((((Finset.finite_toSet _).prod (Set.toFinite _)).image _).union
      (((C.cutPairs_finite hP hS).prod (Set.toFinite _)).image _)) ?_
  rintro ⟨k, b, a⟩ ⟨hk, h | h⟩
  · left
    exact ⟨(k, b), ⟨by simpa using hk, mem_univ _⟩, by simp only at h; rw [h]⟩
  · right
    exact ⟨((k, a), b), ⟨⟨hk, h⟩, mem_univ _⟩, rfl⟩

/-- **`#pieces ≤ 2 m + 2 #(chord endpoints on C)`.** -/
theorem ncard_pieces_le (hP : C.P.Simple) {S : Set (Set Point)} (hS : S ⊆ C.chords) :
    (C.pieces S).ncard ≤ 2 * C.m + 2 * (C.chordEndsOn S).ncard :=
  (C.ncard_pieces_le_cutPairs hP hS).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_left 2 (C.ncard_cutPairs_le hP hS)) _)

/-- **`#incidences ≤ 2 m + 2 #(chord endpoints on C)`.** -/
theorem ncard_incidences_le_chordEnds (hP : C.P.Simple) {S : Set (Set Point)}
    (hS : S ⊆ C.chords) :
    (C.incidences S).ncard ≤ 2 * C.m + 2 * (C.chordEndsOn S).ncard := by
  rw [C.ncard_incidences_eq hP hS]
  exact C.ncard_pieces_le hP hS

/-- **The number of incidences is at most `2 m + 4 |S|`.**  Each of the `2 m` sides of the
chain edges starts one piece, each chord endpoint on the relative interior of an edge splits
the pieces of the two sides of that edge, and a chord has two endpoints. -/
theorem ncard_incidences_le (hP : C.P.Simple) {S : Set (Set Point)} (hS : S ⊆ C.chords) :
    (C.incidences S).ncard ≤ 2 * C.m + 4 * S.ncard := by
  rw [C.ncard_incidences_eq hP hS]
  have h1 := C.ncard_pieces_le hP hS
  have h2 := C.ncard_chordEndsOn_le hS
  omega

end

end Chazelle.Chain
