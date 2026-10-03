module

public import Chazelle.Visibility.Ray
public import Chazelle.Existence.Convex
public import Mathlib.Data.Set.Card

/-!
# Vertex chords of the horizontal visibility map

At a vertex `v = P.vtx i` and for a horizontal direction `σ ∈ {1, -1}` (`1` = right, `-1` =
left), the points `rayPt v σ t = (v.1 + σ t, v.2)` for all small `t > 0` are

* all interior (`DirInterior P i σ`), or
* all exterior (`DirExterior P i σ`), or
* all on the boundary (`DirBoundary P i σ`: an incident edge is horizontal and leaves `v` in
  direction `σ`),

and exactly one of the three holds (`dir_trichotomy`, `dirInterior_not_dirExterior`, ...).  The
third case is checkable with arithmetic (`dirBoundary_iff`).

When `DirInterior P i σ` holds, the **chord** of `v` in direction `σ` is the closed horizontal
segment from `v` to the first boundary point `chordEnd P i σ` of the open ray
(`chordParam P i σ = hitParam P (P.vtx i) σ`, see `Ray.lean`):

* `chord_spec`: `0 < chordParam`, `chordEnd ∈ P.boundary`, the open chord is interior;
* `chordParam_eq_of_first`: it is the unique such parameter;
* `chordEnd_vertex_or_unique_edge`: the far endpoint is a vertex or an interior point of a
  unique edge;
* `chordSet_inter`: **two chords are equal or meet only in endpoints of both**;
* `chords_ncard_le`: there are at most `2 n` chords.

The disjointness statement is proved for abstract horizontal chords (`IsHChord`: a horizontal
segment with boundary endpoints and interior open part, `hchord_inter`) and then transported to
`chordSet` through `chordSet_eq_hseg`.
-/

namespace Chazelle.Visibility

@[expose] public section

open Set Filter Topology Metric
open Chazelle.Jordan

/-! ### The three local possibilities at a vertex -/

/-- The points just after `vtx i` in horizontal direction `σ` are interior. -/
def DirInterior (P : Polygon) (i : ℕ) (σ : ℝ) : Prop :=
  ∀ᶠ t in 𝓝[>] (0 : ℝ), rayPt (P.vtx i) σ t ∈ P.filled \ P.boundary

/-- The points just after `vtx i` in horizontal direction `σ` are exterior. -/
def DirExterior (P : Polygon) (i : ℕ) (σ : ℝ) : Prop :=
  ∀ᶠ t in 𝓝[>] (0 : ℝ), rayPt (P.vtx i) σ t ∈ P.filledᶜ

/-- The points just after `vtx i` in horizontal direction `σ` are on the boundary. -/
def DirBoundary (P : Polygon) (i : ℕ) (σ : ℝ) : Prop :=
  ∀ᶠ t in 𝓝[>] (0 : ℝ), rayPt (P.vtx i) σ t ∈ P.boundary

/-- The right direction at vertex `i` is locally interior. -/
abbrev RightInterior (P : Polygon) (i : ℕ) : Prop := DirInterior P i 1

/-- The left direction at vertex `i` is locally interior. -/
abbrev LeftInterior (P : Polygon) (i : ℕ) : Prop := DirInterior P i (-1)

theorem dirInterior_not_dirExterior {P : Polygon} {i : ℕ} {σ : ℝ} (h1 : DirInterior P i σ)
    (h2 : DirExterior P i σ) : False := by
  obtain ⟨t, ht1, ht2⟩ := (h1.and h2).exists
  exact ht2 ht1.1

theorem dirInterior_not_dirBoundary {P : Polygon} {i : ℕ} {σ : ℝ} (h1 : DirInterior P i σ)
    (h2 : DirBoundary P i σ) : False := by
  obtain ⟨t, ht1, ht2⟩ := (h1.and h2).exists
  exact ht1.2 ht2

theorem dirExterior_not_dirBoundary {P : Polygon} {i : ℕ} {σ : ℝ} (h1 : DirExterior P i σ)
    (h2 : DirBoundary P i σ) : False := by
  obtain ⟨t, ht1, ht2⟩ := (h1.and h2).exists
  exact ht1 (boundary_subset_filled P ht2)

/-- A locally interior direction is nonzero. -/
theorem DirInterior.ne_zero {P : Polygon} {i : ℕ} {σ : ℝ} (hi : i < P.n)
    (h : DirInterior P i σ) : σ ≠ 0 := by
  rintro rfl
  obtain ⟨t, ht⟩ := h.exists
  apply ht.2
  simp only [rayPt, zero_mul, add_zero]
  exact ⟨i, hi, Geometry.left_mem_segment _ _⟩

/-- The points of the open ray from `v` in direction `σ = ±1` on a segment `v c`: only when
`c` is at the height of `v` on the side `σ`. -/
theorem rayPt_not_mem_segment {v c : Point} {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (h : ¬ (c.2 = v.2 ∧ 0 < σ * (c.1 - v.1))) {t : ℝ} (ht : 0 < t) :
    rayPt v σ t ∉ Chazelle.segment v c := by
  rintro ⟨s, hs0, hs1, hs⟩
  have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  rw [Geometry.point_ext_iff] at hs
  simp only [rayPt_fst, rayPt_snd] at hs
  obtain ⟨h1, h2⟩ := hs
  have hs0' : s ≠ 0 := by
    rintro rfl
    have : σ * t = 0 := by linarith
    rcases hσ with rfl | rfl <;> linarith
  have hc2 : c.2 = v.2 := by
    have : s * (c.2 - v.2) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hs0'
    · linarith
  apply h
  refine ⟨hc2, ?_⟩
  have hs0'' : 0 < s := lt_of_le_of_ne hs0 (Ne.symm hs0')
  have e : σ * t = s * (c.1 - v.1) := by linarith
  have ht' : t = s * (σ * (c.1 - v.1)) := by
    calc t = (σ * σ) * t := by rw [hσ2, one_mul]
      _ = σ * (s * (c.1 - v.1)) := by rw [mul_assoc, e]
      _ = s * (σ * (c.1 - v.1)) := by ring
  by_contra hneg
  push Not at hneg
  have := mul_nonpos_of_nonneg_of_nonpos hs0''.le hneg
  linarith

/-- When `c` is at the height of `v` on the side `σ = ±1`, the initial part of the ray lies on
the segment `v c`. -/
theorem rayPt_mem_segment {v c : Point} {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (h : c.2 = v.2 ∧ 0 < σ * (c.1 - v.1)) {t : ℝ} (ht0 : 0 < t) (ht : t ≤ σ * (c.1 - v.1)) :
    rayPt v σ t ∈ Chazelle.segment v c := by
  have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  refine ⟨t / (σ * (c.1 - v.1)), div_nonneg ht0.le h.2.le, (div_le_one h.2).2 ht, ?_⟩
  rw [Geometry.point_ext_iff]
  simp only [rayPt_fst, rayPt_snd]
  constructor
  · have hc : c.1 - v.1 ≠ 0 := by
      intro h0; rw [h0, mul_zero] at h; exact lt_irrefl _ h.2
    rcases hσ with rfl | rfl
    · rw [one_mul, one_mul, div_mul_cancel₀ _ hc]
    · rw [neg_one_mul, neg_one_mul, div_neg, neg_mul, div_mul_cancel₀ _ hc]
  · rw [h.1]; ring

/-- The outgoing edge is horizontal in direction `σ`: the direction is along the boundary. -/
theorem dirBoundary_of_succ {P : Polygon} {i : ℕ} (hi : i < P.n) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (h : (P.vtx ((i + 1) % P.n)).2 = (P.vtx i).2 ∧
      0 < σ * ((P.vtx ((i + 1) % P.n)).1 - (P.vtx i).1)) : DirBoundary P i σ := by
  unfold DirBoundary
  filter_upwards [Ioo_mem_nhdsGT h.2] with t ht
  exact ⟨i, hi, rayPt_mem_segment hσ h ht.1 ht.2.le⟩

/-- The incoming edge is horizontal in direction `σ`: the direction is along the boundary. -/
theorem dirBoundary_of_prev {P : Polygon} {i : ℕ} (hi : i < P.n) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (h : (P.vtx (prevIdx P i)).2 = (P.vtx i).2 ∧
      0 < σ * ((P.vtx (prevIdx P i)).1 - (P.vtx i).1)) : DirBoundary P i σ := by
  unfold DirBoundary
  filter_upwards [Ioo_mem_nhdsGT h.2] with t ht
  refine ⟨prevIdx P i, prevIdx_lt P hi, ?_⟩
  rw [edge_prevIdx P hi, Geometry.segment_comm]
  exact rayPt_mem_segment hσ h ht.1 ht.2.le

/-- If neither incident edge is horizontal in direction `σ`, the initial part of the ray avoids
the boundary. -/
theorem eventually_not_mem_boundary {P : Polygon} (hP : P.Simple) {i : ℕ} (hi : i < P.n) {σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1)
    (hb : ¬ ((P.vtx ((i + 1) % P.n)).2 = (P.vtx i).2 ∧
      0 < σ * ((P.vtx ((i + 1) % P.n)).1 - (P.vtx i).1)))
    (ha : ¬ ((P.vtx (prevIdx P i)).2 = (P.vtx i).2 ∧
      0 < σ * ((P.vtx (prevIdx P i)).1 - (P.vtx i).1))) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), rayPt (P.vtx i) σ t ∉ P.boundary := by
  obtain ⟨r, hr, hball⟩ := Existence.boundary_near_vtx hP hi
  filter_upwards [Ioo_mem_nhdsGT hr] with t ht hmem
  have hin : rayPt (P.vtx i) σ t ∈ ball (P.vtx i) r := by
    rw [mem_ball_iff_abs]
    simp only [rayPt_fst, rayPt_snd, add_sub_cancel_left, sub_self, abs_zero]
    refine ⟨?_, hr⟩
    rw [abs_mul, abs_of_pos ht.1]
    rcases hσ with rfl | rfl <;> simp [ht.2]
  rcases hball _ hin hmem with h | h
  · rw [Geometry.segment_comm] at h
    exact rayPt_not_mem_segment hσ ha ht.1 h
  · exact rayPt_not_mem_segment hσ hb ht.1 h

/-- If the initial part of the ray avoids the boundary, it is entirely interior or entirely
exterior. -/
theorem dirInterior_or_dirExterior_of {P : Polygon} (hP : P.Simple) {i : ℕ} {σ : ℝ}
    (h : ∀ᶠ t in 𝓝[>] (0 : ℝ), rayPt (P.vtx i) σ t ∉ P.boundary) :
    DirInterior P i σ ∨ DirExterior P i σ := by
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 h
  rw [mem_Ioi] at hu
  have hIb : ∀ t ∈ Ioo (0 : ℝ) u, rayPt (P.vtx i) σ t ∉ P.boundary := fun t ht => hsub ht
  have hmid : u / 2 ∈ Ioo (0 : ℝ) u := ⟨by linarith, by linarith⟩
  by_cases hf : rayPt (P.vtx i) σ (u / 2) ∈ P.filled
  · left
    unfold DirInterior
    filter_upwards [Ioo_mem_nhdsGT hu] with t ht
    exact rayPt_mem_interior_of_isPreconnected hP isPreconnected_Ioo hIb hmid ⟨hf, hIb _ hmid⟩ t ht
  · right
    unfold DirExterior
    filter_upwards [Ioo_mem_nhdsGT hu] with t ht
    intro hft
    apply hf
    have himg : IsPreconnected (rayPt (P.vtx i) σ '' Ioo 0 u) :=
      isPreconnected_Ioo.image _ (continuous_rayPt _ σ).continuousOn
    have hsub' : rayPt (P.vtx i) σ '' Ioo 0 u ⊆ P.boundaryᶜ := by
      rintro _ ⟨s, hs, rfl⟩; exact hIb s hs
    have hpar := parity_eq_of_isPreconnected P himg hsub' (mem_image_of_mem _ ht)
      (mem_image_of_mem _ hmid)
    rw [mem_filled_iff hP (hIb _ hmid), ← hpar, ← mem_filled_iff hP (hIb _ ht)]
    exact hft

/-- **Trichotomy at a vertex.**  In each horizontal direction `σ = ±1`, the points just after a
vertex are all interior, all exterior, or all on the boundary. -/
theorem dir_trichotomy {P : Polygon} (hP : P.Simple) {i : ℕ} (hi : i < P.n) {σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) :
    DirInterior P i σ ∨ DirExterior P i σ ∨ DirBoundary P i σ := by
  by_cases hb : (P.vtx ((i + 1) % P.n)).2 = (P.vtx i).2 ∧
      0 < σ * ((P.vtx ((i + 1) % P.n)).1 - (P.vtx i).1)
  · exact Or.inr (Or.inr (dirBoundary_of_succ hi hσ hb))
  by_cases ha : (P.vtx (prevIdx P i)).2 = (P.vtx i).2 ∧
      0 < σ * ((P.vtx (prevIdx P i)).1 - (P.vtx i).1)
  · exact Or.inr (Or.inr (dirBoundary_of_prev hi hσ ha))
  rcases dirInterior_or_dirExterior_of hP (eventually_not_mem_boundary hP hi hσ hb ha) with h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)

/-- **Arithmetic characterisation of `DirBoundary`.**  The direction `σ = ±1` at vertex `i` is
along the boundary iff one of the two incident edges is horizontal and leaves the vertex in
direction `σ`. -/
theorem dirBoundary_iff {P : Polygon} (hP : P.Simple) {i : ℕ} (hi : i < P.n) {σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) :
    DirBoundary P i σ ↔
      ((P.vtx ((i + 1) % P.n)).2 = (P.vtx i).2 ∧
          0 < σ * ((P.vtx ((i + 1) % P.n)).1 - (P.vtx i).1)) ∨
      ((P.vtx (prevIdx P i)).2 = (P.vtx i).2 ∧
          0 < σ * ((P.vtx (prevIdx P i)).1 - (P.vtx i).1)) := by
  constructor
  · intro h
    by_contra hnot
    push Not at hnot
    have hb : ¬ ((P.vtx ((i + 1) % P.n)).2 = (P.vtx i).2 ∧
        0 < σ * ((P.vtx ((i + 1) % P.n)).1 - (P.vtx i).1)) :=
      fun h' => absurd h'.2 (not_lt.2 (hnot.1 h'.1))
    have ha : ¬ ((P.vtx (prevIdx P i)).2 = (P.vtx i).2 ∧
        0 < σ * ((P.vtx (prevIdx P i)).1 - (P.vtx i).1)) :=
      fun h' => absurd h'.2 (not_lt.2 (hnot.2 h'.1))
    obtain ⟨t, ht1, ht2⟩ := (h.and (eventually_not_mem_boundary hP hi hσ hb ha)).exists
    exact ht2 ht1
  · rintro (h | h)
    · exact dirBoundary_of_succ hi hσ h
    · exact dirBoundary_of_prev hi hσ h

/-- A direction that is not along the boundary is interior or exterior. -/
theorem dirInterior_or_dirExterior {P : Polygon} (hP : P.Simple) {i : ℕ} (hi : i < P.n) {σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) (h : ¬ DirBoundary P i σ) : DirInterior P i σ ∨ DirExterior P i σ := by
  rcases dir_trichotomy hP hi hσ with h' | h' | h'
  · exact Or.inl h'
  · exact Or.inr h'
  · exact absurd h' h

/-! ### The chord -/

/-- The parameter of the far endpoint of the chord of vertex `i` in direction `σ`. -/
noncomputable def chordParam (P : Polygon) (i : ℕ) (σ : ℝ) : ℝ := hitParam P (P.vtx i) σ

/-- The far endpoint of the chord of vertex `i` in direction `σ`. -/
noncomputable def chordEnd (P : Polygon) (i : ℕ) (σ : ℝ) : Point :=
  rayPt (P.vtx i) σ (chordParam P i σ)

/-- The closed chord of vertex `i` in direction `σ`. -/
noncomputable def chordSet (P : Polygon) (i : ℕ) (σ : ℝ) : Set Point :=
  Chazelle.segment (P.vtx i) (chordEnd P i σ)

/-- The open chord: the chord without its two endpoints. -/
noncomputable def openChordSet (P : Polygon) (i : ℕ) (σ : ℝ) : Set Point :=
  rayPt (P.vtx i) σ '' Ioo 0 (chordParam P i σ)

@[simp] theorem chordEnd_fst (P : Polygon) (i : ℕ) (σ : ℝ) :
    (chordEnd P i σ).1 = (P.vtx i).1 + σ * chordParam P i σ := rfl

@[simp] theorem chordEnd_snd (P : Polygon) (i : ℕ) (σ : ℝ) : (chordEnd P i σ).2 = (P.vtx i).2 :=
  rfl

/-- **The chord exists.**  When direction `σ` at vertex `i` is locally interior: the chord
parameter is positive, the far endpoint is on the boundary, and every point of the open chord
is interior. -/
theorem chord_spec {P : Polygon} (hP : P.Simple) {i : ℕ} (hi : i < P.n) {σ : ℝ}
    (h : DirInterior P i σ) :
    0 < chordParam P i σ ∧ chordEnd P i σ ∈ P.boundary ∧
      ∀ t, 0 < t → t < chordParam P i σ → rayPt (P.vtx i) σ t ∈ P.filled \ P.boundary := by
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 h
  rw [mem_Ioi] at hu
  obtain ⟨h1, h2, h3⟩ := hit_of_initial hP (h.ne_zero hi) hu (fun t ht1 ht2 => hsub ⟨ht1, ht2⟩)
  exact ⟨lt_of_lt_of_le hu h1, h2, h3⟩

theorem chordParam_pos {P : Polygon} (hP : P.Simple) {i : ℕ} (hi : i < P.n) {σ : ℝ}
    (h : DirInterior P i σ) : 0 < chordParam P i σ :=
  (chord_spec hP hi h).1

theorem chordEnd_mem_boundary {P : Polygon} (hP : P.Simple) {i : ℕ} (hi : i < P.n) {σ : ℝ}
    (h : DirInterior P i σ) : chordEnd P i σ ∈ P.boundary :=
  (chord_spec hP hi h).2.1

/-- The open chord is interior. -/
theorem openChordSet_subset_interior {P : Polygon} (hP : P.Simple) {i : ℕ} (hi : i < P.n) {σ : ℝ}
    (h : DirInterior P i σ) : openChordSet P i σ ⊆ P.filled \ P.boundary := by
  rintro _ ⟨t, ht, rfl⟩
  exact (chord_spec hP hi h).2.2 t ht.1 ht.2

/-- The far endpoint is not the vertex. -/
theorem chordEnd_ne_vtx {P : Polygon} (hP : P.Simple) {i : ℕ} (hi : i < P.n) {σ : ℝ}
    (h : DirInterior P i σ) : chordEnd P i σ ≠ P.vtx i := by
  intro heq
  have := congrArg Prod.fst heq
  simp only [chordEnd_fst] at this
  have hσ := h.ne_zero hi
  have hpos := chordParam_pos hP hi h
  have : σ * chordParam P i σ = 0 := by linarith
  rcases mul_eq_zero.1 this with h' | h'
  · exact hσ h'
  · exact hpos.ne' h'

/-- **Uniqueness of the chord.**  A boundary point of the open ray with no boundary point before
it is the far endpoint of the chord. -/
theorem chordParam_eq_of_first (P : Polygon) (i : ℕ) (σ : ℝ) {t : ℝ} (ht : 0 < t)
    (hmem : rayPt (P.vtx i) σ t ∈ P.boundary)
    (hfirst : ∀ s, 0 < s → s < t → rayPt (P.vtx i) σ s ∉ P.boundary) : chordParam P i σ = t :=
  hitParam_eq_of_first P (P.vtx i) σ ht hmem hfirst

/-- The chord as the image of the closed parameter interval. -/
theorem chordSet_eq_image {P : Polygon} (hP : P.Simple) {i : ℕ} (hi : i < P.n) {σ : ℝ}
    (h : DirInterior P i σ) :
    chordSet P i σ = rayPt (P.vtx i) σ '' Icc 0 (chordParam P i σ) := by
  have hpos := chordParam_pos hP hi h
  ext p
  unfold chordSet Chazelle.segment
  simp only [mem_ofPred_eq, mem_image, mem_Icc, chordEnd_fst, chordEnd_snd]
  constructor
  · rintro ⟨t, ht0, ht1, rfl⟩
    refine ⟨t * chordParam P i σ, ⟨mul_nonneg ht0 hpos.le, ?_⟩, ?_⟩
    · nlinarith
    · rw [Geometry.point_ext_iff]; simp only [rayPt_fst, rayPt_snd]; constructor <;> ring
  · rintro ⟨s, ⟨hs0, hs1⟩, rfl⟩
    refine ⟨s / chordParam P i σ, div_nonneg hs0 hpos.le, (div_le_one hpos).2 hs1, ?_⟩
    rw [Geometry.point_ext_iff]; simp only [rayPt_fst, rayPt_snd]
    constructor
    · field_simp
      ring
    · ring

/-- The closed chord is the open chord with its two endpoints. -/
theorem chordSet_eq_openChordSet_union {P : Polygon} (hP : P.Simple) {i : ℕ} (hi : i < P.n)
    {σ : ℝ} (h : DirInterior P i σ) :
    chordSet P i σ = openChordSet P i σ ∪ {P.vtx i, chordEnd P i σ} := by
  rw [chordSet_eq_image hP hi h]
  ext p
  simp only [openChordSet, mem_union, mem_image, mem_Icc, mem_Ioo, mem_insert_iff,
    mem_singleton_iff]
  constructor
  · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
    rcases ht0.lt_or_eq with h0 | h0
    · rcases ht1.lt_or_eq with h1 | h1
      · exact Or.inl ⟨t, ⟨h0, h1⟩, rfl⟩
      · right; right; rw [h1]; rfl
    · right; left; rw [← h0, rayPt_zero]
  · rintro (⟨t, ht, rfl⟩ | rfl | rfl)
    · exact ⟨t, ⟨ht.1.le, ht.2.le⟩, rfl⟩
    · exact ⟨0, ⟨le_rfl, (chordParam_pos hP hi h).le⟩, rayPt_zero _ _⟩
    · exact ⟨chordParam P i σ, ⟨(chordParam_pos hP hi h).le, le_rfl⟩, rfl⟩

/-- Points of the closed chord: the endpoints or interior points. -/
theorem mem_chordSet_cases {P : Polygon} (hP : P.Simple) {i : ℕ} (hi : i < P.n) {σ : ℝ}
    (h : DirInterior P i σ) {p : Point} (hp : p ∈ chordSet P i σ) :
    p = P.vtx i ∨ p = chordEnd P i σ ∨ p ∈ P.filled \ P.boundary := by
  rw [chordSet_eq_openChordSet_union hP hi h] at hp
  rcases hp with hp | hp
  · exact Or.inr (Or.inr (openChordSet_subset_interior hP hi h hp))
  · rcases hp with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)

/-- **The far endpoint is a vertex or an interior point of a unique edge.** -/
theorem chordEnd_vertex_or_unique_edge {P : Polygon} (hP : P.Simple) {i : ℕ} (hi : i < P.n)
    {σ : ℝ} (h : DirInterior P i σ) :
    (∃ j, j < P.n ∧ chordEnd P i σ = P.vtx j) ∨
      (∃ j, j < P.n ∧ chordEnd P i σ ∈ P.edge j ∧
        ∀ k, k < P.n → chordEnd P i σ ∈ P.edge k → k = j) := by
  by_cases hv : ∃ j, j < P.n ∧ chordEnd P i σ = P.vtx j
  · exact Or.inl hv
  · right
    push Not at hv
    obtain ⟨j, hj, t, ht, heq⟩ :=
      exists_openEdge_of_mem_boundary P (chordEnd_mem_boundary hP hi h) hv
    refine ⟨j, hj, heq ▸ Geometry.lerp_mem_segment _ _ ht.1.le ht.2.le, fun k hk hmem => ?_⟩
    by_contra hkj
    rw [heq] at hmem
    exact simple_openEdge_not_mem_other hP hj ht hk hkj hmem

/-- The chord meets the boundary exactly in its two endpoints. -/
theorem chordSet_inter_boundary {P : Polygon} (hP : P.Simple) {i : ℕ} (hi : i < P.n) {σ : ℝ}
    (h : DirInterior P i σ) :
    chordSet P i σ ∩ P.boundary = {P.vtx i, chordEnd P i σ} := by
  ext p
  simp only [mem_inter_iff, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨hp, hb⟩
    rcases mem_chordSet_cases hP hi h hp with h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr h1
    · exact absurd hb h1.2
  · rintro (rfl | rfl)
    · exact ⟨Geometry.left_mem_segment _ _, i, hi, Geometry.left_mem_segment _ _⟩
    · exact ⟨Geometry.right_mem_segment _ _, chordEnd_mem_boundary hP hi h⟩

/-! ### The right chord and the half-open scan -/

/-- From a vertex whose right direction is interior, the half-open scan hits some edge. -/
theorem exists_hitsRight_of_rightInterior {P : Polygon} (hP : P.Simple) {i : ℕ}
    (h : RightInterior P i) :
    ∃ j, j < P.n ∧ Programs.HitsRight (P.vtx i) (P.vtx j) (P.vtx ((j + 1) % P.n)) := by
  obtain ⟨t, ht, ht0⟩ := (h.and self_mem_nhdsWithin).exists
  have ht0' : 0 < t := ht0
  obtain ⟨j, hj, hhit⟩ := exists_hitsRight_of_interior hP ht
  refine ⟨j, hj, hitsRight_of_hitsRight_right (q := rayPt (P.vtx i) 1 t) (p := P.vtx i)
    (rayPt_snd _ _ _) ?_ hhit⟩
  simp only [rayPt_fst, one_mul]
  linarith

/-- From a vertex whose right direction is interior, the half-open scan has a first hit. -/
theorem exists_firstHitRight_of_rightInterior {P : Polygon} (hP : P.Simple) {i : ℕ}
    (h : RightInterior P i) : ∃ x, Programs.FirstHitRight P (P.vtx i) x :=
  Programs.exists_firstHitRight P _ (exists_hitsRight_of_rightInterior hP h)

/-- The scan's first hit from a vertex is at or after the far endpoint of its right chord. -/
theorem chordParam_le_of_firstHitRight {P : Polygon} {i : ℕ} {x : ℝ}
    (h : Programs.FirstHitRight P (P.vtx i) x) : (P.vtx i).1 + chordParam P i 1 ≤ x :=
  hitParam_le_of_firstHitRight h

/-- When the far endpoint of the right chord is strictly before the scan's answer, it lies on an
edge that does not straddle the height of the vertex, and it is a vertex of that edge or that
edge is horizontal at the height of the chord. -/
theorem chordEnd_vertex_or_horizontal_of_lt {P : Polygon} (hP : P.Simple) {i : ℕ} (hi : i < P.n)
    (h : RightInterior P i) {x : ℝ} (hx : Programs.FirstHitRight P (P.vtx i) x)
    (hlt : (P.vtx i).1 + chordParam P i 1 < x) :
    ∃ j, j < P.n ∧ chordEnd P i 1 ∈ P.edge j ∧
      ¬ Programs.StraddlesY (P.vtx i) (P.vtx j) (P.vtx ((j + 1) % P.n)) ∧
      (chordEnd P i 1 = P.vtx j ∨ chordEnd P i 1 = P.vtx ((j + 1) % P.n) ∨
        ((P.vtx j).2 = (P.vtx i).2 ∧ (P.vtx ((j + 1) % P.n)).2 = (P.vtx i).2)) := by
  have he : chordEnd P i 1 = ((P.vtx i).1 + hitParam P (P.vtx i) 1, (P.vtx i).2) := by
    rw [Geometry.point_ext_iff]; simp [chordEnd, chordParam, rayPt]
  rw [he]
  exact hit_vertex_or_horizontal_of_lt (chordParam_pos hP hi h) (chordEnd_mem_boundary hP hi h)
    hx hlt

/-! ### Abstract horizontal chords and their intersections -/

/-- The closed horizontal segment at height `y` between abscissae `a` and `b`. -/
def hseg (y a b : ℝ) : Set Point := {p | p.2 = y ∧ a ≤ p.1 ∧ p.1 ≤ b}

/-- A horizontal chord of `P`: a horizontal segment `[a, b] × {y}` with `a < b`, both
endpoints on the boundary, and the open part interior. -/
structure IsHChord (P : Polygon) (y a b : ℝ) : Prop where
  lt : a < b
  left_mem : ((a, y) : Point) ∈ P.boundary
  right_mem : ((b, y) : Point) ∈ P.boundary
  open_int : ∀ x, a < x → x < b → ((x, y) : Point) ∈ P.filled \ P.boundary

/-- **Two horizontal chords are equal or meet only in common endpoints.** -/
theorem hchord_inter {P : Polygon} {y a b y' a' b' : ℝ} (h : IsHChord P y a b)
    (h' : IsHChord P y' a' b') {p : Point} (hp : p ∈ hseg y a b) (hp' : p ∈ hseg y' a' b') :
    (y = y' ∧ a = a' ∧ b = b') ∨
      ((p = (a, y) ∨ p = (b, y)) ∧ (p = (a', y') ∨ p = (b', y'))) := by
  obtain ⟨hpy, hpa, hpb⟩ := hp
  obtain ⟨hpy', hpa', hpb'⟩ := hp'
  have hyy : y = y' := hpy.symm.trans hpy'
  subst hyy
  -- is `p` an endpoint of the first chord?
  by_cases hend : p.1 = a ∨ p.1 = b
  · -- then `p` is on the boundary, hence not in the open part of the second chord
    have hpb : p ∈ P.boundary := by
      rcases hend with he | he
      · have : p = (a, y) := Prod.ext he hpy
        rw [this]; exact h.left_mem
      · have : p = (b, y) := Prod.ext he hpy
        rw [this]; exact h.right_mem
    right
    refine ⟨?_, ?_⟩
    · rcases hend with he | he
      · exact Or.inl (Prod.ext he hpy)
      · exact Or.inr (Prod.ext he hpy)
    · by_contra hne
      push Not at hne
      have ha' : a' < p.1 := lt_of_le_of_ne hpa' (fun e => hne.1 (Prod.ext e.symm hpy))
      have hb' : p.1 < b' := lt_of_le_of_ne hpb' (fun e => hne.2 (Prod.ext e hpy))
      have := h'.open_int p.1 ha' hb'
      rw [show ((p.1, y) : Point) = p from Prod.ext rfl hpy.symm] at this
      exact this.2 hpb
  · -- `p` is in the open part of the first chord, hence interior
    push Not at hend
    have ha : a < p.1 := lt_of_le_of_ne hpa (Ne.symm hend.1)
    have hb : p.1 < b := lt_of_le_of_ne hpb hend.2
    have hint := h.open_int p.1 ha hb
    rw [show ((p.1, y) : Point) = p from Prod.ext rfl hpy.symm] at hint
    -- so `p` is not an endpoint of the second chord either
    have ha' : a' < p.1 := by
      rcases hpa'.lt_or_eq with h1 | h1
      · exact h1
      · exfalso
        apply hint.2
        rw [show p = (a', y) from Prod.ext h1.symm hpy]
        exact h'.left_mem
    have hb' : p.1 < b' := by
      rcases hpb'.lt_or_eq with h1 | h1
      · exact h1
      · exfalso
        apply hint.2
        rw [show p = (b', y) from Prod.ext h1 hpy]
        exact h'.right_mem
    left
    refine ⟨rfl, ?_, ?_⟩
    · -- `a'` is not in the open part of the first chord, and `a' < p.1 < b`, so `a' ≤ a`;
      -- symmetrically `a ≤ a'`
      apply le_antisymm
      · by_contra hlt
        push Not at hlt
        exact (h'.open_int a hlt (ha.trans hb')).2 h.left_mem
      · by_contra hlt
        push Not at hlt
        exact (h.open_int a' hlt (ha'.trans hb)).2 h'.left_mem
    · apply le_antisymm
      · by_contra hlt
        push Not at hlt
        exact (h.open_int b' (ha.trans hb') hlt).2 h'.right_mem
      · by_contra hlt
        push Not at hlt
        exact (h'.open_int b (ha'.trans hb) hlt).2 h.right_mem

/-- A horizontal segment `segment a b` (with `a.2 = b.2`) is an `hseg`. -/
theorem segment_horizontal_eq_hseg {a b : Point} (hab : a.2 = b.2) :
    Chazelle.segment a b = hseg a.2 (min a.1 b.1) (max a.1 b.1) := by
  ext p
  unfold hseg Chazelle.segment
  simp only [mem_ofPred_eq]
  constructor
  · rintro ⟨t, ht0, ht1, rfl⟩
    simp only
    refine ⟨by rw [← hab]; ring, ?_, ?_⟩
    · rcases le_total a.1 b.1 with h | h
      · rw [min_eq_left h]; nlinarith
      · rw [min_eq_right h]; nlinarith
    · rcases le_total a.1 b.1 with h | h
      · rw [max_eq_right h]; nlinarith
      · rw [max_eq_left h]; nlinarith
  · rintro ⟨hy, h1, h2⟩
    by_cases heq : a.1 = b.1
    · refine ⟨0, le_rfl, zero_le_one, ?_⟩
      simp only [heq, min_self, max_self] at h1 h2
      have : p.1 = b.1 := le_antisymm h2 h1
      rw [Geometry.point_ext_iff]; simp only
      constructor
      · rw [this, heq]; ring
      · rw [hy]; ring
    · refine ⟨(p.1 - a.1) / (b.1 - a.1), ?_, ?_, ?_⟩
      · rcases lt_or_gt_of_ne heq with h | h
        · rw [min_eq_left h.le] at h1
          exact div_nonneg (by linarith) (by linarith)
        · rw [max_eq_left h.le] at h2
          exact div_nonneg_of_nonpos (by linarith) (by linarith)
      · rcases lt_or_gt_of_ne heq with h | h
        · rw [max_eq_right h.le] at h2
          rw [div_le_one (by linarith)]; linarith
        · rw [min_eq_right h.le] at h1
          rw [div_le_one_of_neg (by linarith)]; linarith
      · have hne : b.1 - a.1 ≠ 0 := fun h => heq (by linarith)
        rw [Geometry.point_ext_iff]; simp only
        constructor
        · field_simp
          ring
        · rw [hy, ← hab, sub_self, mul_zero, add_zero]

/-- The chord of a vertex, as a horizontal segment between its two abscissae. -/
theorem chordSet_eq_hseg (P : Polygon) (i : ℕ) (σ : ℝ) :
    chordSet P i σ = hseg (P.vtx i).2 (min (P.vtx i).1 (chordEnd P i σ).1)
      (max (P.vtx i).1 (chordEnd P i σ).1) :=
  segment_horizontal_eq_hseg (chordEnd_snd P i σ).symm

/-- **The chord of a vertex is a horizontal chord.** -/
theorem isHChord_chord {P : Polygon} (hP : P.Simple) {i : ℕ} (hi : i < P.n) {σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) (h : DirInterior P i σ) :
    IsHChord P (P.vtx i).2 (min (P.vtx i).1 (chordEnd P i σ).1)
      (max (P.vtx i).1 (chordEnd P i σ).1) := by
  obtain ⟨hpos, hend, hint⟩ := chord_spec hP hi h
  have hv : ((P.vtx i).1, (P.vtx i).2) = P.vtx i := rfl
  have he : ((chordEnd P i σ).1, (P.vtx i).2) = chordEnd P i σ := rfl
  have hvb : P.vtx i ∈ P.boundary := ⟨i, hi, Geometry.left_mem_segment _ _⟩
  rcases hσ with rfl | rfl
  · have hlt : (P.vtx i).1 < (chordEnd P i 1).1 := by simp only [chordEnd_fst, one_mul]; linarith
    rw [min_eq_left hlt.le, max_eq_right hlt.le]
    refine ⟨hlt, hv ▸ hvb, he ▸ hend, fun x hx1 hx2 => ?_⟩
    have := hint (x - (P.vtx i).1) (by linarith) (by simp only [chordEnd_fst, one_mul] at hx2; linarith)
    simp only [rayPt, one_mul, add_sub_cancel] at this
    exact this
  · have hlt : (chordEnd P i (-1)).1 < (P.vtx i).1 := by
      simp only [chordEnd_fst, neg_one_mul]; linarith
    rw [min_eq_right hlt.le, max_eq_left hlt.le]
    refine ⟨hlt, he ▸ hend, hv ▸ hvb, fun x hx1 hx2 => ?_⟩
    have := hint ((P.vtx i).1 - x) (by linarith)
      (by simp only [chordEnd_fst, neg_one_mul] at hx1; linarith)
    simp only [rayPt, neg_one_mul, neg_sub, add_sub_cancel] at this
    exact this

/-- The endpoints of `chordSet`, seen through `hseg`. -/
theorem hseg_endpoints_eq (P : Polygon) (i : ℕ) (σ : ℝ) :
    ({((min (P.vtx i).1 (chordEnd P i σ).1), (P.vtx i).2),
        ((max (P.vtx i).1 (chordEnd P i σ).1), (P.vtx i).2)} : Set Point) =
      {P.vtx i, chordEnd P i σ} := by
  rcases le_total (P.vtx i).1 (chordEnd P i σ).1 with h | h
  · rw [min_eq_left h, max_eq_right h]
    rfl
  · rw [min_eq_right h, max_eq_left h, Set.pair_comm]
    rfl

/-- **Chord intersection.**  Two vertex chords (in locally interior directions) are equal as
sets, or every common point is an endpoint of both. -/
theorem chordSet_inter {P : Polygon} (hP : P.Simple) {i j : ℕ} (hi : i < P.n) (hj : j < P.n)
    {σ τ : ℝ} (hσ : σ = 1 ∨ σ = -1) (hτ : τ = 1 ∨ τ = -1) (hiσ : DirInterior P i σ)
    (hjτ : DirInterior P j τ) {p : Point} (hp : p ∈ chordSet P i σ ∩ chordSet P j τ) :
    chordSet P i σ = chordSet P j τ ∨
      (p ∈ ({P.vtx i, chordEnd P i σ} : Set Point) ∧
        p ∈ ({P.vtx j, chordEnd P j τ} : Set Point)) := by
  obtain ⟨hp1, hp2⟩ := hp
  rw [chordSet_eq_hseg] at hp1 hp2
  rcases hchord_inter (isHChord_chord hP hi hσ hiσ) (isHChord_chord hP hj hτ hjτ) hp1 hp2 with
    ⟨hy, ha, hb⟩ | ⟨h1, h2⟩
  · left
    rw [chordSet_eq_hseg, chordSet_eq_hseg, hy, ha, hb]
  · right
    rw [← hseg_endpoints_eq P i σ, ← hseg_endpoints_eq P j τ]
    simp only [mem_insert_iff, mem_singleton_iff]
    exact ⟨h1, h2⟩

/-- **Chord disjointness.**  Two distinct vertex chords meet only in points that are endpoints
of both. -/
theorem chord_inter {P : Polygon} (hP : P.Simple) {i j : ℕ} (hi : i < P.n) (hj : j < P.n)
    {σ τ : ℝ} (hσ : σ = 1 ∨ σ = -1) (hτ : τ = 1 ∨ τ = -1) (hiσ : DirInterior P i σ)
    (hjτ : DirInterior P j τ) (hne : chordSet P i σ ≠ chordSet P j τ) :
    chordSet P i σ ∩ chordSet P j τ ⊆
      ({P.vtx i, chordEnd P i σ} : Set Point) ∩ {P.vtx j, chordEnd P j τ} := by
  intro p hp
  rcases chordSet_inter hP hi hj hσ hτ hiσ hjτ hp with h | h
  · exact absurd h hne
  · exact h

/-- Two chords whose open parts share a point are the same chord. -/
theorem chordSet_eq_of_openChord_inter {P : Polygon} (hP : P.Simple) {i j : ℕ} (hi : i < P.n)
    (hj : j < P.n) {σ τ : ℝ} (hσ : σ = 1 ∨ σ = -1) (hτ : τ = 1 ∨ τ = -1)
    (hiσ : DirInterior P i σ) (hjτ : DirInterior P j τ) {p : Point}
    (hp : p ∈ openChordSet P i σ ∩ chordSet P j τ) : chordSet P i σ = chordSet P j τ := by
  have hint := openChordSet_subset_interior hP hi hiσ hp.1
  have hp1 : p ∈ chordSet P i σ := by
    rw [chordSet_eq_openChordSet_union hP hi hiσ]; exact Or.inl hp.1
  rcases chordSet_inter hP hi hj hσ hτ hiσ hjτ ⟨hp1, hp.2⟩ with h | ⟨h, -⟩
  · exact h
  · exfalso
    simp only [mem_insert_iff, mem_singleton_iff] at h
    rcases h with rfl | rfl
    · exact hint.2 ⟨i, hi, Geometry.left_mem_segment _ _⟩
    · exact hint.2 (chordEnd_mem_boundary hP hi hiσ)

/-! ### The set of all chords -/

/-- The set of all vertex chords of `P` (in locally interior directions). -/
def chords (P : Polygon) : Set (Set Point) :=
  {S | ∃ i σ, i < P.n ∧ (σ = 1 ∨ σ = -1) ∧ DirInterior P i σ ∧ S = chordSet P i σ}

theorem chords_subset_image (P : Polygon) :
    chords P ⊆ (fun x : ℕ × ℝ => chordSet P x.1 x.2) ''
      ((↑(Finset.range P.n) : Set ℕ) ×ˢ ({1, -1} : Set ℝ)) := by
  rintro S ⟨i, σ, hi, hσ, -, rfl⟩
  refine ⟨(i, σ), ⟨by simpa using hi, ?_⟩, rfl⟩
  simp only [mem_insert_iff, mem_singleton_iff]
  exact hσ

theorem chords_finite (P : Polygon) : (chords P).Finite :=
  ((Finset.range P.n).finite_toSet.prod ((finite_singleton (-1 : ℝ)).insert 1)).image _
    |>.subset (chords_subset_image P)

/-- **At most `2 n` chords.** -/
theorem chords_ncard_le (P : Polygon) : (chords P).ncard ≤ 2 * P.n := by
  have hfin : ((↑(Finset.range P.n) : Set ℕ) ×ˢ ({1, -1} : Set ℝ)).Finite :=
    (Finset.range P.n).finite_toSet.prod ((finite_singleton (-1 : ℝ)).insert 1)
  calc (chords P).ncard
      ≤ ((fun x : ℕ × ℝ => chordSet P x.1 x.2) ''
          ((↑(Finset.range P.n) : Set ℕ) ×ˢ ({1, -1} : Set ℝ))).ncard :=
        ncard_le_ncard (chords_subset_image P) (hfin.image _)
    _ ≤ ((↑(Finset.range P.n) : Set ℕ) ×ˢ ({1, -1} : Set ℝ)).ncard := ncard_image_le hfin
    _ = 2 * P.n := by
        rw [ncard_prod, ncard_coe_finset, Finset.card_range, ncard_pair (by norm_num), mul_comm]

/-- Every chord is a closed segment with boundary endpoints and interior open part. -/
theorem chords_spec {P : Polygon} (hP : P.Simple) {S : Set Point} (hS : S ∈ chords P) :
    ∃ i σ, i < P.n ∧ (σ = 1 ∨ σ = -1) ∧ DirInterior P i σ ∧ S = chordSet P i σ ∧
      IsHChord P (P.vtx i).2 (min (P.vtx i).1 (chordEnd P i σ).1)
        (max (P.vtx i).1 (chordEnd P i σ).1) := by
  obtain ⟨i, σ, hi, hσ, h, rfl⟩ := hS
  exact ⟨i, σ, hi, hσ, h, rfl, isHChord_chord hP hi hσ h⟩

/-- Every chord is closed. -/
theorem chords_isClosed {P : Polygon} {S : Set Point} (hS : S ∈ chords P) : IsClosed S := by
  obtain ⟨i, σ, -, -, -, rfl⟩ := hS
  exact Geometry.isClosed_segment _ _

end

end Chazelle.Visibility
