module

public import Chazelle.Merge.Augmented

/-!
# The fusion of two submaps (Chazelle §3.1, Lemma 3.1), Euclidean part

Let `J` be a junction of two adjacent chains `C₁ = J.left`, `C₂ = J.right` with union
`C = J.whole` (`Chazelle.Merge.Union`), and let `S₁ ⊆ augChords C₁`, `S₂ ⊆ augChords C₂` be
(augmented) submaps of `V(C₁)`, `V(C₂)` (`Chazelle.Merge.Augmented`).  Chazelle defines
(p. 501) the **fusion** `S` of `S₁` and `S₂` as the submap of `V(C)` whose chords are those
"seen by the endpoints of the exit chords of `S_i` (i = 1, 2) and by the companion vertices
resulting from the duplication of `C₁ ∩ C₂`"; its chords "need not be incident upon any vertex of
`∂C`, hence the notion of augmented maps and submaps" (Remark 1, p. 507).

## The fusion

The chord of `C` seen from an endpoint `p` of a chord `c` along `c` is `shoot C p σ`.  The fusion
is (`Junction.fusion`)

  `{shoot C (lend c) 1, shoot C (rend c) (-1) | c ∈ S₁ ∪ S₂, direction free for C}
     ∪ {chords of C at the shared vertex}`   (`Junction.sharedChords`).

Declaratively (`mem_fusion_iff`): the chords of the fusion are the chords of `C` contained in a
chord `c` of `S₁ ∪ S₂` and sharing an endpoint with it, plus the shared-vertex chords.

## Main results

* `fusion_subset_augChords`: the fusion is an augmented submap of `V(C)` (so fusions can be
  iterated, as in the recursion of §4); `ncard_fusion_le`: `|fusion| ≤ 2 (|S₁| + |S₂|) + 2`;
  `ncard_regions_fusion`: `#regions = |fusion| + 1 ≤ 2 (|S₁| + |S₂|) + 3` and the dual graph is
  a tree — the size bound `O(n₁/γ₁ + n₂/γ₂ + 1)` of Lemma 3.1 once Lemma 2.3 bounds `|S_i|`.
* **Endpoints are preserved** (`end_mem_fusion`, p. 508: "any exit chord endpoint of `S_i` is
  still an endpoint of a chord in `S`"): every endpoint of a chord `c` of `S₁ ∪ S₂` other than
  the shared vertex is an endpoint of a chord of the fusion contained in `c`.
* **Chords between two points of one side are old chords** (`fusion_mem_left`,
  `fusion_mem_right`): a chord of the fusion whose two endpoints lie on `C₁` (and differ from the
  shared vertex) is a chord of `S₁` — the claim "with the possible exception of the chords
  incident upon `a₀` or `a_{m+1}`, every chord of `S` that connects two points of `∂C_i` is also
  a chord of `S_i`" of p. 508, stated without proof in the paper.
* **Local shooting / the current region** (`augChord_subset_or_region_right`, `_left`;
  invariant (B) of p. 504): a chord of `C` with a point on `C₂` either lies on a chord of `S₂`
  (the tie case of p. 504) or has its open part inside a single region of `S₂`.
* **Vertex truncations** (`truncL_mem_fusion`, `truncR_mem_fusion`, `vfuse_subset_chords`,
  `vfuse_subset_fusion`): the truncations of the vertex chords of `S_i` (`Junction.truncL`,
  `truncR`) are chords of the fusion; the *vertex fusion* `vfuse S₁ S₂` (truncations only) is a
  set of vertex chords of `C` contained in the fusion.
* **The region structure: overlay and contraction.**  The *overlay map* `overlayChords S₁ S₂`
  consists of all pieces (augmented chords of `C`) of the chords of `S₁ ∪ S₂`, plus the shared
  chords; it is a finite chord system (`overlayChordSystem`) whose free set is
  `overlayFree = C.dom \ (⋃ S₁ ∪ ⋃ S₂ ∪ ⋃ sharedChords)` (`freeIn_overlayChords`).  Its regions
  refine the regions of `S₁` and of `S₂` (`overlay_refines_left`, `_right`; in the box model
  after cutting also along the slit of `C_i`).  The fusion is a sub-family of the overlay
  (`fusion_subset_overlayChords`), so **each region of the fusion is the union of the overlay
  regions joined through the overlay chords not in the fusion** (`fusion_region_eq`, by the
  contraction theorem of `Chazelle.Merge.Removal`), and these *middle pieces* of a chord of `S₁`
  join two points of `C₂` and lie on a chord of `S₂` or inside one region of `S₂`
  (`middle_piece_left`; symmetrically `middle_piece_right`).  Every region of the fusion is
  bounded by the obstacle and by pieces of chords of `S₁`, `S₂` and of the shared chords
  (`frontier_fusion_region_subset`).

## What is *not* true: the fusion does not refine the overlay

The fusion keeps, of a chord `c ∈ S₁` crossed by `C₂`, only its *first* and *last* pieces
(from each endpoint of `c` to the first point of `C₂`).  The middle pieces of `c` (between two
consecutive crossings of `C₂`) are not chords of the fusion: the two sides of such a piece lie in
different regions of `S₁` but in the same region of the fusion.  So a region of the fusion is in
general **not** contained in a region of `S₁`; `fusion_region_eq` and `middle_piece_left` give
the exact relation instead.  The same holds for the vertex fusion `vfuse`.  This is consistent
with the paper, which never claims refinement (§3.2 only bounds the number of arcs per region).
-/

namespace Chazelle.Merge

@[expose] public section

open Set Filter Topology Metric
open Chazelle.Jordan
open Chazelle.Visibility (rayPt rayPt_fst rayPt_snd rayPt_zero continuous_rayPt hseg
  segment_horizontal_eq_hseg)
open Chazelle.Chain (IsHChordIn ChordSystem freeIn regionsIn mem_regionsIn openHSeg
  hseg_inter_eq_openHSeg isPreconnected_openHSeg openHSeg_nonempty mem_openHSeg_iff)

/-! ### The fusion -/

namespace Junction

variable (J : Junction)

/-- A point off the domain of `C₁` at height `≤ C₁.top.2` is off the domain of `C`. -/
theorem not_mem_whole_dom_of_left {p : Point} (hp : p.2 ≤ J.left.top.2) (h : p ∉ J.left.dom) :
    p ∉ J.whole.dom := by
  rw [not_mem_dom_iff J.whole (hp.trans J.left_top_le)]
  rcases (not_mem_dom_iff J.left hp).1 h with h' | h'
  · exact Or.inl h'
  · exact Or.inr (J.left_set_subset h')

/-- A point off the domain of `C₂` at height `≤ C₂.top.2` is off the domain of `C`. -/
theorem not_mem_whole_dom_of_right {p : Point} (hp : p.2 ≤ J.right.top.2)
    (h : p ∉ J.right.dom) : p ∉ J.whole.dom := by
  rw [not_mem_dom_iff J.whole (hp.trans J.right_top_le)]
  rcases (not_mem_dom_iff J.right hp).1 h with h' | h'
  · exact Or.inl h'
  · exact Or.inr (J.right_set_subset h')

/-- A point of the domain of `C₁` below the top of `C₁` and off `C₂` is in the domain of `C`. -/
theorem mem_whole_dom_of_left {p : Point} (hp : p.2 ≤ J.left.top.2) (h : p ∈ J.left.dom)
    (h2 : p ∉ J.right.set) : p ∈ J.whole.dom := by
  by_contra hnd
  rcases (not_mem_dom_iff J.whole (hp.trans J.left_top_le)).1 hnd with h' | h'
  · exact h' (J.left.dom_subset_box h)
  · rw [whole_set] at h'
    rcases h' with h' | h'
    · exact J.left.not_mem_set_of_mem_dom h h'
    · exact h2 h'

/-- A point of the domain of `C₂` below the top of `C₂` and off `C₁` is in the domain of `C`. -/
theorem mem_whole_dom_of_right {p : Point} (hp : p.2 ≤ J.right.top.2) (h : p ∈ J.right.dom)
    (h1 : p ∉ J.left.set) : p ∈ J.whole.dom := by
  by_contra hnd
  rcases (not_mem_dom_iff J.whole (hp.trans J.right_top_le)).1 hnd with h' | h'
  · exact h' (J.right.dom_subset_box h)
  · rw [whole_set] at h'
    rcases h' with h' | h'
    · exact h1 h'
    · exact J.right.not_mem_set_of_mem_dom h h'

/-- A point of the domain of `C` at height `≤ C₁.top.2` is in the domain of `C₁`. -/
theorem mem_left_dom_of_whole {p : Point} (hp : p.2 ≤ J.left.top.2) (h : p ∈ J.whole.dom) :
    p ∈ J.left.dom := by
  by_contra hnd
  rcases (not_mem_dom_iff J.left hp).1 hnd with h' | h'
  · exact h' (J.whole.dom_subset_box h)
  · exact J.whole.not_mem_set_of_mem_dom h (J.left_set_subset h')

/-- A point of the domain of `C` at height `≤ C₂.top.2` is in the domain of `C₂`. -/
theorem mem_right_dom_of_whole {p : Point} (hp : p.2 ≤ J.right.top.2) (h : p ∈ J.whole.dom) :
    p ∈ J.right.dom := by
  by_contra hnd
  rcases (not_mem_dom_iff J.right hp).1 hnd with h' | h'
  · exact h' (J.whole.dom_subset_box h)
  · exact J.whole.not_mem_set_of_mem_dom h (J.right_set_subset h')

/-- The chords of `C` at the shared vertex (Chazelle's chords "incident upon the vertices of
`∂C` resulting from the duplication of the vertex `C₁ ∩ C₂`"). -/
def sharedChords : Set (Set Point) :=
  {d | ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ J.whole.DirFree J.m₁ σ ∧ d = J.whole.chordSet J.m₁ σ}

/-- **The fusion of `S₁` and `S₂`** (Chazelle p. 501): the chords of `C` seen from the two
endpoints of every chord of `S₁ ∪ S₂` along that chord (when the direction is free for `C`),
together with the chords of `C` at the shared vertex. -/
def fusion (S₁ S₂ : Set (Set Point)) : Set (Set Point) :=
  {d | ∃ c ∈ S₁ ∪ S₂, FreeAt J.whole (lend c) 1 ∧ d = shoot J.whole (lend c) 1} ∪
    {d | ∃ c ∈ S₁ ∪ S₂, FreeAt J.whole (rend c) (-1) ∧ d = shoot J.whole (rend c) (-1)} ∪
    J.sharedChords

/-- The shared-vertex chords are vertex chords of `C`. -/
theorem sharedChords_subset_chords : J.sharedChords ⊆ J.whole.chords := by
  rintro d ⟨σ, hσ, h, rfl⟩
  exact ⟨J.m₁, σ, by rw [whole_m]; omega, hσ, h, rfl⟩

/-- The shared-vertex chords belong to the fusion. -/
theorem sharedChords_subset_fusion (S₁ S₂ : Set (Set Point)) :
    J.sharedChords ⊆ J.fusion S₁ S₂ :=
  fun _ h => Or.inr h

/-- The endpoints of an augmented chord of `C₁` are off the domain of `C`, at height
`≤ C.top.2`. -/
theorem ends_left {c : Set Point} (hc : c ∈ augChords J.left) :
    (lend c).2 ≤ J.left.top.2 ∧ lend c ∉ J.whole.dom ∧ (rend c).2 ≤ J.left.top.2 ∧
      rend c ∉ J.whole.dom := by
  obtain ⟨y, a, b, h, hy, -, hl, hr⟩ := augChords_spec hc
  rw [hl, hr]
  exact ⟨hy, J.not_mem_whole_dom_of_left hy h.left_not, hy,
    J.not_mem_whole_dom_of_left hy h.right_not⟩

/-- The endpoints of an augmented chord of `C₂` are off the domain of `C`, at height
`≤ C₂.top.2`. -/
theorem ends_right {c : Set Point} (hc : c ∈ augChords J.right) :
    (lend c).2 ≤ J.right.top.2 ∧ lend c ∉ J.whole.dom ∧ (rend c).2 ≤ J.right.top.2 ∧
      rend c ∉ J.whole.dom := by
  obtain ⟨y, a, b, h, hy, -, hl, hr⟩ := augChords_spec hc
  rw [hl, hr]
  exact ⟨hy, J.not_mem_whole_dom_of_right hy h.left_not, hy,
    J.not_mem_whole_dom_of_right hy h.right_not⟩

/-- **The fusion is an augmented submap of `V(C)`.** -/
theorem fusion_subset_augChords {S₁ S₂ : Set (Set Point)} (hS₁ : S₁ ⊆ augChords J.left)
    (hS₂ : S₂ ⊆ augChords J.right) : J.fusion S₁ S₂ ⊆ augChords J.whole := by
  have hends : ∀ c ∈ S₁ ∪ S₂, (lend c).2 ≤ J.whole.top.2 ∧ lend c ∉ J.whole.dom ∧
      (rend c).2 ≤ J.whole.top.2 ∧ rend c ∉ J.whole.dom := by
    rintro c (hc | hc)
    · obtain ⟨h1, h2, h3, h4⟩ := J.ends_left (hS₁ hc)
      exact ⟨h1.trans J.left_top_le, h2, h3.trans J.left_top_le, h4⟩
    · obtain ⟨h1, h2, h3, h4⟩ := J.ends_right (hS₂ hc)
      exact ⟨h1.trans J.right_top_le, h2, h3.trans J.right_top_le, h4⟩
  rintro d ((⟨c, hc, hfree, rfl⟩ | ⟨c, hc, hfree, rfl⟩) | hd)
  · obtain ⟨h1, h2, -, -⟩ := hends c hc
    exact shoot_mem_augChords J.whole h1 h2 (Or.inl rfl) hfree
  · obtain ⟨-, -, h3, h4⟩ := hends c hc
    exact shoot_mem_augChords J.whole h3 h4 (Or.inr rfl) hfree
  · exact chords_subset_augChords J.whole (J.sharedChords_subset_chords hd)

/-- There are at most two shared-vertex chords (finiteness). -/
theorem sharedChords_finite : J.sharedChords.Finite := by
  refine ((finite_singleton (-1 : ℝ)).insert 1).image (fun σ => J.whole.chordSet J.m₁ σ)
    |>.subset ?_
  rintro d ⟨σ, hσ, -, rfl⟩
  exact ⟨σ, by rcases hσ with rfl | rfl <;> simp, rfl⟩

/-- There are at most two shared-vertex chords. -/
theorem sharedChords_ncard_le : J.sharedChords.ncard ≤ 2 := by
  have hsub : J.sharedChords ⊆ (fun σ => J.whole.chordSet J.m₁ σ) '' ({1, -1} : Set ℝ) := by
    rintro d ⟨σ, hσ, -, rfl⟩
    exact ⟨σ, by rcases hσ with rfl | rfl <;> simp, rfl⟩
  calc J.sharedChords.ncard
      ≤ ((fun σ => J.whole.chordSet J.m₁ σ) '' ({1, -1} : Set ℝ)).ncard :=
        ncard_le_ncard hsub ((toFinite _).image _)
    _ ≤ ({1, -1} : Set ℝ).ncard := ncard_image_le (toFinite _)
    _ = 2 := ncard_pair (by norm_num)

/-- The fusion is covered by the two shooting images of `S₁ ∪ S₂` and the shared chords. -/
theorem fusion_subset_image (S₁ S₂ : Set (Set Point)) :
    J.fusion S₁ S₂ ⊆ (fun c => shoot J.whole (lend c) 1) '' (S₁ ∪ S₂) ∪
      (fun c => shoot J.whole (rend c) (-1)) '' (S₁ ∪ S₂) ∪ J.sharedChords := by
  rintro d ((⟨c, hc, -, rfl⟩ | ⟨c, hc, -, rfl⟩) | hd)
  · exact Or.inl (Or.inl ⟨c, hc, rfl⟩)
  · exact Or.inl (Or.inr ⟨c, hc, rfl⟩)
  · exact Or.inr hd

/-- The fusion of finite submaps is finite. -/
theorem fusion_finite {S₁ S₂ : Set (Set Point)} (h₁ : S₁.Finite) (h₂ : S₂.Finite) :
    (J.fusion S₁ S₂).Finite :=
  ((((h₁.union h₂).image _).union ((h₁.union h₂).image _)).union J.sharedChords_finite).subset
    (J.fusion_subset_image S₁ S₂)

/-- **Size of the fusion**: at most two chords per chord of `S₁ ∪ S₂`, plus the two chords at
the shared vertex. -/
theorem ncard_fusion_le {S₁ S₂ : Set (Set Point)} (h₁ : S₁.Finite) (h₂ : S₂.Finite) :
    (J.fusion S₁ S₂).ncard ≤ 2 * (S₁.ncard + S₂.ncard) + 2 := by
  have h12 := h₁.union h₂
  have hu : (S₁ ∪ S₂).ncard ≤ S₁.ncard + S₂.ncard := ncard_union_le _ _
  calc (J.fusion S₁ S₂).ncard
      ≤ ((fun c => shoot J.whole (lend c) 1) '' (S₁ ∪ S₂) ∪
          (fun c => shoot J.whole (rend c) (-1)) '' (S₁ ∪ S₂) ∪ J.sharedChords).ncard :=
        ncard_le_ncard (J.fusion_subset_image S₁ S₂)
          (((h12.image _).union (h12.image _)).union J.sharedChords_finite)
    _ ≤ ((fun c => shoot J.whole (lend c) 1) '' (S₁ ∪ S₂)).ncard +
          ((fun c => shoot J.whole (rend c) (-1)) '' (S₁ ∪ S₂)).ncard + J.sharedChords.ncard :=
        (ncard_union_le _ _).trans (Nat.add_le_add_right (ncard_union_le _ _) _)
    _ ≤ (S₁ ∪ S₂).ncard + (S₁ ∪ S₂).ncard + 2 :=
        Nat.add_le_add (Nat.add_le_add (ncard_image_le h12) (ncard_image_le h12))
          J.sharedChords_ncard_le
    _ ≤ 2 * (S₁.ncard + S₂.ncard) + 2 := by omega

/-- **Regions of the fusion**: exactly `|fusion| + 1`, hence at most `2 (|S₁| + |S₂|) + 3`;
and the dual graph of the fusion is a tree. -/
theorem ncard_regions_fusion (hP : J.P.Simple) {S₁ S₂ : Set (Set Point)}
    (hS₁ : S₁ ⊆ augChords J.left) (hS₂ : S₂ ⊆ augChords J.right) (h₁ : S₁.Finite)
    (h₂ : S₂.Finite) :
    (regionsIn J.whole.dom (J.fusion S₁ S₂)).ncard = (J.fusion S₁ S₂).ncard + 1 ∧
      (regionsIn J.whole.dom (J.fusion S₁ S₂)).ncard ≤ 2 * (S₁.ncard + S₂.ncard) + 3 ∧
      (Chain.dualTreeIn J.whole.dom (J.fusion S₁ S₂)).IsTree := by
  have h := ncard_regionsIn_aug J.whole hP (J.fusion_subset_augChords hS₁ hS₂)
    (J.fusion_finite h₁ h₂)
  refine ⟨h, ?_, dual_isTree_aug J.whole hP (J.fusion_subset_augChords hS₁ hS₂)
    (J.fusion_finite h₁ h₂)⟩
  rw [h]
  have := J.ncard_fusion_le h₁ h₂
  omega

/-! ### Endpoints are preserved -/

/-- A chord of `C₁` shot from its left endpoint along itself w.r.t. `C` stays inside it. -/
theorem shoot_lend_subset {c : Set Point} (hc : c ∈ augChords J.left ∪ augChords J.right) :
    shoot J.whole (lend c) 1 ⊆ c := by
  rcases hc with hc | hc
  · obtain ⟨y, a, b, h, hy, rfl, hl, -⟩ := augChords_spec hc
    rw [hl]
    exact shoot_subset_pos J.whole h.lt (J.not_mem_whole_dom_of_left hy h.right_not)
  · obtain ⟨y, a, b, h, hy, rfl, hl, -⟩ := augChords_spec hc
    rw [hl]
    exact shoot_subset_pos J.whole h.lt (J.not_mem_whole_dom_of_right hy h.right_not)

/-- A chord of `C₁` or `C₂` shot from its right endpoint along itself w.r.t. `C` stays
inside it. -/
theorem shoot_rend_subset {c : Set Point} (hc : c ∈ augChords J.left ∪ augChords J.right) :
    shoot J.whole (rend c) (-1) ⊆ c := by
  rcases hc with hc | hc
  · obtain ⟨y, a, b, h, hy, rfl, -, hr⟩ := augChords_spec hc
    rw [hr]
    exact shoot_subset_neg J.whole h.lt (J.not_mem_whole_dom_of_left hy h.left_not)
  · obtain ⟨y, a, b, h, hy, rfl, -, hr⟩ := augChords_spec hc
    rw [hr]
    exact shoot_subset_neg J.whole h.lt (J.not_mem_whole_dom_of_right hy h.left_not)

/-- Every chord of the fusion lies on a chord of `S₁ ∪ S₂` or is a chord at the shared vertex. -/
theorem fusion_subset_chord {S₁ S₂ : Set (Set Point)} (hS₁ : S₁ ⊆ augChords J.left)
    (hS₂ : S₂ ⊆ augChords J.right) {d : Set Point} (hd : d ∈ J.fusion S₁ S₂) :
    (∃ c ∈ S₁ ∪ S₂, d ⊆ c) ∨ d ∈ J.sharedChords := by
  have hc' : ∀ c ∈ S₁ ∪ S₂, c ∈ augChords J.left ∪ augChords J.right := by
    rintro c (hc | hc)
    · exact Or.inl (hS₁ hc)
    · exact Or.inr (hS₂ hc)
  rcases hd with (⟨c, hc, -, rfl⟩ | ⟨c, hc, -, rfl⟩) | hd
  · exact Or.inl ⟨c, hc, J.shoot_lend_subset (hc' c hc)⟩
  · exact Or.inl ⟨c, hc, J.shoot_rend_subset (hc' c hc)⟩
  · exact Or.inr hd

/-- **Characterisation of the fusion**: its chords are the chords of `C` contained in a chord
`c` of `S₁ ∪ S₂` and sharing an endpoint with `c` (the chords of `C` "seen by the endpoints of
the exit chords"), and the chords at the shared vertex. -/
theorem mem_fusion_iff {S₁ S₂ : Set (Set Point)} (hS₁ : S₁ ⊆ augChords J.left)
    (hS₂ : S₂ ⊆ augChords J.right) {d : Set Point} :
    d ∈ J.fusion S₁ S₂ ↔
      (d ∈ augChords J.whole ∧ ∃ c ∈ S₁ ∪ S₂, d ⊆ c ∧ (lend d = lend c ∨ rend d = rend c)) ∨
        d ∈ J.sharedChords := by
  constructor
  · intro hd
    have haug := J.fusion_subset_augChords hS₁ hS₂ hd
    have hc' : ∀ c ∈ S₁ ∪ S₂, c ∈ augChords J.left ∪ augChords J.right := by
      rintro c (hc | hc)
      · exact Or.inl (hS₁ hc)
      · exact Or.inr (hS₂ hc)
    rcases hd with (⟨c, hc, -, rfl⟩ | ⟨c, hc, -, rfl⟩) | hd
    · refine Or.inl ⟨haug, c, hc, J.shoot_lend_subset (hc' c hc), Or.inl ?_⟩
      unfold shoot
      rw [segment_rayPt_pos _ (hitParam_nonneg _ _ _),
        lend_hseg (le_add_of_nonneg_right (hitParam_nonneg _ _ _))]
    · refine Or.inl ⟨haug, c, hc, J.shoot_rend_subset (hc' c hc), Or.inr ?_⟩
      unfold shoot
      rw [segment_rayPt_neg _ (hitParam_nonneg _ _ _),
        rend_hseg (sub_le_self _ (hitParam_nonneg _ _ _))]
    · exact Or.inr hd
  · rintro (⟨hd, c, hc, -, he | he⟩ | hd)
    · obtain ⟨y, a, b, h, -, rfl, hl, -⟩ := augChords_spec hd
      rw [hl] at he
      refine Or.inl (Or.inl ⟨c, hc, ?_, ?_⟩)
      · rw [← he]; exact freeAt_of_isHChordIn_left J.whole h
      · rw [← he]; exact hseg_eq_shoot J.whole h
    · obtain ⟨y, a, b, h, -, rfl, -, hr⟩ := augChords_spec hd
      rw [hr] at he
      refine Or.inl (Or.inr ⟨c, hc, ?_, ?_⟩)
      · rw [← he]; exact freeAt_of_isHChordIn_right J.whole h
      · rw [← he]; exact hseg_eq_shoot_neg J.whole h
    · exact Or.inr hd

/-- An endpoint of an augmented chord of `C₁` lies on `C₂` only if it is the shared vertex. -/
theorem end_not_mem_right_of_left (hP : J.P.Simple) {p : Point} (hp : p.2 ≤ J.left.top.2)
    (hnd : p ∉ J.left.dom) (hne : p ≠ J.shared) : p ∉ J.right.set := by
  intro hr
  rcases (not_mem_dom_iff J.left hp).1 hnd with h | h
  · exact h (J.right.set_subset_box hr)
  · have : p ∈ J.left.set ∩ J.right.set := ⟨h, hr⟩
    rw [J.left_inter_right hP] at this
    exact hne this

/-- An endpoint of an augmented chord of `C₂` lies on `C₁` only if it is the shared vertex. -/
theorem end_not_mem_left_of_right (hP : J.P.Simple) {p : Point} (hp : p.2 ≤ J.right.top.2)
    (hnd : p ∉ J.right.dom) (hne : p ≠ J.shared) : p ∉ J.left.set := by
  intro hl
  rcases (not_mem_dom_iff J.right hp).1 hnd with h | h
  · exact h (J.left.set_subset_box hl)
  · have : p ∈ J.left.set ∩ J.right.set := ⟨hl, h⟩
    rw [J.left_inter_right hP] at this
    exact hne this

/-- **Endpoints are preserved (left chords, left endpoint).**  For a chord `c` of `S₁` whose left
endpoint is not the shared vertex, the rightward direction at `lend c` is free for `C`; so the
fusion contains a chord `shoot C (lend c) 1 ⊆ c` with endpoint `lend c`. -/
theorem lend_freeAt_left (hP : J.P.Simple) {c : Set Point} (hc : c ∈ augChords J.left)
    (hne : lend c ≠ J.shared) : FreeAt J.whole (lend c) 1 := by
  obtain ⟨y, a, b, h, hy, rfl, hl, -⟩ := augChords_spec hc
  rw [hl] at hne ⊢
  have hnr := J.end_not_mem_right_of_left hP hy h.left_not hne
  have hev := eventually_not_mem_of_not_mem J.right.isClosed_set hnr 1
  filter_upwards [hev, Ioo_mem_nhdsGT (show (0 : ℝ) < b - a by linarith [h.lt])] with t ht1 ht2
  have e : rayPt ((a, y) : Point) 1 t = ((a + t, y) : Point) := by simp [rayPt]
  rw [e] at ht1 ⊢
  exact J.mem_whole_dom_of_left hy (h.open_mem _ (by linarith [ht2.1]) (by linarith [ht2.2])) ht1

/-- Endpoints are preserved (left chords, right endpoint). -/
theorem rend_freeAt_left (hP : J.P.Simple) {c : Set Point} (hc : c ∈ augChords J.left)
    (hne : rend c ≠ J.shared) : FreeAt J.whole (rend c) (-1) := by
  obtain ⟨y, a, b, h, hy, rfl, -, hr⟩ := augChords_spec hc
  rw [hr] at hne ⊢
  have hnr := J.end_not_mem_right_of_left hP hy h.right_not hne
  have hev := eventually_not_mem_of_not_mem J.right.isClosed_set hnr (-1)
  filter_upwards [hev, Ioo_mem_nhdsGT (show (0 : ℝ) < b - a by linarith [h.lt])] with t ht1 ht2
  have e : rayPt ((b, y) : Point) (-1) t = ((b - t, y) : Point) := by
    simp [rayPt, sub_eq_add_neg]
  rw [e] at ht1 ⊢
  exact J.mem_whole_dom_of_left hy (h.open_mem _ (by linarith [ht2.2]) (by linarith [ht2.1])) ht1

/-- Endpoints are preserved (right chords, left endpoint). -/
theorem lend_freeAt_right (hP : J.P.Simple) {c : Set Point} (hc : c ∈ augChords J.right)
    (hne : lend c ≠ J.shared) : FreeAt J.whole (lend c) 1 := by
  obtain ⟨y, a, b, h, hy, rfl, hl, -⟩ := augChords_spec hc
  rw [hl] at hne ⊢
  have hnl := J.end_not_mem_left_of_right hP hy h.left_not hne
  have hev := eventually_not_mem_of_not_mem J.left.isClosed_set hnl 1
  filter_upwards [hev, Ioo_mem_nhdsGT (show (0 : ℝ) < b - a by linarith [h.lt])] with t ht1 ht2
  have e : rayPt ((a, y) : Point) 1 t = ((a + t, y) : Point) := by simp [rayPt]
  rw [e] at ht1 ⊢
  exact J.mem_whole_dom_of_right hy (h.open_mem _ (by linarith [ht2.1]) (by linarith [ht2.2])) ht1

/-- Endpoints are preserved (right chords, right endpoint). -/
theorem rend_freeAt_right (hP : J.P.Simple) {c : Set Point} (hc : c ∈ augChords J.right)
    (hne : rend c ≠ J.shared) : FreeAt J.whole (rend c) (-1) := by
  obtain ⟨y, a, b, h, hy, rfl, -, hr⟩ := augChords_spec hc
  rw [hr] at hne ⊢
  have hnl := J.end_not_mem_left_of_right hP hy h.right_not hne
  have hev := eventually_not_mem_of_not_mem J.left.isClosed_set hnl (-1)
  filter_upwards [hev, Ioo_mem_nhdsGT (show (0 : ℝ) < b - a by linarith [h.lt])] with t ht1 ht2
  have e : rayPt ((b, y) : Point) (-1) t = ((b - t, y) : Point) := by
    simp [rayPt, sub_eq_add_neg]
  rw [e] at ht1 ⊢
  exact J.mem_whole_dom_of_right hy (h.open_mem _ (by linarith [ht2.2]) (by linarith [ht2.1])) ht1

/-- **Endpoints are preserved** (summary): every endpoint of a chord of `S₁ ∪ S₂` other than the
shared vertex is an endpoint of a chord of the fusion contained in that chord. -/
theorem end_mem_fusion (hP : J.P.Simple) {S₁ S₂ : Set (Set Point)}
    (hS₁ : S₁ ⊆ augChords J.left) (hS₂ : S₂ ⊆ augChords J.right) {c : Set Point}
    (hc : c ∈ S₁ ∪ S₂) :
    (lend c ≠ J.shared → ∃ d ∈ J.fusion S₁ S₂, lend c ∈ d ∧ d ⊆ c) ∧
      (rend c ≠ J.shared → ∃ d ∈ J.fusion S₁ S₂, rend c ∈ d ∧ d ⊆ c) := by
  have hc' : c ∈ augChords J.left ∪ augChords J.right := by
    rcases hc with hc | hc
    · exact Or.inl (hS₁ hc)
    · exact Or.inr (hS₂ hc)
  refine ⟨fun hne => ⟨_, Or.inl (Or.inl ⟨c, hc, ?_, rfl⟩), Geometry.left_mem_segment _ _,
    J.shoot_lend_subset hc'⟩, fun hne => ⟨_, Or.inl (Or.inr ⟨c, hc, ?_, rfl⟩),
    Geometry.left_mem_segment _ _, J.shoot_rend_subset hc'⟩⟩
  · rcases hc with hc | hc
    · exact J.lend_freeAt_left hP (hS₁ hc) hne
    · exact J.lend_freeAt_right hP (hS₂ hc) hne
  · rcases hc with hc | hc
    · exact J.rend_freeAt_left hP (hS₁ hc) hne
    · exact J.rend_freeAt_right hP (hS₂ hc) hne

/-! ### Chords of the fusion between two points of one side -/

/-- The endpoints of a shared-vertex chord: one of them is the shared vertex. -/
theorem sharedChords_ends {d : Set Point} (hd : d ∈ J.sharedChords) :
    lend d = J.shared ∨ rend d = J.shared := by
  obtain ⟨σ, -, -, rfl⟩ := hd
  rw [Chain.chordSet_eq_hseg, lend_hseg (min_le_max), rend_hseg (min_le_max)]
  rcases le_total (J.whole.vertex J.m₁).1 (J.whole.chordEnd J.m₁ σ).1 with h | h
  · left
    rw [min_eq_left h]
    rfl
  · right
    rw [max_eq_left h]
    rfl

/-- **Chords of the fusion joining two points of `C₁` are chords of `S₁`** (Chazelle p. 508:
"with the possible exception of the chords incident upon `a₀` or `a_{m+1}`, every chord of `S`
that connects two points of `∂C_i` is also a chord of `S_i`").  Here "incident upon the shared
vertex" is excluded by asking both endpoints to differ from it. -/
theorem fusion_mem_left (hP : J.P.Simple) {S₁ S₂ : Set (Set Point)}
    (hS₁ : S₁ ⊆ augChords J.left) (hS₂ : S₂ ⊆ augChords J.right) {d : Set Point}
    (hd : d ∈ J.fusion S₁ S₂) (hl : lend d ∈ J.left.set) (hr : rend d ∈ J.left.set)
    (hl' : lend d ≠ J.shared) (hr' : rend d ≠ J.shared) : d ∈ S₁ := by
  rcases hd with (⟨c, hc, hfree, rfl⟩ | ⟨c, hc, hfree, rfl⟩) | hd
  · rcases hc with hc | hc
    · obtain ⟨y, a, b, h, hy, rfl, hlc, -⟩ := augChords_spec (hS₁ hc)
      rw [hlc] at hfree hl hr hl' hr' ⊢
      obtain ⟨hpos, -, -⟩ := hit_of_freeAt J.whole (p := ((a, y) : Point))
        (hy.trans J.left_top_le) (Or.inl rfl) hfree
      set T := J.whole.hitParam ((a, y) : Point) 1 with hT
      have hle : T ≤ b - a := by
        refine J.whole.hitParam_le_of_not_mem_dom _ 1 (by linarith [h.lt]) ?_
        have : rayPt ((a, y) : Point) 1 (b - a) = ((b, y) : Point) := by
          simp only [rayPt, one_mul, add_sub_cancel]
        rw [this]; exact J.not_mem_whole_dom_of_left hy h.right_not
      have hsh : shoot J.whole ((a, y) : Point) 1 = hseg y a (a + T) := segment_rayPt_pos _ hpos.le
      rw [hsh] at hr ⊢
      rw [rend_hseg (by linarith)] at hr
      rcases hle.lt_or_eq with hlt | heq
      · exact absurd hr (J.left.not_mem_set_of_mem_dom
          (h.open_mem _ (by linarith) (by linarith)))
      · rw [heq, add_sub_cancel]
        exact hc
    · exfalso
      obtain ⟨y, a, b, h, hy, rfl, hlc, -⟩ := augChords_spec (hS₂ hc)
      rw [hlc] at hfree
      obtain ⟨hpos, -, -⟩ := hit_of_freeAt J.whole (p := ((a, y) : Point))
        (hy.trans J.right_top_le) (Or.inl rfl) hfree
      have hsh : shoot J.whole ((a, y) : Point) 1 = hseg y a (a + J.whole.hitParam (a, y) 1) :=
        segment_rayPt_pos _ hpos.le
      rw [hlc, hsh, lend_hseg (by linarith)] at hl hl'
      exact J.end_not_mem_left_of_right hP hy h.left_not hl' hl
  · rcases hc with hc | hc
    · obtain ⟨y, a, b, h, hy, rfl, -, hrc⟩ := augChords_spec (hS₁ hc)
      rw [hrc] at hfree hl hr hl' hr' ⊢
      obtain ⟨hpos, -, -⟩ := hit_of_freeAt J.whole (p := ((b, y) : Point))
        (hy.trans J.left_top_le) (Or.inr rfl) hfree
      set T := J.whole.hitParam ((b, y) : Point) (-1) with hT
      have hle : T ≤ b - a := by
        refine J.whole.hitParam_le_of_not_mem_dom _ (-1) (by linarith [h.lt]) ?_
        have : rayPt ((b, y) : Point) (-1) (b - a) = ((a, y) : Point) := by
          simp only [rayPt, neg_one_mul, neg_sub, add_sub_cancel]
        rw [this]; exact J.not_mem_whole_dom_of_left hy h.left_not
      have hsh : shoot J.whole ((b, y) : Point) (-1) = hseg y (b - T) b :=
        segment_rayPt_neg _ hpos.le
      rw [hsh] at hl ⊢
      rw [lend_hseg (by linarith)] at hl
      rcases hle.lt_or_eq with hlt | heq
      · exact absurd hl (J.left.not_mem_set_of_mem_dom
          (h.open_mem _ (by linarith) (by linarith)))
      · rw [heq, sub_sub_cancel]
        exact hc
    · exfalso
      obtain ⟨y, a, b, h, hy, rfl, -, hrc⟩ := augChords_spec (hS₂ hc)
      rw [hrc] at hfree
      obtain ⟨hpos, -, -⟩ := hit_of_freeAt J.whole (p := ((b, y) : Point))
        (hy.trans J.right_top_le) (Or.inr rfl) hfree
      have hsh : shoot J.whole ((b, y) : Point) (-1) =
          hseg y (b - J.whole.hitParam (b, y) (-1)) b :=
        segment_rayPt_neg _ hpos.le
      rw [hrc, hsh, rend_hseg (by linarith)] at hr hr'
      exact J.end_not_mem_left_of_right hP hy h.right_not hr' hr
  · rcases J.sharedChords_ends hd with h | h
    · exact absurd h hl'
    · exact absurd h hr'

/-- **Chords of the fusion joining two points of `C₂` are chords of `S₂`.** -/
theorem fusion_mem_right (hP : J.P.Simple) {S₁ S₂ : Set (Set Point)}
    (hS₁ : S₁ ⊆ augChords J.left) (hS₂ : S₂ ⊆ augChords J.right) {d : Set Point}
    (hd : d ∈ J.fusion S₁ S₂) (hl : lend d ∈ J.right.set) (hr : rend d ∈ J.right.set)
    (hl' : lend d ≠ J.shared) (hr' : rend d ≠ J.shared) : d ∈ S₂ := by
  rcases hd with (⟨c, hc, hfree, rfl⟩ | ⟨c, hc, hfree, rfl⟩) | hd
  · rcases hc with hc | hc
    · exfalso
      obtain ⟨y, a, b, h, hy, rfl, hlc, -⟩ := augChords_spec (hS₁ hc)
      rw [hlc] at hfree
      obtain ⟨hpos, -, -⟩ := hit_of_freeAt J.whole (p := ((a, y) : Point))
        (hy.trans J.left_top_le) (Or.inl rfl) hfree
      have hsh : shoot J.whole ((a, y) : Point) 1 = hseg y a (a + J.whole.hitParam (a, y) 1) :=
        segment_rayPt_pos _ hpos.le
      rw [hlc, hsh, lend_hseg (by linarith)] at hl hl'
      exact J.end_not_mem_right_of_left hP hy h.left_not hl' hl
    · obtain ⟨y, a, b, h, hy, rfl, hlc, -⟩ := augChords_spec (hS₂ hc)
      rw [hlc] at hfree hl hr hl' hr' ⊢
      obtain ⟨hpos, -, -⟩ := hit_of_freeAt J.whole (p := ((a, y) : Point))
        (hy.trans J.right_top_le) (Or.inl rfl) hfree
      set T := J.whole.hitParam ((a, y) : Point) 1 with hT
      have hle : T ≤ b - a := by
        refine J.whole.hitParam_le_of_not_mem_dom _ 1 (by linarith [h.lt]) ?_
        have : rayPt ((a, y) : Point) 1 (b - a) = ((b, y) : Point) := by
          simp only [rayPt, one_mul, add_sub_cancel]
        rw [this]; exact J.not_mem_whole_dom_of_right hy h.right_not
      have hsh : shoot J.whole ((a, y) : Point) 1 = hseg y a (a + T) := segment_rayPt_pos _ hpos.le
      rw [hsh] at hr ⊢
      rw [rend_hseg (by linarith)] at hr
      rcases hle.lt_or_eq with hlt | heq
      · exact absurd hr (J.right.not_mem_set_of_mem_dom
          (h.open_mem _ (by linarith) (by linarith)))
      · rw [heq, add_sub_cancel]
        exact hc
  · rcases hc with hc | hc
    · exfalso
      obtain ⟨y, a, b, h, hy, rfl, -, hrc⟩ := augChords_spec (hS₁ hc)
      rw [hrc] at hfree
      obtain ⟨hpos, -, -⟩ := hit_of_freeAt J.whole (p := ((b, y) : Point))
        (hy.trans J.left_top_le) (Or.inr rfl) hfree
      have hsh : shoot J.whole ((b, y) : Point) (-1) =
          hseg y (b - J.whole.hitParam (b, y) (-1)) b :=
        segment_rayPt_neg _ hpos.le
      rw [hrc, hsh, rend_hseg (by linarith)] at hr hr'
      exact J.end_not_mem_right_of_left hP hy h.right_not hr' hr
    · obtain ⟨y, a, b, h, hy, rfl, -, hrc⟩ := augChords_spec (hS₂ hc)
      rw [hrc] at hfree hl hr hl' hr' ⊢
      obtain ⟨hpos, -, -⟩ := hit_of_freeAt J.whole (p := ((b, y) : Point))
        (hy.trans J.right_top_le) (Or.inr rfl) hfree
      set T := J.whole.hitParam ((b, y) : Point) (-1) with hT
      have hle : T ≤ b - a := by
        refine J.whole.hitParam_le_of_not_mem_dom _ (-1) (by linarith [h.lt]) ?_
        have : rayPt ((b, y) : Point) (-1) (b - a) = ((a, y) : Point) := by
          simp only [rayPt, neg_one_mul, neg_sub, add_sub_cancel]
        rw [this]; exact J.not_mem_whole_dom_of_right hy h.left_not
      have hsh : shoot J.whole ((b, y) : Point) (-1) = hseg y (b - T) b :=
        segment_rayPt_neg _ hpos.le
      rw [hsh] at hl ⊢
      rw [lend_hseg (by linarith)] at hl
      rcases hle.lt_or_eq with hlt | heq
      · exact absurd hl (J.right.not_mem_set_of_mem_dom
          (h.open_mem _ (by linarith) (by linarith)))
      · rw [heq, sub_sub_cancel]
        exact hc
  · rcases J.sharedChords_ends hd with h | h
    · exact absurd h hl'
    · exact absurd h hr'

/-! ### Local shooting: the current region -/

/-- **Local shooting / the current region** (invariant (B), p. 504).  A chord `d` of `C` with a
point on `C₂` either lies on a chord of `S₂` (the tie case of p. 504) or has its open part
`d ∩ C.dom` inside a single region of `S₂` (a region of `C₂`'s own map). -/
theorem augChord_subset_or_region_right {S₂ : Set (Set Point)} (hS₂ : S₂ ⊆ augChords J.right)
    {d : Set Point} (hd : d ∈ augChords J.whole) {q : Point} (hq : q ∈ d)
    (hqR : q ∈ J.right.set) :
    (∃ e ∈ S₂, d ⊆ e) ∨ ∃ U ∈ regionsIn J.right.dom S₂, d ∩ J.whole.dom ⊆ U := by
  obtain ⟨y, a, b, h, -, rfl⟩ := hd
  have hy : y ≤ J.right.top.2 := by
    rw [← hq.1]; exact J.right.snd_le_top_of_mem_set hqR
  have hopen : openHSeg y a b ⊆ J.right.dom := by
    intro p hp
    rw [← hseg_inter_eq_openHSeg h] at hp
    exact J.mem_right_dom_of_whole (by rw [hp.1.1]; exact hy) hp.2
  by_cases hmeet : ∃ e ∈ S₂, ∃ p ∈ e, p ∈ openHSeg y a b
  · left
    obtain ⟨e, he, p, hpe, hpo⟩ := hmeet
    obtain ⟨y', a', b', h', -, rfl⟩ := hS₂ he
    refine ⟨hseg y' a' b', he, ?_⟩
    have hpR := hopen hpo
    rw [mem_openHSeg_iff] at hpo
    obtain ⟨hpy', hpa', hpb'⟩ := hpe
    have hyy : y' = y := hpy'.symm.trans hpo.1
    subst hyy
    have ha' : a' ≤ a := by
      by_contra hlt
      push Not at hlt
      have ha'p : a' < p.1 := lt_of_le_of_ne hpa' fun e => h'.left_not (by
        rw [show ((a', y') : Point) = p from Prod.ext e hpy'.symm]; exact hpR)
      exact h'.left_not (hopen (mem_openHSeg_iff.2 ⟨rfl, hlt, ha'p.trans hpo.2.2⟩))
    have hb' : b ≤ b' := by
      by_contra hlt
      push Not at hlt
      have hpb'' : p.1 < b' := lt_of_le_of_ne hpb' fun e => h'.right_not (by
        rw [show ((b', y') : Point) = p from Prod.ext e.symm hpy'.symm]; exact hpR)
      exact h'.right_not (hopen (mem_openHSeg_iff.2 ⟨rfl, hpo.2.1.trans hpb'', hlt⟩))
    intro r hr
    exact ⟨hr.1, ha'.trans hr.2.1, hr.2.2.trans hb'⟩
  · right
    have hfree : openHSeg y a b ⊆ freeIn J.right.dom S₂ := by
      intro p hp
      refine ⟨hopen hp, ?_⟩
      rintro ⟨e, he, hpe⟩
      exact hmeet ⟨e, he, p, hpe, hp⟩
    obtain ⟨z, hz⟩ := openHSeg_nonempty (y := y) h.lt
    refine ⟨_, mem_regionsIn (hfree hz), ?_⟩
    rw [hseg_inter_eq_openHSeg h]
    exact (isPreconnected_openHSeg y a b).subset_connectedComponentIn hz hfree

/-- **Local shooting / the current region**, for `S₁`: a chord of `C` with a point on `C₁` lies on
a chord of `S₁` or has its open part inside a single region of `S₁`. -/
theorem augChord_subset_or_region_left {S₁ : Set (Set Point)} (hS₁ : S₁ ⊆ augChords J.left)
    {d : Set Point} (hd : d ∈ augChords J.whole) {q : Point} (hq : q ∈ d)
    (hqL : q ∈ J.left.set) :
    (∃ e ∈ S₁, d ⊆ e) ∨ ∃ U ∈ regionsIn J.left.dom S₁, d ∩ J.whole.dom ⊆ U := by
  obtain ⟨y, a, b, h, -, rfl⟩ := hd
  have hy : y ≤ J.left.top.2 := by
    rw [← hq.1]; exact J.left.snd_le_top_of_mem_set hqL
  have hopen : openHSeg y a b ⊆ J.left.dom := by
    intro p hp
    rw [← hseg_inter_eq_openHSeg h] at hp
    exact J.mem_left_dom_of_whole (by rw [hp.1.1]; exact hy) hp.2
  by_cases hmeet : ∃ e ∈ S₁, ∃ p ∈ e, p ∈ openHSeg y a b
  · left
    obtain ⟨e, he, p, hpe, hpo⟩ := hmeet
    obtain ⟨y', a', b', h', -, rfl⟩ := hS₁ he
    refine ⟨hseg y' a' b', he, ?_⟩
    have hpR := hopen hpo
    rw [mem_openHSeg_iff] at hpo
    obtain ⟨hpy', hpa', hpb'⟩ := hpe
    have hyy : y' = y := hpy'.symm.trans hpo.1
    subst hyy
    have ha' : a' ≤ a := by
      by_contra hlt
      push Not at hlt
      have ha'p : a' < p.1 := lt_of_le_of_ne hpa' fun e => h'.left_not (by
        rw [show ((a', y') : Point) = p from Prod.ext e hpy'.symm]; exact hpR)
      exact h'.left_not (hopen (mem_openHSeg_iff.2 ⟨rfl, hlt, ha'p.trans hpo.2.2⟩))
    have hb' : b ≤ b' := by
      by_contra hlt
      push Not at hlt
      have hpb'' : p.1 < b' := lt_of_le_of_ne hpb' fun e => h'.right_not (by
        rw [show ((b', y') : Point) = p from Prod.ext e.symm hpy'.symm]; exact hpR)
      exact h'.right_not (hopen (mem_openHSeg_iff.2 ⟨rfl, hpo.2.1.trans hpb'', hlt⟩))
    intro r hr
    exact ⟨hr.1, ha'.trans hr.2.1, hr.2.2.trans hb'⟩
  · right
    have hfree : openHSeg y a b ⊆ freeIn J.left.dom S₁ := by
      intro p hp
      refine ⟨hopen hp, ?_⟩
      rintro ⟨e, he, hpe⟩
      exact hmeet ⟨e, he, p, hpe, hp⟩
    obtain ⟨z, hz⟩ := openHSeg_nonempty (y := y) h.lt
    refine ⟨_, mem_regionsIn (hfree hz), ?_⟩
    rw [hseg_inter_eq_openHSeg h]
    exact (isPreconnected_openHSeg y a b).subset_connectedComponentIn hz hfree

/-! ### Vertex truncations -/

/-- **Truncations of vertex chords of `S₁` are chords of the fusion**: if the `C₁`-chord of
vertex `k` in direction `σ` is in `S₁` and `σ` is free for `C`, its truncation at `C₂` (the chord
of `C` from that vertex) is a chord of the fusion. -/
theorem truncL_mem_fusion {S₁ S₂ : Set (Set Point)} {k : ℕ} (hk : k ≤ J.m₁) {σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) (hc : J.left.chordSet k σ ∈ S₁) (hfree : J.whole.DirFree k σ) :
    J.truncL k σ ∈ J.fusion S₁ S₂ := by
  rw [← J.whole_chordSet_left hk hσ]
  rcases hσ with rfl | rfl
  · refine Or.inl (Or.inl ⟨_, Or.inl hc, ?_, ?_⟩)
    · rw [lend_chordSet_pos]; exact hfree
    · rw [lend_chordSet_pos]; rfl
  · refine Or.inl (Or.inr ⟨_, Or.inl hc, ?_, ?_⟩)
    · rw [rend_chordSet_neg]; exact hfree
    · rw [rend_chordSet_neg]; rfl

/-- Truncations of vertex chords of `S₂` are chords of the fusion. -/
theorem truncR_mem_fusion {S₁ S₂ : Set (Set Point)} {j : ℕ} (hj : j ≤ J.m₂) {σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) (hc : J.right.chordSet j σ ∈ S₂)
    (hfree : J.whole.DirFree (J.m₁ + j) σ) : J.truncR j σ ∈ J.fusion S₁ S₂ := by
  rw [← J.whole_chordSet_right hj hσ]
  rcases hσ with rfl | rfl
  · refine Or.inl (Or.inl ⟨_, Or.inr hc, ?_, ?_⟩)
    · rw [lend_chordSet_pos, ← whole_vertex_add]; exact hfree
    · rw [lend_chordSet_pos, ← whole_vertex_add]; rfl
  · refine Or.inl (Or.inr ⟨_, Or.inr hc, ?_, ?_⟩)
    · rw [rend_chordSet_neg, ← whole_vertex_add]; exact hfree
    · rw [rend_chordSet_neg, ← whole_vertex_add]; rfl

/-- The **vertex fusion**: the truncations at the other chain of the vertex chords of `S₁` and
`S₂` (in directions free for `C`).  Unlike `fusion`, it only contains vertex chords of `C`. -/
def vfuse (S₁ S₂ : Set (Set Point)) : Set (Set Point) :=
  {d | ∃ k σ, k ≤ J.m₁ ∧ (σ = 1 ∨ σ = -1) ∧ J.whole.DirFree k σ ∧ J.left.chordSet k σ ∈ S₁ ∧
      d = J.truncL k σ} ∪
    {d | ∃ j σ, j ≤ J.m₂ ∧ (σ = 1 ∨ σ = -1) ∧ J.whole.DirFree (J.m₁ + j) σ ∧
      J.right.chordSet j σ ∈ S₂ ∧ d = J.truncR j σ}

/-- The vertex fusion consists of vertex chords of `C`. -/
theorem vfuse_subset_chords (S₁ S₂ : Set (Set Point)) : J.vfuse S₁ S₂ ⊆ J.whole.chords := by
  rintro d (⟨k, σ, hk, hσ, hfree, -, rfl⟩ | ⟨j, σ, hj, hσ, hfree, -, rfl⟩)
  · exact J.truncL_mem_whole_chords hk hσ hfree
  · exact J.truncR_mem_whole_chords hj hσ hfree

/-- The vertex fusion is part of the fusion. -/
theorem vfuse_subset_fusion (S₁ S₂ : Set (Set Point)) : J.vfuse S₁ S₂ ⊆ J.fusion S₁ S₂ := by
  rintro d (⟨k, σ, hk, hσ, hfree, hc, rfl⟩ | ⟨j, σ, hj, hσ, hfree, hc, rfl⟩)
  · exact J.truncL_mem_fusion hk hσ hc hfree
  · exact J.truncR_mem_fusion hj hσ hc hfree

/-- The vertex fusion has at most `2 (|S₁| + |S₂|) + 2` chords.  (The bound
`|S₁| + |S₂| + 1` fails: a chord of `S₁` joining two vertices of `C₁` and crossed by `C₂` gives
two truncations.) -/
theorem ncard_vfuse_le {S₁ S₂ : Set (Set Point)} (h₁ : S₁.Finite) (h₂ : S₂.Finite) :
    (J.vfuse S₁ S₂).ncard ≤ 2 * (S₁.ncard + S₂.ncard) + 2 :=
  (ncard_le_ncard (J.vfuse_subset_fusion S₁ S₂) (J.fusion_finite h₁ h₂)).trans
    (J.ncard_fusion_le h₁ h₂)

/-- **Regions of the vertex fusion**: `|vfuse| + 1 ≤ 2 (|S₁| + |S₂|) + 3` regions. -/
theorem ncard_regions_vfuse (hP : J.P.Simple) {S₁ S₂ : Set (Set Point)} (h₁ : S₁.Finite)
    (h₂ : S₂.Finite) :
    (J.whole.regionsOf (J.vfuse S₁ S₂)).ncard = (J.vfuse S₁ S₂).ncard + 1 ∧
      (J.whole.regionsOf (J.vfuse S₁ S₂)).ncard ≤ 2 * (S₁.ncard + S₂.ncard) + 3 := by
  have h := J.whole.ncard_regionsOf hP (J.vfuse_subset_chords S₁ S₂)
  refine ⟨h, ?_⟩
  rw [h]
  have := J.ncard_vfuse_le h₁ h₂
  omega

/-! ### The overlay and the boundary of the regions of the fusion -/

/-- The free set of the **overlay**: the domain of `C` cut by all the chords of `S₁` and `S₂`
(entirely, not only their end pieces) and by the chords at the shared vertex. -/
def overlayFree (S₁ S₂ : Set (Set Point)) : Set Point :=
  J.whole.dom \ (⋃₀ S₁ ∪ ⋃₀ S₂ ∪ ⋃₀ J.sharedChords)

/-- The overlay is finer than the fusion: its free set lies in the free set of the fusion. -/
theorem overlayFree_subset_fusion {S₁ S₂ : Set (Set Point)} (hS₁ : S₁ ⊆ augChords J.left)
    (hS₂ : S₂ ⊆ augChords J.right) :
    J.overlayFree S₁ S₂ ⊆ freeIn J.whole.dom (J.fusion S₁ S₂) := by
  rintro p ⟨hpD, hp⟩
  refine ⟨hpD, ?_⟩
  rintro ⟨d, hd, hpd⟩
  rcases J.fusion_subset_chord hS₁ hS₂ hd with ⟨c, hc, hdc⟩ | hsh
  · rcases hc with hc | hc
    · exact hp (Or.inl (Or.inl ⟨c, hc, hdc hpd⟩))
    · exact hp (Or.inl (Or.inr ⟨c, hc, hdc hpd⟩))
  · exact hp (Or.inr ⟨d, hsh, hpd⟩)

/-- Every component of the overlay lies in a region of the fusion. -/
theorem overlay_subset_fusion_region {S₁ S₂ : Set (Set Point)} (hS₁ : S₁ ⊆ augChords J.left)
    (hS₂ : S₂ ⊆ augChords J.right) {z : Point} (hz : z ∈ J.overlayFree S₁ S₂) :
    connectedComponentIn (freeIn J.whole.dom (J.fusion S₁ S₂)) z ∈
        regionsIn J.whole.dom (J.fusion S₁ S₂) ∧
      connectedComponentIn (J.overlayFree S₁ S₂) z ⊆
        connectedComponentIn (freeIn J.whole.dom (J.fusion S₁ S₂)) z :=
  ⟨mem_regionsIn (J.overlayFree_subset_fusion hS₁ hS₂ hz),
    connectedComponentIn_mono z (J.overlayFree_subset_fusion hS₁ hS₂)⟩

/-- **The overlay refines `S₁`** (in the box model, after cutting also along the slit of `C₁`):
every component of `overlayFree \ C₁.slit` lies in a region of `S₁`. -/
theorem overlay_refines_left {S₁ S₂ : Set (Set Point)} {z : Point}
    (hz : z ∈ J.overlayFree S₁ S₂ \ J.left.slit) :
    connectedComponentIn (J.left.freeOf S₁) z ∈ J.left.regionsOf S₁ ∧
      connectedComponentIn (J.overlayFree S₁ S₂ \ J.left.slit) z ⊆
        connectedComponentIn (J.left.freeOf S₁) z := by
  have hsub : J.overlayFree S₁ S₂ \ J.left.slit ⊆ J.left.freeOf S₁ := by
    rintro p ⟨⟨hpD, hp⟩, hps⟩
    refine ⟨J.left.mem_dom_iff.2 ⟨J.whole.dom_subset_box hpD,
      fun h => J.whole.not_mem_set_of_mem_dom hpD (J.left_set_subset h), hps⟩, ?_⟩
    exact fun h => hp (Or.inl (Or.inl h))
  exact ⟨⟨z, hsub hz, rfl⟩, connectedComponentIn_mono z hsub⟩

/-- **The overlay refines `S₂`** (after cutting also along the slit of `C₂`). -/
theorem overlay_refines_right {S₁ S₂ : Set (Set Point)} {z : Point}
    (hz : z ∈ J.overlayFree S₁ S₂ \ J.right.slit) :
    connectedComponentIn (J.right.freeOf S₂) z ∈ J.right.regionsOf S₂ ∧
      connectedComponentIn (J.overlayFree S₁ S₂ \ J.right.slit) z ⊆
        connectedComponentIn (J.right.freeOf S₂) z := by
  have hsub : J.overlayFree S₁ S₂ \ J.right.slit ⊆ J.right.freeOf S₂ := by
    rintro p ⟨⟨hpD, hp⟩, hps⟩
    refine ⟨J.right.mem_dom_iff.2 ⟨J.whole.dom_subset_box hpD,
      fun h => J.whole.not_mem_set_of_mem_dom hpD (J.right_set_subset h), hps⟩, ?_⟩
    exact fun h => hp (Or.inl (Or.inr h))
  exact ⟨⟨z, hsub hz, rfl⟩, connectedComponentIn_mono z hsub⟩

/-- **The regions of the fusion are bounded by the obstacle and by pieces of the old chords**:
every boundary point of a region of the fusion is outside the domain of `C`, or on a chord of
`S₁` or `S₂`, or on a chord at the shared vertex. -/
theorem frontier_fusion_region_subset {S₁ S₂ : Set (Set Point)} (hS₁ : S₁ ⊆ augChords J.left)
    (hS₂ : S₂ ⊆ augChords J.right) (h₁ : S₁.Finite) (h₂ : S₂.Finite) {W : Set Point}
    (hW : W ∈ regionsIn J.whole.dom (J.fusion S₁ S₂)) :
    closure W \ W ⊆ J.whole.domᶜ ∪ ⋃₀ S₁ ∪ ⋃₀ S₂ ∪ ⋃₀ J.sharedChords := by
  obtain ⟨z, -, rfl⟩ := hW
  have hO := (augChordSystem J.whole (J.fusion_subset_augChords hS₁ hS₂)
    (J.fusion_finite h₁ h₂)).isOpen_freeIn subset_rfl
  intro p hp
  have hpc := closure_sdiff_connectedComponentIn_subset hO z hp
  by_cases hpD : p ∈ J.whole.dom
  · have hpF : p ∈ ⋃₀ J.fusion S₁ S₂ := by
      by_contra hn
      exact hpc ⟨hpD, hn⟩
    obtain ⟨d, hd, hpd⟩ := hpF
    rcases J.fusion_subset_chord hS₁ hS₂ hd with ⟨c, hc, hdc⟩ | hsh
    · rcases hc with hc | hc
      · exact Or.inl (Or.inl (Or.inr ⟨c, hc, hdc hpd⟩))
      · exact Or.inl (Or.inr ⟨c, hc, hdc hpd⟩)
    · exact Or.inr ⟨d, hsh, hpd⟩
  · exact Or.inl (Or.inl (Or.inl hpD))

/-! ### The overlay as a chord system; the fusion as its contraction -/

/-- The chords of the **overlay map**: all pieces of chords of `S₁ ∪ S₂` in the domain of `C`
(the augmented chords of `C` contained in them), and the chords at the shared vertex. -/
def overlayChords (S₁ S₂ : Set (Set Point)) : Set (Set Point) :=
  {d | d ∈ augChords J.whole ∧ ∃ c ∈ S₁ ∪ S₂, d ⊆ c} ∪ J.sharedChords

/-- The overlay chords are augmented chords of `C`. -/
theorem overlayChords_subset_augChords (S₁ S₂ : Set (Set Point)) :
    J.overlayChords S₁ S₂ ⊆ augChords J.whole := by
  rintro d (⟨hd, -⟩ | hd)
  · exact hd
  · exact chords_subset_augChords J.whole (J.sharedChords_subset_chords hd)

/-- The overlay has finitely many chords. -/
theorem overlayChords_finite {S₁ S₂ : Set (Set Point)} (hS₁ : S₁ ⊆ augChords J.left)
    (hS₂ : S₂ ⊆ augChords J.right) (h₁ : S₁.Finite) (h₂ : S₂.Finite) :
    (J.overlayChords S₁ S₂).Finite := by
  refine (((h₁.union h₂).biUnion fun c _ => finite_augChords_at J.whole (lend c).2).union
    J.sharedChords_finite).subset ?_
  rintro d (⟨hd, c, hc, hdc⟩ | hd)
  · left
    refine mem_biUnion hc ⟨hd, ?_⟩
    obtain ⟨y', a', b', h', -, rfl⟩ := hd
    have hcy : ∃ y a b, a ≤ b ∧ c = hseg y a b := by
      rcases hc with hc | hc
      · obtain ⟨y, a, b, h, -, rfl⟩ := hS₁ hc; exact ⟨y, a, b, h.lt.le, rfl⟩
      · obtain ⟨y, a, b, h, -, rfl⟩ := hS₂ hc; exact ⟨y, a, b, h.lt.le, rfl⟩
    obtain ⟨y, a, b, hab, rfl⟩ := hcy
    have hy : y' = y := (hdc (⟨rfl, le_rfl, h'.lt.le⟩ : ((a', y') : Point) ∈ hseg y' a' b')).1
    rw [lend_hseg hab]
    exact ⟨a', b', by rw [hy]⟩
  · exact Or.inr hd

/-- The fusion is a sub-family of the overlay. -/
theorem fusion_subset_overlayChords {S₁ S₂ : Set (Set Point)} (hS₁ : S₁ ⊆ augChords J.left)
    (hS₂ : S₂ ⊆ augChords J.right) : J.fusion S₁ S₂ ⊆ J.overlayChords S₁ S₂ := by
  intro d hd
  rcases J.fusion_subset_chord hS₁ hS₂ hd with ⟨c, hc, hdc⟩ | hsh
  · exact Or.inl ⟨J.fusion_subset_augChords hS₁ hS₂ hd, c, hc, hdc⟩
  · exact Or.inr hsh

/-- The overlay is a chord system of the domain of `C`. -/
theorem overlayChordSystem {S₁ S₂ : Set (Set Point)} (hS₁ : S₁ ⊆ augChords J.left)
    (hS₂ : S₂ ⊆ augChords J.right) (h₁ : S₁.Finite) (h₂ : S₂.Finite) :
    ChordSystem J.whole.dom (J.overlayChords S₁ S₂) :=
  augChordSystem J.whole (J.overlayChords_subset_augChords S₁ S₂)
    (J.overlayChords_finite hS₁ hS₂ h₁ h₂)

/-- **The free set of the overlay map is the domain of `C` minus all the chords of `S₁`, `S₂`
and the shared-vertex chords**: every point of the domain on a chord of `S₁ ∪ S₂` lies on a
piece of it. -/
theorem freeIn_overlayChords {S₁ S₂ : Set (Set Point)} (hS₁ : S₁ ⊆ augChords J.left)
    (hS₂ : S₂ ⊆ augChords J.right) :
    freeIn J.whole.dom (J.overlayChords S₁ S₂) = J.overlayFree S₁ S₂ := by
  ext p
  constructor
  · rintro ⟨hpD, hp⟩
    refine ⟨hpD, ?_⟩
    have hpiece : ∀ c, c ∈ S₁ ∪ S₂ → p ∉ c := by
      intro c hc hpc
      obtain ⟨y, a, b, hy, hl, hr, rfl⟩ : ∃ y a b : ℝ, y ≤ J.whole.top.2 ∧
          ((a, y) : Point) ∉ J.whole.dom ∧ ((b, y) : Point) ∉ J.whole.dom ∧ c = hseg y a b := by
        rcases hc with hc | hc
        · obtain ⟨y, a, b, h, hy, rfl⟩ := hS₁ hc
          exact ⟨y, a, b, hy.trans J.left_top_le, J.not_mem_whole_dom_of_left hy h.left_not,
            J.not_mem_whole_dom_of_left hy h.right_not, rfl⟩
        · obtain ⟨y, a, b, h, hy, rfl⟩ := hS₂ hc
          exact ⟨y, a, b, hy.trans J.right_top_le, J.not_mem_whole_dom_of_right hy h.left_not,
            J.not_mem_whole_dom_of_right hy h.right_not, rfl⟩
      obtain ⟨hmem, hpt⟩ := throughChord_spec J.whole hpD (by rw [hpc.1]; exact hy)
      exact hp ⟨_, Or.inl ⟨hmem, _, hc, throughChord_subset J.whole hpD hpc hl hr⟩, hpt⟩
    rintro ((⟨c, hc, hpc⟩ | ⟨c, hc, hpc⟩) | ⟨d, hd, hpd⟩)
    · exact hpiece c (Or.inl hc) hpc
    · exact hpiece c (Or.inr hc) hpc
    · exact hp ⟨d, Or.inr hd, hpd⟩
  · rintro ⟨hpD, hp⟩
    refine ⟨hpD, ?_⟩
    rintro ⟨d, (⟨-, c, hc, hdc⟩ | hd), hpd⟩
    · rcases hc with hc | hc
      · exact hp (Or.inl (Or.inl ⟨c, hc, hdc hpd⟩))
      · exact hp (Or.inl (Or.inr ⟨c, hc, hdc hpd⟩))
    · exact hp (Or.inr ⟨d, hd, hpd⟩)

/-- **The regions of the fusion are the contraction of the overlay along the middle pieces.**
If the region `W` of the fusion contains the region `U` of the overlay map, then `W` is the union
of the overlay regions joined to `U` in the dual tree of the overlay through chords of the
overlay that are not in the fusion (the *middle pieces*, `middle_piece_left`), together with the
points of those chords lying in `W`. -/
theorem fusion_region_eq {S₁ S₂ : Set (Set Point)} (hS₁ : S₁ ⊆ augChords J.left)
    (hS₂ : S₂ ⊆ augChords J.right) (h₁ : S₁.Finite) (h₂ : S₂.Finite) {W : Set Point}
    (hW : W ∈ regionsIn J.whole.dom (J.fusion S₁ S₂)) {U : Set Point}
    (hU : U ∈ regionsIn J.whole.dom (J.overlayChords S₁ S₂)) (hUW : U ⊆ W) :
    W = ⋃₀ {V | V ∈ regionsIn J.whole.dom (J.overlayChords S₁ S₂) ∧
          Relation.ReflTransGen (Chain.DualAdjViaIn J.whole.dom (J.overlayChords S₁ S₂)
            (J.overlayChords S₁ S₂ \ J.fusion S₁ S₂)) U V} ∪
      (W ∩ ⋃₀ (J.overlayChords S₁ S₂ \ J.fusion S₁ S₂)) := by
  have hsub := J.fusion_subset_overlayChords hS₁ hS₂
  have heq : J.overlayChords S₁ S₂ \ (J.overlayChords S₁ S₂ \ J.fusion S₁ S₂) =
      J.fusion S₁ S₂ := by
    rw [sdiff_sdiff_right_self]; exact inter_eq_right.2 hsub
  have hinter : J.overlayChords S₁ S₂ ∩ (J.overlayChords S₁ S₂ \ J.fusion S₁ S₂) =
      J.overlayChords S₁ S₂ \ J.fusion S₁ S₂ := inter_eq_right.2 sdiff_subset
  have hW' : W ∈ regionsIn J.whole.dom
      (J.overlayChords S₁ S₂ \ (J.overlayChords S₁ S₂ \ J.fusion S₁ S₂)) := by
    rw [heq]; exact hW
  have := regionsIn_sdiff_eq (J.overlayChordSystem hS₁ hS₂ h₁ h₂) subset_rfl hW' hU hUW
  rwa [hinter] at this

/-- **Middle pieces of chords of `S₁`.**  A piece `d ⊆ c ∈ S₁` of the overlay that is not a chord
of the fusion joins two points of `C₂`; consequently it lies on a chord of `S₂` or its open part
lies in a single region of `S₂`. -/
theorem middle_piece_left {S₁ S₂ : Set (Set Point)}
    (hS₁ : S₁ ⊆ augChords J.left) (hS₂ : S₂ ⊆ augChords J.right) {d c : Set Point}
    (hd : d ∈ augChords J.whole) (hc : c ∈ S₁) (hdc : d ⊆ c) (hdF : d ∉ J.fusion S₁ S₂) :
    lend d ∈ J.right.set ∧ rend d ∈ J.right.set ∧
      ((∃ e ∈ S₂, d ⊆ e) ∨ ∃ U ∈ regionsIn J.right.dom S₂, d ∩ J.whole.dom ⊆ U) := by
  obtain ⟨y', a', b', h', -, rfl, hl', hr'⟩ := augChords_spec hd
  obtain ⟨y, a, b, h, hy, rfl, hl, hr⟩ := augChords_spec (hS₁ hc)
  have hmem : ((a', y') : Point) ∈ hseg y a b := hdc ⟨rfl, le_rfl, h'.lt.le⟩
  have hmem' : ((b', y') : Point) ∈ hseg y a b := hdc ⟨rfl, h'.lt.le, le_rfl⟩
  obtain ⟨hyy, haa, -⟩ := hmem
  obtain ⟨-, -, hbb⟩ := hmem'
  simp only at hyy haa hbb
  subst hyy
  have ha : a < a' := by
    rcases haa.lt_or_eq with h1 | h1
    · exact h1
    · exfalso
      subst h1
      apply hdF
      refine Or.inl (Or.inl ⟨_, Or.inl hc, ?_, ?_⟩)
      · rw [hl]; exact freeAt_of_isHChordIn_left J.whole h'
      · rw [hl]; exact hseg_eq_shoot J.whole h'
  have hb : b' < b := by
    rcases hbb.lt_or_eq with h1 | h1
    · exact h1
    · exfalso
      subst h1
      apply hdF
      refine Or.inl (Or.inr ⟨_, Or.inl hc, ?_, ?_⟩)
      · rw [hr]; exact freeAt_of_isHChordIn_right J.whole h'
      · rw [hr]; exact hseg_eq_shoot_neg J.whole h'
  have hendR : ∀ x, a < x → x < b → ((x, y') : Point) ∉ J.whole.dom →
      ((x, y') : Point) ∈ J.right.set := by
    intro x hx1 hx2 hnd
    by_contra hnr
    exact hnd (J.mem_whole_dom_of_left hy (h.open_mem x hx1 hx2) hnr)
  have hlR : ((a', y') : Point) ∈ J.right.set := hendR a' ha (by linarith [h'.lt]) h'.left_not
  have hrR : ((b', y') : Point) ∈ J.right.set := hendR b' (by linarith [h'.lt]) hb h'.right_not
  refine ⟨by rw [hl']; exact hlR, by rw [hr']; exact hrR, ?_⟩
  exact J.augChord_subset_or_region_right hS₂ hd ⟨rfl, le_rfl, h'.lt.le⟩ hlR

/-- **Middle pieces of chords of `S₂`** join two points of `C₁` and lie on a chord of `S₁` or in a
single region of `S₁`. -/
theorem middle_piece_right {S₁ S₂ : Set (Set Point)}
    (hS₁ : S₁ ⊆ augChords J.left) (hS₂ : S₂ ⊆ augChords J.right) {d c : Set Point}
    (hd : d ∈ augChords J.whole) (hc : c ∈ S₂) (hdc : d ⊆ c) (hdF : d ∉ J.fusion S₁ S₂) :
    lend d ∈ J.left.set ∧ rend d ∈ J.left.set ∧
      ((∃ e ∈ S₁, d ⊆ e) ∨ ∃ U ∈ regionsIn J.left.dom S₁, d ∩ J.whole.dom ⊆ U) := by
  obtain ⟨y', a', b', h', -, rfl, hl', hr'⟩ := augChords_spec hd
  obtain ⟨y, a, b, h, hy, rfl, hl, hr⟩ := augChords_spec (hS₂ hc)
  have hmem : ((a', y') : Point) ∈ hseg y a b := hdc ⟨rfl, le_rfl, h'.lt.le⟩
  have hmem' : ((b', y') : Point) ∈ hseg y a b := hdc ⟨rfl, h'.lt.le, le_rfl⟩
  obtain ⟨hyy, haa, -⟩ := hmem
  obtain ⟨-, -, hbb⟩ := hmem'
  simp only at hyy haa hbb
  subst hyy
  have ha : a < a' := by
    rcases haa.lt_or_eq with h1 | h1
    · exact h1
    · exfalso
      subst h1
      apply hdF
      refine Or.inl (Or.inl ⟨_, Or.inr hc, ?_, ?_⟩)
      · rw [hl]; exact freeAt_of_isHChordIn_left J.whole h'
      · rw [hl]; exact hseg_eq_shoot J.whole h'
  have hb : b' < b := by
    rcases hbb.lt_or_eq with h1 | h1
    · exact h1
    · exfalso
      subst h1
      apply hdF
      refine Or.inl (Or.inr ⟨_, Or.inr hc, ?_, ?_⟩)
      · rw [hr]; exact freeAt_of_isHChordIn_right J.whole h'
      · rw [hr]; exact hseg_eq_shoot_neg J.whole h'
  have hendL : ∀ x, a < x → x < b → ((x, y') : Point) ∉ J.whole.dom →
      ((x, y') : Point) ∈ J.left.set := by
    intro x hx1 hx2 hnd
    by_contra hnl
    exact hnd (J.mem_whole_dom_of_right hy (h.open_mem x hx1 hx2) hnl)
  have hlL : ((a', y') : Point) ∈ J.left.set := hendL a' ha (by linarith [h'.lt]) h'.left_not
  have hrL : ((b', y') : Point) ∈ J.left.set := hendL b' (by linarith [h'.lt]) hb h'.right_not
  refine ⟨by rw [hl']; exact hlL, by rw [hr']; exact hrL, ?_⟩
  exact J.augChord_subset_or_region_left hS₁ hd ⟨rfl, le_rfl, h'.lt.le⟩ hlL

end Junction

end

end Chazelle.Merge
