module

public import Chazelle.Chain.Contraction

/-!
# Chord removal (the semantics used by Chazelle §3.3)

Chazelle restores granularity after a merge "by removing chords" (§3.3, p. 512) and describes
the effect of a removal on the tree of the submap: "the dual graph of a submap is obtained by
contracting the edges of the visibility tree that correspond to the removed chords" (p. 495).
This file gives the Euclidean content of these operations for an arbitrary chord system
`ChordSystem D F` (so it applies both to vertex chords `C.chords` and to augmented families,
`Chazelle.Merge.augChordSystem`), and the chain instances.

## Main results

* **Removing one chord** (`regionsIn_erase`): if `c ∈ S`, the two regions `R₁ ≠ R₂`
  of `S` touched by `c` merge, together with the open chord `c ∩ D`, into the single region
  `R₁ ∪ R₂ ∪ (c ∩ D)` of `S \ {c}`; every other region is unchanged:
  `regionsIn D (S \ {c}) = (regionsIn D S \ {R₁, R₂}) ∪ {R₁ ∪ R₂ ∪ (c ∩ D)}`.
  (This is `regionsIn_insert` read backwards.)
* **Removing a set of chords** (`regionsIn_sdiff_eq`): for `R` removed from `S`, a
  region `W` of `S \ R` containing the region `U` of `S` is the union of the regions of `S`
  reachable from `U` in the dual tree of `S` through chords of `S ∩ R`, together with the
  points of the removed chords inside `W`.  Every region of `S \ R` contains a region of `S`
  (`exists_regionsIn_subset`) and every region of `S` lies in exactly one region of
  `S \ R`.
* **The dual tree after removal is the contraction** (`dualAdjIn_sdiff_iff`): two
  regions `W, W'` of `T ⊆ S` are adjacent in the dual graph of `T` iff some regions `U ⊆ W`,
  `V ⊆ W'` of `S` are adjacent in the dual graph of `S` through a chord of `T`.  Together with
  the fibre description (`Chazelle.Chain.ChordSystem.sameRegion_iff_reflTransGen`: two regions
  of `S` lie in the same region of `T` iff they are joined through chords of `S \ T`), this says
  that the dual tree of `T` is the quotient of the dual tree of `S` by the edges of the removed
  chords.  The key geometric step is `not_subset_of_touches`: the two regions of `S`
  on the two sides of a chord that is kept lie in different regions of `T`.
* **Characterisation** (`regionsIn_sdiff_char`, `regionsIn_sdiff_eq_merged`): the regions of
  `S \ R` are exactly the sets `mergedRegion D S R U` (`U` a region of `S`): the union of the
  regions of `S` joined to `U` through removed chords and of the open parts of the removed chords
  touching them.
* **Counting** (`ncard_regionsIn_sdiff`): removing `k` chords of `S` removes exactly
  `k` regions.
-/

namespace Chazelle.Merge

@[expose] public section

open Set Filter Topology Metric
open Chazelle.Chain (ChordSystem freeIn regionsIn TouchesIn DualAdjIn DualAdjViaIn SameRegionIn
  mem_regionsIn regionsIn_subset regionsIn_nonempty regionsIn_eq_component regionsIn_disjoint_of_ne
  regionsIn_eq_or_disjoint freeIn_anti exists_regionsIn_superset regionsIn_eq_sUnion
  regionsIn_eq_of_subset)

variable {D : Set Point} {F : Set (Set Point)}

/-! ### Removing one chord -/

/-- **Removing one chord merges exactly its two regions.**  For `c ∈ S ⊆ F`, the chord `c`
touches exactly two regions `R₁ ≠ R₂` of `S`; in `S \ {c}` they merge with the open chord into
the region `R₁ ∪ R₂ ∪ (c ∩ D)`, and all other regions of `S` remain regions of `S \ {c}`. -/
theorem regionsIn_erase (hF : ChordSystem D F) {S : Set (Set Point)} (hS : S ⊆ F)
    {c : Set Point} (hc : c ∈ S) :
    ∃ R₁ R₂ : Set Point, R₁ ≠ R₂ ∧ R₁ ∈ regionsIn D S ∧ R₂ ∈ regionsIn D S ∧
      (∀ W ∈ regionsIn D S, TouchesIn D c W ↔ W = R₁ ∨ W = R₂) ∧
      R₁ ∪ R₂ ∪ (c ∩ D) ∈ regionsIn D (S \ {c}) ∧
      regionsIn D (S \ {c}) = (regionsIn D S \ {R₁, R₂}) ∪ {R₁ ∪ R₂ ∪ (c ∩ D)} := by
  have hS' : S \ {c} ⊆ F := fun _ h => hS h.1
  have hcS' : c ∉ S \ {c} := fun h => h.2 rfl
  have hins : insert c (S \ {c}) = S := insert_sdiff_singleton.trans (insert_eq_of_mem hc)
  obtain ⟨R, hR, hcR, R₁, R₂, hne, hunion, hR₁, hR₂, heq⟩ :=
    hF.regionsIn_insert hS' (hS hc) hcS'
  have htouch := hF.touches_iff_of_split hS' (hS hc) hcS' hR hcR hunion hR₁ hR₂ heq
  rw [hins] at hR₁ hR₂ heq htouch
  have hRD : R ⊆ D := fun p hp => (regionsIn_subset hR hp).1
  have hReq : R = R₁ ∪ R₂ ∪ (c ∩ D) := by
    ext p
    constructor
    · intro hp
      by_cases hpc : p ∈ c
      · exact Or.inr ⟨hpc, hRD hp⟩
      · left
        rw [hunion]
        exact ⟨hp, hpc⟩
    · rintro (hp | hp)
      · rw [hunion] at hp
        exact hp.1
      · exact hcR hp
  have hR₁R : R₁ ⊆ R := fun p hp => by
    have : p ∈ R₁ ∪ R₂ := Or.inl hp
    rw [hunion] at this
    exact this.1
  have hR₂R : R₂ ⊆ R := fun p hp => by
    have : p ∈ R₁ ∪ R₂ := Or.inr hp
    rw [hunion] at this
    exact this.1
  refine ⟨R₁, R₂, hne, hR₁, hR₂, htouch, hReq ▸ hR, ?_⟩
  rw [← hReq]
  ext W
  constructor
  · intro hW
    by_cases hWR : W = R
    · exact Or.inr (mem_singleton_iff.2 hWR)
    · left
      have hWS : W ∈ regionsIn D S := by rw [heq]; exact Or.inl ⟨hW, hWR⟩
      refine ⟨hWS, ?_⟩
      have hdisj := regionsIn_disjoint_of_ne hW hR hWR
      rintro (rfl | rfl)
      · obtain ⟨p, hp⟩ := regionsIn_nonempty hR₁
        exact hdisj.notMem_of_mem_left hp (hR₁R hp)
      · obtain ⟨p, hp⟩ := regionsIn_nonempty hR₂
        exact hdisj.notMem_of_mem_left hp (hR₂R hp)
  · rintro (⟨hWS, hW12⟩ | hW)
    · rw [heq] at hWS
      rcases hWS with h | h
      · exact h.1
      · exact absurd h hW12
    · rw [mem_singleton_iff.1 hW]
      exact hR

/-- The merged region contains both regions of the removed chord. -/
theorem regionsIn_erase_subset (hF : ChordSystem D F) {S : Set (Set Point)}
    (hS : S ⊆ F) {c : Set Point} (hc : c ∈ S) {U : Set Point} (hU : U ∈ regionsIn D S)
    (hcU : TouchesIn D c U) :
    ∃ W ∈ regionsIn D (S \ {c}), U ⊆ W ∧ c ∩ D ⊆ W := by
  obtain ⟨R₁, R₂, -, -, -, htouch, hW, -⟩ := regionsIn_erase hF hS hc
  refine ⟨_, hW, ?_, fun p hp => Or.inr hp⟩
  rcases (htouch U hU).1 hcU with rfl | rfl
  · exact fun p hp => Or.inl (Or.inl hp)
  · exact fun p hp => Or.inl (Or.inr hp)

/-! ### Removing a set of chords -/

/-- **The regions after removing a set of chords.**  Let `S ⊆ F` and remove the chords of `R`.
If the region `W` of `S \ R` contains the region `U` of `S`, then `W` consists of the regions of
`S` reachable from `U` in the dual graph of `S` through removed chords (chords of `S ∩ R`),
together with the points of the removed chords that lie in `W`. -/
theorem regionsIn_sdiff_eq (hF : ChordSystem D F) {S : Set (Set Point)}
    (hS : S ⊆ F) {R : Set (Set Point)} {W : Set Point} (hW : W ∈ regionsIn D (S \ R))
    {U : Set Point} (hU : U ∈ regionsIn D S) (hUW : U ⊆ W) :
    W = ⋃₀ {V | V ∈ regionsIn D S ∧
          Relation.ReflTransGen (DualAdjViaIn D S (S ∩ R)) U V} ∪ (W ∩ ⋃₀ (S ∩ R)) := by
  have hT : S \ R ⊆ S := sdiff_subset
  have h1 := regionsIn_eq_sUnion hT hW
  rw [sdiff_sdiff_right_self] at h1
  have hset : {V | V ∈ regionsIn D S ∧ V ⊆ W} =
      {V | V ∈ regionsIn D S ∧ Relation.ReflTransGen (DualAdjViaIn D S (S ∩ R)) U V} := by
    ext V
    constructor
    · rintro ⟨hV, hVW⟩
      have := (hF.subset_iff_reflTransGen hS hT hW hU hUW hV).1 hVW
      rw [sdiff_sdiff_right_self] at this
      exact ⟨hV, this⟩
    · rintro ⟨hV, hrel⟩
      refine ⟨hV, (hF.subset_iff_reflTransGen hS hT hW hU hUW hV).2 ?_⟩
      rw [sdiff_sdiff_right_self]
      exact hrel
  rw [hset] at h1
  exact h1

/-- **Every region of a coarser submap contains a region of the finer one.** -/
theorem exists_regionsIn_subset (hF : ChordSystem D F) {S T : Set (Set Point)}
    (hS : S ⊆ F) (hT : T ⊆ S) {W : Set Point} (hW : W ∈ regionsIn D T) :
    ∃ U ∈ regionsIn D S, U ⊆ W := by
  obtain ⟨p, hp⟩ := regionsIn_nonempty hW
  have hpT : p ∈ freeIn D T := regionsIn_subset hW hp
  -- a point `q` of `W` that is free for `S` gives the region `connectedComponentIn _ q`
  have key : ∀ q ∈ W, q ∈ freeIn D S → ∃ U ∈ regionsIn D S, U ⊆ W := by
    intro q hqW hqS
    refine ⟨_, mem_regionsIn hqS, ?_⟩
    rw [regionsIn_eq_component hW hqW]
    exact connectedComponentIn_mono q (freeIn_anti D hT)
  by_cases hpS : p ∈ freeIn D S
  · exact key p hp hpS
  · -- `p` lies on a chord `c ∈ S \ T`; a point just above `p` is free for `S` and still in `W`
    have hpD : p ∈ D := hpT.1
    obtain ⟨c, hcS, hpc⟩ : ∃ c ∈ S, p ∈ c := by
      by_contra hcon
      push Not at hcon
      exact hpS ⟨hpD, fun ⟨c, hc, hpc⟩ => hcon c hc hpc⟩
    obtain ⟨ε₀, hε₀, hsep⟩ := hF.chord_separates_in hS hcS hpc hpD
    have hWo : IsOpen W := hF.regionsIn_open (hT.trans hS) hW
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hWo p hp
    set ε := min ε₀ δ / 2 with hε
    have hε0 : 0 < ε := by rw [hε]; exact half_pos (lt_min hε₀ hδ)
    have hεε₀ : ε < ε₀ := by rw [hε]; linarith [min_le_left ε₀ δ, lt_min hε₀ hδ]
    have hεδ : ε < δ := by rw [hε]; linarith [min_le_right ε₀ δ, lt_min hε₀ hδ]
    obtain ⟨hq, -, -⟩ := hsep ε hε0 hεε₀
    refine key _ (hball ?_) hq
    rw [mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    simp only [sub_self, abs_zero, add_sub_cancel_left, abs_of_pos hε0]
    exact max_lt hδ hεδ

/-- A point is in the closure of a set containing the points just above it. -/
theorem mem_closure_of_above {A : Set Point} {z : Point} {ε : ℝ} (hε : 0 < ε)
    (hA : ∀ e, 0 < e → e ≤ ε → ((z.1, z.2 + e) : Point) ∈ A) : z ∈ closure A := by
  rw [Metric.mem_closure_iff]
  intro δ hδ
  have he0 : 0 < min ε (δ / 2) := lt_min hε (half_pos hδ)
  refine ⟨_, hA _ he0 (min_le_left _ _), ?_⟩
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
  simp only [sub_self, abs_zero, sub_add_cancel_left, abs_neg, abs_of_pos he0]
  exact max_lt hδ (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ))

/-- A point is in the closure of a set containing the points just below it. -/
theorem mem_closure_of_below {A : Set Point} {z : Point} {ε : ℝ} (hε : 0 < ε)
    (hA : ∀ e, 0 < e → e ≤ ε → ((z.1, z.2 - e) : Point) ∈ A) : z ∈ closure A := by
  rw [Metric.mem_closure_iff]
  intro δ hδ
  have he0 : 0 < min ε (δ / 2) := lt_min hε (half_pos hδ)
  refine ⟨_, hA _ he0 (min_le_left _ _), ?_⟩
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
  simp only [sub_self, abs_zero, sub_sub_cancel, abs_of_pos he0]
  exact max_lt hδ (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ))

/-- **The two sides of a chord.**  For a chord `c ∈ S` and a point `z` of `c` in the domain,
there are two distinct regions `Aup, Adn` of `S`, both touched by `c`, containing the points
`z + (0, e)`, resp. `z - (0, e)`, for all small `e > 0`. -/
theorem exists_sides (hF : ChordSystem D F) {S : Set (Set Point)} (hS : S ⊆ F)
    {c : Set Point} (hc : c ∈ S) {z : Point} (hz : z ∈ c) (hzD : z ∈ D) :
    ∃ Aup Adn : Set Point, Aup ∈ regionsIn D S ∧ Adn ∈ regionsIn D S ∧ Aup ≠ Adn ∧
      TouchesIn D c Aup ∧ TouchesIn D c Adn ∧
      ∃ ε > (0 : ℝ), ∀ e, 0 < e → e ≤ ε →
        ((z.1, z.2 + e) : Point) ∈ Aup ∧ ((z.1, z.2 - e) : Point) ∈ Adn := by
  obtain ⟨ε₀, hε₀, hsep⟩ := hF.chord_separates_in hS hc hz hzD
  have hε0 : 0 < ε₀ / 2 := half_pos hε₀
  have hεε₀ : ε₀ / 2 < ε₀ := half_lt_self hε₀
  obtain ⟨hp, hq, hne⟩ := hsep (ε₀ / 2) hε0 hεε₀
  -- the vertical segments `z + (0, [e, ε])` and `z - (0, [e, ε])` are free
  have hup : ∀ e, 0 < e → e ≤ ε₀ / 2 → ((z.1, z.2 + e) : Point) ∈
      connectedComponentIn (freeIn D S) ((z.1, z.2 + ε₀ / 2) : Point) := by
    intro e he heε
    have hsub : (fun s : ℝ => ((z.1, z.2 + s) : Point)) '' Icc e (ε₀ / 2) ⊆ freeIn D S := by
      rintro _ ⟨s, hs, rfl⟩
      exact (hsep s (he.trans_le hs.1) (hs.2.trans_lt hεε₀)).1
    have hconn : IsPreconnected ((fun s : ℝ => ((z.1, z.2 + s) : Point)) '' Icc e (ε₀ / 2)) :=
      isPreconnected_Icc.image _
        (by fun_prop : Continuous fun s : ℝ => ((z.1, z.2 + s) : Point)).continuousOn
    exact hconn.subset_connectedComponentIn ⟨ε₀ / 2, ⟨heε, le_rfl⟩, rfl⟩ hsub
      ⟨e, ⟨le_rfl, heε⟩, rfl⟩
  have hdn : ∀ e, 0 < e → e ≤ ε₀ / 2 → ((z.1, z.2 - e) : Point) ∈
      connectedComponentIn (freeIn D S) ((z.1, z.2 - ε₀ / 2) : Point) := by
    intro e he heε
    have hsub : (fun s : ℝ => ((z.1, z.2 - s) : Point)) '' Icc e (ε₀ / 2) ⊆ freeIn D S := by
      rintro _ ⟨s, hs, rfl⟩
      exact (hsep s (he.trans_le hs.1) (hs.2.trans_lt hεε₀)).2.1
    have hconn : IsPreconnected ((fun s : ℝ => ((z.1, z.2 - s) : Point)) '' Icc e (ε₀ / 2)) :=
      isPreconnected_Icc.image _
        (by fun_prop : Continuous fun s : ℝ => ((z.1, z.2 - s) : Point)).continuousOn
    exact hconn.subset_connectedComponentIn ⟨ε₀ / 2, ⟨heε, le_rfl⟩, rfl⟩ hsub
      ⟨e, ⟨le_rfl, heε⟩, rfl⟩
  exact ⟨_, _, mem_regionsIn hp, mem_regionsIn hq, hne,
    ⟨z, ⟨hz, hzD⟩, mem_closure_of_above hε0 hup⟩, ⟨z, ⟨hz, hzD⟩, mem_closure_of_below hε0 hdn⟩,
    ε₀ / 2, hε0, fun e he heε => ⟨hup e he heε, hdn e he heε⟩⟩

/-- A chord touching a set touches every superset. -/
theorem touchesIn_mono {c U W : Set Point} (h : TouchesIn D c U) (hUW : U ⊆ W) :
    TouchesIn D c W := by
  obtain ⟨z, hz, hzU⟩ := h
  exact ⟨z, hz, closure_mono hUW hzU⟩

/-- **The two sides of a kept chord stay separated.**  If `c ∈ T ⊆ S` and `U ≠ V` are regions of
`S` both touched by `c`, then no region of `T` contains both. -/
theorem not_subset_of_touches (hF : ChordSystem D F) {S T : Set (Set Point)}
    (hS : S ⊆ F) (hT : T ⊆ S) {c : Set Point} (hc : c ∈ T) {U V : Set Point}
    (hU : U ∈ regionsIn D S) (hV : V ∈ regionsIn D S) (hne : U ≠ V) (hcU : TouchesIn D c U)
    (hcV : TouchesIn D c V) {W : Set Point} (hW : W ∈ regionsIn D T) (hUW : U ⊆ W) :
    ¬ V ⊆ W := by
  intro hVW
  obtain ⟨z, ⟨hz, hzD⟩, -⟩ := id hcU
  obtain ⟨Aup, Adn, hAup, hAdn, -, hcup, hcdn, ε, hε, hside⟩ := exists_sides hF hS (hT hc) hz hzD
  obtain ⟨R₁, R₂, -, htouch⟩ := hF.touches_iff hS (hT hc)
  have hsub : ∀ X ∈ regionsIn D S, TouchesIn D c X → X ⊆ W := by
    intro X hX hcX
    have hX' := (htouch X hX).1 hcX
    have hU' := (htouch U hU).1 hcU
    have hV' := (htouch V hV).1 hcV
    rcases hX' with hX' | hX' <;> rcases hU' with hU' | hU' <;> rcases hV' with hV' | hV'
    · exact absurd (hU'.trans hV'.symm) hne
    · rw [hX', ← hU']; exact hUW
    · rw [hX', ← hV']; exact hVW
    · exact absurd (hU'.trans hV'.symm) hne
    · exact absurd (hU'.trans hV'.symm) hne
    · rw [hX', ← hV']; exact hVW
    · rw [hX', ← hU']; exact hUW
    · exact absurd (hU'.trans hV'.symm) hne
  have hup' := hsub Aup hAup hcup
  have hdn' := hsub Adn hAdn hcdn
  obtain ⟨ε₁, hε₁, hsepT⟩ := hF.chord_separates_in (hT.trans hS) hc hz hzD
  have he0 : 0 < min ε ε₁ / 2 := half_pos (lt_min hε hε₁)
  have heε : min ε ε₁ / 2 ≤ ε := by linarith [min_le_left ε ε₁, lt_min hε hε₁]
  have heε₁ : min ε ε₁ / 2 < ε₁ := by linarith [min_le_right ε ε₁, lt_min hε hε₁]
  obtain ⟨-, -, hneT⟩ := hsepT _ he0 heε₁
  obtain ⟨hp, hq⟩ := hside _ he0 heε
  apply hneT
  rw [← regionsIn_eq_component hW (hup' hp), ← regionsIn_eq_component hW (hdn' hq)]

/-- Two distinct elements of a two-element set are its two elements, in some order. -/
theorem eq_pair_of_ne {α : Type} {Y₁ Y₂ a b : α} (ha : a = Y₁ ∨ a = Y₂) (hb : b = Y₁ ∨ b = Y₂)
    (hab : a ≠ b) : (a = Y₁ ∧ b = Y₂) ∨ (a = Y₂ ∧ b = Y₁) := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact absurd rfl hab
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩
  · exact absurd rfl hab

/-- **The dual tree after removal is the contraction.**  For `T ⊆ S ⊆ F`, two regions `W, W'`
of `T` are adjacent in the dual graph of `T` iff they contain regions `U ⊆ W`, `V ⊆ W'` of `S`
that are adjacent in the dual graph of `S` through a chord of `T`.  (The vertices of the dual
graph of `T` are the classes of regions of `S` joined through removed chords:
`ChordSystem.sameRegion_iff_reflTransGen`, `exists_regionsIn_subset`.) -/
theorem dualAdjIn_sdiff_iff (hF : ChordSystem D F) {S T : Set (Set Point)}
    (hS : S ⊆ F) (hT : T ⊆ S) {W W' : Set Point} (hW : W ∈ regionsIn D T)
    (hW' : W' ∈ regionsIn D T) :
    DualAdjIn D T W W' ↔ ∃ U V : Set Point, U ∈ regionsIn D S ∧ V ∈ regionsIn D S ∧ U ⊆ W ∧
      V ⊆ W' ∧ DualAdjViaIn D S T U V := by
  constructor
  · rintro ⟨-, -, hne, c, hc, hcW, hcW'⟩
    obtain ⟨z, ⟨hz, hzD⟩, -⟩ := id hcW
    obtain ⟨Aup, Adn, hAup, hAdn, hAne, hcup, hcdn, -⟩ := exists_sides hF hS (hT hc) hz hzD
    obtain ⟨Xup, hXup, hAupX⟩ := exists_regionsIn_superset hT hAup
    obtain ⟨Xdn, hXdn, hAdnX⟩ := exists_regionsIn_superset hT hAdn
    have hXne : Xup ≠ Xdn := by
      rintro rfl
      exact not_subset_of_touches hF hS hT hc hAup hAdn hAne hcup hcdn hXup hAupX hAdnX
    obtain ⟨Y₁, Y₂, -, htouch⟩ := hF.touches_iff (hT.trans hS) hc
    have h1 := eq_pair_of_ne ((htouch W hW).1 hcW) ((htouch W' hW').1 hcW') hne
    have h2 := eq_pair_of_ne ((htouch Xup hXup).1 (touchesIn_mono hcup hAupX))
      ((htouch Xdn hXdn).1 (touchesIn_mono hcdn hAdnX)) hXne
    have hadj : DualAdjViaIn D S T Aup Adn := ⟨hAup, hAdn, hAne, c, hc, hcup, hcdn⟩
    rcases h1 with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rcases h2 with ⟨e3, e4⟩ | ⟨e3, e4⟩
    · exact ⟨Aup, Adn, hAup, hAdn, by rw [e1, ← e3]; exact hAupX, by rw [e2, ← e4]; exact hAdnX, hadj⟩
    · exact ⟨Adn, Aup, hAdn, hAup, by rw [e1, ← e4]; exact hAdnX, by rw [e2, ← e3]; exact hAupX,
        hadj.symm⟩
    · exact ⟨Adn, Aup, hAdn, hAup, by rw [e1, ← e4]; exact hAdnX, by rw [e2, ← e3]; exact hAupX,
        hadj.symm⟩
    · exact ⟨Aup, Adn, hAup, hAdn, by rw [e1, ← e3]; exact hAupX, by rw [e2, ← e4]; exact hAdnX, hadj⟩
  · rintro ⟨U, V, hU, hV, hUW, hVW', -, -, hneUV, c, hc, hcU, hcV⟩
    refine ⟨hW, hW', ?_, c, hc, touchesIn_mono hcU hUW, touchesIn_mono hcV hVW'⟩
    rintro rfl
    exact not_subset_of_touches hF hS hT hc hU hV hneUV hcU hcV hW hUW hVW'

/-- Every region of `S` lies in exactly one region of the coarser submap `T ⊆ S`. -/
theorem existsUnique_regionsIn_superset {S T : Set (Set Point)} (hT : T ⊆ S)
    {U : Set Point} (hU : U ∈ regionsIn D S) : ∃! W, W ∈ regionsIn D T ∧ U ⊆ W := by
  obtain ⟨W, hW, hUW⟩ := exists_regionsIn_superset hT hU
  exact ⟨W, ⟨hW, hUW⟩, fun W' ⟨hW', hUW'⟩ =>
    regionsIn_eq_of_subset hW' hW (regionsIn_nonempty hU) hUW' hUW⟩

/-- **Counting**: removing the chords of `R` from `S` removes exactly `|S ∩ R|` regions. -/
theorem ncard_regionsIn_sdiff (hF : ChordSystem D F) (hD : IsPreconnected D)
    (hne : D.Nonempty) {S : Set (Set Point)} (hS : S ⊆ F) (R : Set (Set Point)) :
    (regionsIn D (S \ R)).ncard + (S ∩ R).ncard = (regionsIn D S).ncard := by
  rw [hF.ncard_regionsIn hD hne (sdiff_subset.trans hS), hF.ncard_regionsIn hD hne hS]
  have := ncard_inter_add_ncard_sdiff_eq_ncard S R (hF.finite.subset hS)
  omega

/-! ### Boundaries of regions and the merged regions -/

/-- The boundary points of a component of an open set of the plane lie outside the open set. -/
theorem closure_sdiff_connectedComponentIn_subset {O : Set Point} (hO : IsOpen O) (z : Point) :
    closure (connectedComponentIn O z) \ connectedComponentIn O z ⊆ Oᶜ := by
  rintro p ⟨hpc, hpW⟩ hpO
  apply hpW
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hO p hpO
  obtain ⟨b, hbW, hbp⟩ := Metric.mem_closure_iff.1 hpc r hr
  have hbB : b ∈ ball p r := by rw [mem_ball, dist_comm]; exact hbp
  have hzO : z ∈ O := by
    by_contra hz
    rw [connectedComponentIn_eq_empty hz] at hbW
    exact hbW
  have hconn : IsPreconnected (connectedComponentIn O z ∪ ball p r) :=
    IsPreconnected.union b hbW hbB isPreconnected_connectedComponentIn
      (convex_ball p r).isPreconnected
  have hsub := hconn.subset_connectedComponentIn (Or.inl (mem_connectedComponentIn hzO))
    (union_subset (connectedComponentIn_subset O z) hball)
  exact hsub (Or.inr (mem_ball_self hr))

/-- The region of `S \ R` generated by a region `U` of `S`: the regions of `S` joined to `U` in the
dual graph of `S` through removed chords (chords of `S ∩ R`), together with the open parts of
the removed chords touching them. -/
def mergedRegion (D : Set Point) (S R : Set (Set Point)) (U : Set Point) : Set Point :=
  ⋃₀ {V | V ∈ regionsIn D S ∧ Relation.ReflTransGen (DualAdjViaIn D S (S ∩ R)) U V} ∪
    ⋃₀ {X | ∃ c ∈ S ∩ R, X = c ∩ D ∧ ∃ V ∈ regionsIn D S,
      Relation.ReflTransGen (DualAdjViaIn D S (S ∩ R)) U V ∧ TouchesIn D c V}

/-- **The region of `S \ R` containing a region `U` of `S` is `mergedRegion D S R U`.** -/
theorem regionsIn_sdiff_eq_merged (hF : ChordSystem D F) {S : Set (Set Point)} (hS : S ⊆ F)
    {R : Set (Set Point)} {W : Set Point} (hW : W ∈ regionsIn D (S \ R)) {U : Set Point}
    (hU : U ∈ regionsIn D S) (hUW : U ⊆ W) : W = mergedRegion D S R U := by
  have hT : S \ R ⊆ S := sdiff_subset
  have hrel : ∀ V ∈ regionsIn D S,
      (V ⊆ W ↔ Relation.ReflTransGen (DualAdjViaIn D S (S ∩ R)) U V) := by
    intro V hV
    have := hF.subset_iff_reflTransGen hS hT hW hU hUW hV
    rwa [sdiff_sdiff_right_self] at this
  have hWeq := regionsIn_sdiff_eq hF hS hW hU hUW
  obtain ⟨w, hwF, hWc⟩ := hW
  have hO : IsOpen (freeIn D (S \ R)) := hF.isOpen_freeIn (hT.trans hS)
  -- the open part of a removed chord is free for `S \ R`
  have hcfree : ∀ c ∈ S ∩ R, c ∩ D ⊆ freeIn D (S \ R) := fun c hc =>
    hF.chord_inter_subset_freeIn (hT.trans hS) (hS hc.1) fun h => h.2 hc.2
  unfold mergedRegion
  conv_lhs => rw [hWeq]
  congr 1
  ext p
  constructor
  · rintro ⟨hpW, c, hc, hpc⟩
    have hpD : p ∈ D := (hWc ▸ connectedComponentIn_subset _ _ : W ⊆ freeIn D (S \ R)) hpW |>.1
    obtain ⟨Aup, _Adn, hAup, _hAdn, _hne, hcup, _hcdn, ε, hε, hside⟩ := exists_sides hF hS hc.1 hpc hpD
    -- the vertical segment from `p` up to `p + (0, ε)` is free for `S \ R`
    have hseg : (fun s : ℝ => ((p.1, p.2 + s) : Point)) '' Icc 0 ε ⊆ freeIn D (S \ R) := by
      rintro _ ⟨s, hs, rfl⟩
      rcases hs.1.lt_or_eq with hs0 | hs0
      · exact freeIn_anti D hT (regionsIn_subset hAup (hside s hs0 hs.2).1)
      · have hps : ((p.1, p.2 + s) : Point) = p := by rw [← hs0, add_zero]
        show ((p.1, p.2 + s) : Point) ∈ _
        rw [hps]
        exact (hWc ▸ connectedComponentIn_subset _ _ : W ⊆ freeIn D (S \ R)) hpW
    have hconn : IsPreconnected ((fun s : ℝ => ((p.1, p.2 + s) : Point)) '' Icc 0 ε) :=
      isPreconnected_Icc.image _
        (by fun_prop : Continuous fun s : ℝ => ((p.1, p.2 + s) : Point)).continuousOn
    have hsubW : (fun s : ℝ => ((p.1, p.2 + s) : Point)) '' Icc 0 ε ⊆ W := by
      rw [regionsIn_eq_component ⟨w, hwF, hWc⟩ hpW]
      exact hconn.subset_connectedComponentIn ⟨0, ⟨le_rfl, hε.le⟩, by simp⟩ hseg
    have hqW : ((p.1, p.2 + ε) : Point) ∈ W := hsubW ⟨ε, ⟨hε.le, le_rfl⟩, rfl⟩
    have hAW : Aup ⊆ W := by
      rw [regionsIn_eq_component hAup (hside ε hε le_rfl).1,
        regionsIn_eq_component ⟨w, hwF, hWc⟩ hqW]
      exact connectedComponentIn_mono _ (freeIn_anti D hT)
    exact ⟨c ∩ D, ⟨c, hc, rfl, Aup, hAup, (hrel Aup hAup).1 hAW, hcup⟩, hpc, hpD⟩
  · rintro ⟨X, ⟨c, hc, rfl, V, hV, hUV, hcV⟩, hpX⟩
    have hVW : V ⊆ W := (hrel V hV).2 hUV
    obtain ⟨z, hz, hzV⟩ := hcV
    have hzF := hcfree c hc hz
    have hzW : z ∈ W := by
      by_contra hzW
      have := closure_sdiff_connectedComponentIn_subset hO w
        ⟨hWc ▸ closure_mono hVW hzV, hWc ▸ hzW⟩
      exact this hzF
    have hsub : c ∩ D ⊆ W := by
      rw [regionsIn_eq_component ⟨w, hwF, hWc⟩ hzW]
      exact (hF.chord_inter_nonempty_isPreconnected (hS hc.1)).2.subset_connectedComponentIn hz
        (hcfree c hc)
    exact ⟨hsub hpX, c, hc, hpX.1⟩

/-- **Characterisation of the regions after removal**: the regions of `S \ R` are exactly the
merged regions `mergedRegion D S R U` of the regions `U` of `S`. -/
theorem regionsIn_sdiff_char (hF : ChordSystem D F) {S : Set (Set Point)} (hS : S ⊆ F)
    (R : Set (Set Point)) :
    regionsIn D (S \ R) = mergedRegion D S R '' regionsIn D S := by
  ext W
  constructor
  · intro hW
    obtain ⟨U, hU, hUW⟩ := exists_regionsIn_subset hF hS sdiff_subset hW
    exact ⟨U, hU, (regionsIn_sdiff_eq_merged hF hS hW hU hUW).symm⟩
  · rintro ⟨U, hU, rfl⟩
    obtain ⟨W, hW, hUW⟩ := exists_regionsIn_superset (sdiff_subset : S \ R ⊆ S) hU
    rw [← regionsIn_sdiff_eq_merged hF hS hW hU hUW]
    exact hW

/-! ### The chain instances -/

section ChainInstance

variable (C : Chain)

/-- **Removing one chord of a chain submap** merges exactly its two regions. -/
theorem regionsOf_erase {S : Set (Set Point)} (hS : S ⊆ C.chords) {c : Set Point} (hc : c ∈ S) :
    ∃ R₁ R₂ : Set Point, R₁ ≠ R₂ ∧ R₁ ∈ C.regionsOf S ∧ R₂ ∈ C.regionsOf S ∧
      (∀ W ∈ C.regionsOf S, TouchesIn C.dom c W ↔ W = R₁ ∨ W = R₂) ∧
      R₁ ∪ R₂ ∪ (c ∩ C.dom) ∈ C.regionsOf (S \ {c}) ∧
      C.regionsOf (S \ {c}) = (C.regionsOf S \ {R₁, R₂}) ∪ {R₁ ∪ R₂ ∪ (c ∩ C.dom)} :=
  regionsIn_erase C.chordSystem hS hc

/-- **Removing a set of chords of a chain submap**: a region of `S \ R` is the union of the
regions of `S` joined to any one of them through removed chords, plus the removed chord points
inside it. -/
theorem regionsOf_sdiff_eq {S : Set (Set Point)} (hS : S ⊆ C.chords) {R : Set (Set Point)}
    {W : Set Point} (hW : W ∈ C.regionsOf (S \ R)) {U : Set Point} (hU : U ∈ C.regionsOf S)
    (hUW : U ⊆ W) :
    W = ⋃₀ {V | V ∈ C.regionsOf S ∧
          Relation.ReflTransGen (C.DualAdjVia S (S ∩ R)) U V} ∪ (W ∩ ⋃₀ (S ∩ R)) :=
  regionsIn_sdiff_eq C.chordSystem hS hW hU hUW

/-- Every region of a coarser chain submap contains a region of the finer one. -/
theorem exists_regionsOf_subset {S T : Set (Set Point)} (hS : S ⊆ C.chords) (hT : T ⊆ S)
    {W : Set Point} (hW : W ∈ C.regionsOf T) : ∃ U ∈ C.regionsOf S, U ⊆ W :=
  exists_regionsIn_subset C.chordSystem hS hT hW

/-- **Contraction for chain submaps**: adjacency in the dual tree of `T ⊆ S` is adjacency of
contained regions of `S` through a chord of `T`. -/
theorem chain_dualAdj_sdiff_iff {S T : Set (Set Point)} (hS : S ⊆ C.chords) (hT : T ⊆ S)
    {W W' : Set Point} (hW : W ∈ C.regionsOf T) (hW' : W' ∈ C.regionsOf T) :
    DualAdjIn C.dom T W W' ↔ ∃ U V : Set Point, U ∈ C.regionsOf S ∧ V ∈ C.regionsOf S ∧
      U ⊆ W ∧ V ⊆ W' ∧ C.DualAdjVia S T U V :=
  dualAdjIn_sdiff_iff C.chordSystem hS hT hW hW'

/-- Removing `k` chords of a chain submap removes exactly `k` regions. -/
theorem ncard_regionsOf_sdiff (hP : C.P.Simple) {S : Set (Set Point)} (hS : S ⊆ C.chords)
    (R : Set (Set Point)) :
    (C.regionsOf (S \ R)).ncard + (S ∩ R).ncard = (C.regionsOf S).ncard :=
  ncard_regionsIn_sdiff C.chordSystem (C.dom_connected hP) C.dom_nonempty hS R

/-- **Regions after removal, chain version**: the regions of `S \ R` are the merged regions of the
regions of `S`. -/
theorem regionsOf_sdiff_char {S : Set (Set Point)} (hS : S ⊆ C.chords) (R : Set (Set Point)) :
    C.regionsOf (S \ R) = mergedRegion C.dom S R '' C.regionsOf S :=
  regionsIn_sdiff_char C.chordSystem hS R

end ChainInstance

end

end Chazelle.Merge
