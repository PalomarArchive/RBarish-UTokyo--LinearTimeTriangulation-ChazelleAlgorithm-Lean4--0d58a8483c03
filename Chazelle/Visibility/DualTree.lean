module

public import Chazelle.Visibility.Submap
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# The dual graph of a submap is a tree

For a submap `S ⊆ chords P` of a simple polygon `P`, the *dual graph* has the regions of `S`
as vertices, and two distinct regions are adjacent when some chord of `S` *touches* both
(`Touches P c U`: an interior point of `c` lies in the closure of `U`).

* `touches_iff`: every chord of `S` touches exactly two regions of `S` (the two regions produced
  by `regionsOf_insert` when the chord is added to `S \ {c}`), so each chord contributes exactly
  one edge.
* `dualGraph_reachable`: the dual graph is connected, by induction on `S` (adding a chord splits
  one vertex into two adjacent vertices).
* `dual_isTree`: the dual graph on the regions (`dualTree P S`, the induced graph on
  `regionsOf P S`) is a tree: it is connected with at most `S.ncard` edges on `S.ncard + 1`
  vertices (`Mathlib`'s `SimpleGraph.isTree_iff_connected_and_card`).
* `dualTree_card_edgeSet`: it has exactly `S.ncard` edges.
-/

namespace Chazelle.Visibility

@[expose] public section

open Set Filter Topology Metric
open Chazelle.Jordan

/-! ### Touching -/

/-- A chord `c` *touches* a set `U`: some interior point of `c` lies in the closure of `U`. -/
def Touches (P : Polygon) (c U : Set Point) : Prop := ∃ z ∈ c \ P.boundary, z ∈ closure U

/-- The centre of a half-disk is in its closure. -/
theorem mem_closure_halfDisk {w : Point} {r τ : ℝ} (hτ : τ = 1 ∨ τ = -1) (hr : 0 < r) :
    w ∈ closure (halfDisk w r τ) := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  set s := min ε r / 2 with hs
  have hs0 : 0 < s := by rw [hs]; exact half_pos (lt_min hε hr)
  have hsε : s < ε := by rw [hs]; linarith [min_le_left ε r]
  have hsr : s < r := by rw [hs]; linarith [min_le_right ε r]
  refine ⟨(w.1, w.2 + τ * s), vert_mem_halfDisk hτ hs0 hsr, ?_⟩
  rw [dist_comm, dist_eq_norm, Prod.norm_def]
  simp only [Geometry.sub_fst, Geometry.sub_snd, sub_self, norm_zero, add_sub_cancel_left,
    Real.norm_eq_abs, abs_mul, abs_of_pos hs0]
  rcases hτ with rfl | rfl <;> simp [hsε, hε]

/-- Both regions produced by splitting along `c` are touched by `c`. -/
theorem touches_of_subset_split {P : Polygon} (hP : P.Simple) {S : Set (Set Point)}
    (hS : S ⊆ chords P) {c : Set Point} (hc : c ∈ chords P) (hcS : c ∉ S) {R : Set Point}
    (hR : R ∈ regionsOf P S) (hcR : c \ P.boundary ⊆ R) {U : Set Point}
    (hU : U ∈ regionsOf P (insert c S)) (hUR : U ⊆ R) : Touches P c U := by
  obtain ⟨z₀, hz₀⟩ := (chord_sdiff_nonempty_isPreconnected hP hc).1
  obtain ⟨u, hu⟩ := regionsOf_nonempty hU
  have hReq : R = connectedComponentIn (freeOf P S) z₀ := regionsOf_eq_component hR (hcR hz₀)
  have huR : u ∈ connectedComponentIn (freeOf P S) z₀ := hReq ▸ hUR hu
  obtain ⟨w, hw, r, hr, τ, hτ, -, hsub⟩ := exists_halfDisk_subset hP hS hc hcS hz₀ hU hu huR
  exact ⟨w, hw, closure_mono hsub (mem_closure_halfDisk hτ hr)⟩

/-- **A chord touches exactly the two regions it separates.**  With the data of
`regionsOf_insert`, a region of `insert c S` is touched by `c` iff it is `R₁` or `R₂`. -/
theorem touches_iff_of_split {P : Polygon} (hP : P.Simple) {S : Set (Set Point)}
    (hS : S ⊆ chords P) {c : Set Point} (hc : c ∈ chords P) (hcS : c ∉ S) {R : Set Point}
    (hR : R ∈ regionsOf P S) (hcR : c \ P.boundary ⊆ R) {R₁ R₂ : Set Point}
    (hunion : R₁ ∪ R₂ = R \ c) (hR₁ : R₁ ∈ regionsOf P (insert c S))
    (hR₂ : R₂ ∈ regionsOf P (insert c S))
    (heq : regionsOf P (insert c S) = (regionsOf P S \ {R}) ∪ {R₁, R₂}) :
    ∀ W ∈ regionsOf P (insert c S), Touches P c W ↔ W = R₁ ∨ W = R₂ := by
  have hR₁R : R₁ ⊆ R := fun p hp => by
    have : p ∈ R₁ ∪ R₂ := Or.inl hp
    rw [hunion] at this
    exact this.1
  have hR₂R : R₂ ⊆ R := fun p hp => by
    have : p ∈ R₁ ∪ R₂ := Or.inr hp
    rw [hunion] at this
    exact this.1
  intro W hW
  constructor
  · rintro ⟨z, hz, hzW⟩
    by_contra hnot
    push Not at hnot
    have hW' : W ∈ regionsOf P S \ {R} := by
      rw [heq] at hW
      rcases hW with h | h
      · exact h
      · simp only [mem_insert_iff, mem_singleton_iff] at h
        rcases h with rfl | rfl
        · exact absurd rfl hnot.1
        · exact absurd rfl hnot.2
    rw [Set.mem_sdiff, mem_singleton_iff] at hW'
    have hdisj : Disjoint (closure W) R :=
      (regionsOf_disjoint_of_ne hW'.1 hR hW'.2).closure_left (regionsOf_open hP hS hR)
    exact hdisj.notMem_of_mem_left hzW (hcR hz)
  · rintro (rfl | rfl)
    · exact touches_of_subset_split hP hS hc hcS hR hcR hR₁ hR₁R
    · exact touches_of_subset_split hP hS hc hcS hR hcR hR₂ hR₂R

/-- Every chord of a submap touches exactly two regions of it, and they are distinct. -/
theorem touches_iff {P : Polygon} (hP : P.Simple) {S : Set (Set Point)} (hS : S ⊆ chords P)
    {c : Set Point} (hc : c ∈ S) :
    ∃ R₁ R₂ : Set Point, R₁ ≠ R₂ ∧ ∀ W ∈ regionsOf P S, Touches P c W ↔ W = R₁ ∨ W = R₂ := by
  have hS' : S \ {c} ⊆ chords P := fun _ h => hS h.1
  have hcS' : c ∉ S \ {c} := fun h => h.2 rfl
  have hins : insert c (S \ {c}) = S := insert_sdiff_singleton.trans (insert_eq_of_mem hc)
  obtain ⟨R, hR, hcR, R₁, R₂, hne, hunion, hR₁, hR₂, heq⟩ :=
    regionsOf_insert hP hS' (hS hc) hcS'
  refine ⟨R₁, R₂, hne, ?_⟩
  have := touches_iff_of_split hP hS' (hS hc) hcS' hR hcR hunion hR₁ hR₂ heq
  rwa [hins] at this

/-- If a chord `c' ≠ c` touches `R` and `R₁ ∪ R₂ = R \ c`, then it touches `R₁` or `R₂`. -/
theorem touches_split_or {P : Polygon} (hP : P.Simple) {c c' : Set Point} (hc : c ∈ chords P)
    (hc' : c' ∈ chords P) (hne : c ≠ c') {R R₁ R₂ : Set Point} (hunion : R₁ ∪ R₂ = R \ c)
    (h : Touches P c' R) : Touches P c' R₁ ∨ Touches P c' R₂ := by
  obtain ⟨z, hz, hzR⟩ := h
  have hsub : R ⊆ R₁ ∪ R₂ ∪ c := by
    intro p hp
    by_cases hpc : p ∈ c
    · exact Or.inr hpc
    · left
      rw [hunion]
      exact ⟨hp, hpc⟩
  have hcl : closure R ⊆ closure R₁ ∪ closure R₂ ∪ c := by
    refine (closure_mono hsub).trans ?_
    rw [closure_union, closure_union, (chords_isClosed hc).closure_eq]
  rcases hcl hzR with (h1 | h2) | h3
  · exact Or.inl ⟨z, hz, h1⟩
  · exact Or.inr ⟨z, hz, h2⟩
  · exact absurd (chords_inter_subset_boundary hP hc hc' hne ⟨h3, hz.1⟩) hz.2

/-! ### The dual graph -/

/-- Adjacency of the dual graph of `S`: two distinct regions of `S` touched by a common chord
of `S`. -/
def DualAdj (P : Polygon) (S : Set (Set Point)) (U V : Set Point) : Prop :=
  U ∈ regionsOf P S ∧ V ∈ regionsOf P S ∧ U ≠ V ∧ ∃ c ∈ S, Touches P c U ∧ Touches P c V

theorem DualAdj.symm {P : Polygon} {S : Set (Set Point)} {U V : Set Point} (h : DualAdj P S U V) :
    DualAdj P S V U := by
  obtain ⟨hU, hV, hne, c, hc, h1, h2⟩ := h
  exact ⟨hV, hU, hne.symm, c, hc, h2, h1⟩

/-- The dual graph of the submap `S`, on the ambient type `Set Point`: vertices outside
`regionsOf P S` are isolated. -/
def dualGraph (P : Polygon) (S : Set (Set Point)) : SimpleGraph (Set Point) where
  Adj := DualAdj P S
  symm := ⟨fun _ _ (h : DualAdj P S _ _) => h.symm⟩
  loopless := ⟨fun _ (h : DualAdj P S _ _) => h.2.2.1 rfl⟩

theorem dualGraph_adj (P : Polygon) (S : Set (Set Point)) (U V : Set Point) :
    (dualGraph P S).Adj U V ↔ DualAdj P S U V := Iff.rfl

/-- The dual graph on the regions of `S`: the induced subgraph of `dualGraph P S` on
`regionsOf P S`. -/
abbrev dualTree (P : Polygon) (S : Set (Set Point)) : SimpleGraph (regionsOf P S) :=
  (dualGraph P S).induce (regionsOf P S)

/-- The two regions touched by a chord are adjacent in the dual graph. -/
theorem dualGraph_adj_of_touches {P : Polygon} {S : Set (Set Point)} {c : Set Point} (hc : c ∈ S)
    {U V : Set Point} (hU : U ∈ regionsOf P S) (hV : V ∈ regionsOf P S) (hne : U ≠ V)
    (h1 : Touches P c U) (h2 : Touches P c V) : (dualGraph P S).Adj U V :=
  ⟨hU, hV, hne, c, hc, h1, h2⟩

/-! ### Connectivity -/

/-- The inductive step of connectivity: if the dual graph of `S` is connected on its regions,
so is the dual graph of `insert c S`. -/
theorem dualGraph_reachable_insert {P : Polygon} (hP : P.Simple) {S : Set (Set Point)}
    (hS : S ⊆ chords P) {c : Set Point} (hc : c ∈ chords P) (hcS : c ∉ S)
    (ih : ∀ U ∈ regionsOf P S, ∀ V ∈ regionsOf P S, (dualGraph P S).Reachable U V) :
    ∀ U ∈ regionsOf P (insert c S), ∀ V ∈ regionsOf P (insert c S),
      (dualGraph P (insert c S)).Reachable U V := by
  obtain ⟨R, hR, hcR, R₁, R₂, hne, hunion, hR₁, hR₂, heq⟩ := regionsOf_insert hP hS hc hcS
  have htouch := touches_iff_of_split hP hS hc hcS hR hcR hunion hR₁ hR₂ heq
  set G' := dualGraph P (insert c S) with hG'
  have hR₁R : R₁ ⊆ R := fun p hp => by
    have : p ∈ R₁ ∪ R₂ := Or.inl hp
    rw [hunion] at this
    exact this.1
  have hR₂R : R₂ ⊆ R := fun p hp => by
    have : p ∈ R₁ ∪ R₂ := Or.inr hp
    rw [hunion] at this
    exact this.1
  have hadj12 : G'.Adj R₁ R₂ :=
    dualGraph_adj_of_touches (mem_insert c S) hR₁ hR₂ hne ((htouch R₁ hR₁).2 (Or.inl rfl))
      ((htouch R₂ hR₂).2 (Or.inr rfl))
  -- old regions other than `R` differ from the two new ones
  have hnotR : ∀ V ∈ regionsOf P S, V ≠ R → V ≠ R₁ ∧ V ≠ R₂ := by
    intro V hV hVR
    have hdisj := regionsOf_disjoint_of_ne hV hR hVR
    constructor
    · rintro rfl
      obtain ⟨p, hp⟩ := regionsOf_nonempty hR₁
      exact hdisj.notMem_of_mem_left hp (hR₁R hp)
    · rintro rfl
      obtain ⟨p, hp⟩ := regionsOf_nonempty hR₂
      exact hdisj.notMem_of_mem_left hp (hR₂R hp)
  have hold : ∀ V ∈ regionsOf P S, V ≠ R → V ∈ regionsOf P (insert c S) := by
    intro V hV hVR
    rw [heq]
    exact Or.inl ⟨hV, hVR⟩
  -- the map from old regions to new regions
  let φ : Set Point → Set Point := fun U => if U = R then R₁ else U
  have hφR : φ R = R₁ := by simp [φ]
  have hφ : ∀ U, U ≠ R → φ U = U := fun U h => by simp [φ, h]
  -- an old edge at `R` becomes an edge at `R₁` or `R₂`
  have hedgeR : ∀ V ∈ regionsOf P S, V ≠ R → ∀ c' ∈ S, Touches P c' R → Touches P c' V →
      G'.Reachable R₁ V := by
    intro V hV hVR c' hc' hR' hV'
    have hV'' : V ∈ regionsOf P (insert c S) := hold V hV hVR
    have hne' := hnotR V hV hVR
    have hcc' : c ≠ c' := fun h => hcS (h ▸ hc')
    rcases touches_split_or hP hc (hS hc') hcc' hunion hR' with h1 | h2
    · exact (dualGraph_adj_of_touches (mem_insert_of_mem c hc') hR₁ hV'' hne'.1.symm h1
        hV').reachable
    · exact hadj12.reachable.trans
        (dualGraph_adj_of_touches (mem_insert_of_mem c hc') hR₂ hV'' hne'.2.symm h2 hV').reachable
  have hlift : ∀ U V, (dualGraph P S).Adj U V → G'.Reachable (φ U) (φ V) := by
    intro U V hUV
    obtain ⟨hU, hV, hUV', c', hc', hU', hV'⟩ := hUV
    by_cases hUR : U = R
    · subst hUR
      have hVR : V ≠ U := Ne.symm hUV'
      rw [hφR, hφ V hVR]
      exact hedgeR V hV hVR c' hc' hU' hV'
    · by_cases hVR : V = R
      · subst hVR
        rw [hφR, hφ U hUR]
        exact (hedgeR U hU hUR c' hc' hV' hU').symm
      · rw [hφ U hUR, hφ V hVR]
        exact (dualGraph_adj_of_touches (mem_insert_of_mem c hc') (hold U hU hUR) (hold V hV hVR)
          hUV' hU' hV').reachable
  have hreach : ∀ U V, (dualGraph P S).Reachable U V → G'.Reachable (φ U) (φ V) := by
    intro U V h
    rw [SimpleGraph.reachable_iff_reflTransGen] at h
    induction h with
    | refl => exact SimpleGraph.Reachable.refl _
    | tail _ hab ih' => exact ih'.trans (hlift _ _ hab)
  -- every new region reaches `R₁`
  have hcover : ∀ U ∈ regionsOf P (insert c S), G'.Reachable U R₁ := by
    intro U hU
    rw [heq] at hU
    rcases hU with ⟨hU, hUR⟩ | hU
    · rw [mem_singleton_iff] at hUR
      have := hreach U R (ih U hU R hR)
      rwa [hφ U hUR, hφR] at this
    · simp only [mem_insert_iff, mem_singleton_iff] at hU
      rcases hU with rfl | rfl
      · exact SimpleGraph.Reachable.refl _
      · exact hadj12.reachable.symm
  intro U hU V hV
  exact (hcover U hU).trans (hcover V hV).symm

/-- **The dual graph is connected**: any two regions of a submap are joined by a walk. -/
theorem dualGraph_reachable {P : Polygon} (hP : P.Simple) {S : Set (Set Point)}
    (hS : S ⊆ chords P) :
    ∀ U ∈ regionsOf P S, ∀ V ∈ regionsOf P S, (dualGraph P S).Reachable U V := by
  have hfin : S.Finite := (chords_finite P).subset hS
  induction S, hfin using Set.Finite.induction_on with
  | empty =>
    intro U hU V hV
    rw [regionsOf_empty hP, mem_singleton_iff] at hU hV
    rw [hU, hV]
  | @insert c S hcS hSfin ih =>
    have hS' : S ⊆ chords P := (subset_insert c S).trans hS
    exact dualGraph_reachable_insert hP hS' (hS (mem_insert c S)) hcS (ih hS')

/-- The regions of a submap form a nonempty set. -/
theorem regionsOf_nonempty_set {P : Polygon} (hP : P.Simple) {S : Set (Set Point)}
    (hS : S ⊆ chords P) : (regionsOf P S).Nonempty :=
  nonempty_of_ncard_ne_zero (by rw [ncard_regionsOf hP hS]; omega)

/-- The dual graph on the regions is connected. -/
theorem dualTree_connected {P : Polygon} (hP : P.Simple) {S : Set (Set Point)}
    (hS : S ⊆ chords P) : (dualTree P S).Connected := by
  have : Nonempty (regionsOf P S) := (regionsOf_nonempty_set hP hS).to_subtype
  refine ⟨fun u v => ?_⟩
  have h := dualGraph_reachable hP hS u u.2 v v.2
  rw [SimpleGraph.reachable_iff_reflTransGen] at h
  have key : ∀ W (_ : Relation.ReflTransGen (dualGraph P S).Adj u W),
      ∀ hW : W ∈ regionsOf P S, (dualTree P S).Reachable u ⟨W, hW⟩ := by
    intro W h
    induction h with
    | refl => intro hW; exact SimpleGraph.Reachable.refl _
    | @tail W V _ hWV ih =>
      intro hV
      have hW : W ∈ regionsOf P S := hWV.1
      have hadj : (dualTree P S).Adj ⟨W, hW⟩ ⟨V, hV⟩ := hWV
      exact (ih hW).trans hadj.reachable
  exact key v h v.2

/-! ### Counting edges -/

open Classical in
/-- The edge of the dual graph contributed by a chord `c ∈ S`: the (unordered) pair of the two
regions it touches.  (Junk value for a chord touching fewer or more regions.) -/
noncomputable def edgeOf (P : Polygon) (S : Set (Set Point)) (c : Set Point) :
    Sym2 (Set Point) :=
  if h : ∃ R₁ R₂ : Set Point, R₁ ≠ R₂ ∧ ∀ W ∈ regionsOf P S, Touches P c W ↔ W = R₁ ∨ W = R₂
  then s(Classical.choose h, Classical.choose (Classical.choose_spec h))
  else s(∅, ∅)

/-- Every edge of the dual graph is the edge of one of its chords. -/
theorem edge_eq_edgeOf {P : Polygon} (hP : P.Simple) {S : Set (Set Point)} (hS : S ⊆ chords P)
    {U V : Set Point} (hUV : (dualGraph P S).Adj U V) : ∃ c ∈ S, s(U, V) = edgeOf P S c := by
  obtain ⟨hU, hV, hne, c, hc, hU', hV'⟩ := hUV
  refine ⟨c, hc, ?_⟩
  have h := touches_iff hP hS hc
  unfold edgeOf
  rw [dite_eq_left h]
  obtain ⟨hne', hspec⟩ := Classical.choose_spec (Classical.choose_spec h)
  rcases (hspec U hU).1 hU' with rfl | rfl <;> rcases (hspec V hV).1 hV' with rfl | rfl
  · exact absurd rfl hne
  · rfl
  · exact Sym2.eq_swap
  · exact absurd rfl hne

/-- The edge set of the dual graph is contained in the image of `S` under `edgeOf`. -/
theorem dualGraph_edgeSet_subset {P : Polygon} (hP : P.Simple) {S : Set (Set Point)}
    (hS : S ⊆ chords P) : (dualGraph P S).edgeSet ⊆ edgeOf P S '' S := by
  intro e he
  induction e using Sym2.ind with
  | h U V =>
    rw [SimpleGraph.mem_edgeSet] at he
    obtain ⟨c, hc, heq⟩ := edge_eq_edgeOf hP hS he
    exact ⟨c, hc, heq.symm⟩

/-- The dual graph has at most `S.ncard` edges. -/
theorem dualGraph_card_edgeSet_le {P : Polygon} (hP : P.Simple) {S : Set (Set Point)}
    (hS : S ⊆ chords P) : Nat.card (dualGraph P S).edgeSet ≤ S.ncard := by
  have hfin : S.Finite := (chords_finite P).subset hS
  rw [Nat.card_coe_set_eq]
  calc (dualGraph P S).edgeSet.ncard
      ≤ (edgeOf P S '' S).ncard := ncard_le_ncard (dualGraph_edgeSet_subset hP hS) (hfin.image _)
    _ ≤ S.ncard := ncard_image_le hfin

/-- The dual graph on the regions has at most `S.ncard` edges. -/
theorem dualTree_card_edgeSet_le {P : Polygon} (hP : P.Simple) {S : Set (Set Point)}
    (hS : S ⊆ chords P) : Nat.card (dualTree P S).edgeSet ≤ S.ncard := by
  have hfin : S.Finite := (chords_finite P).subset hS
  have : Finite (dualGraph P S).edgeSet :=
    ((hfin.image _).subset (dualGraph_edgeSet_subset hP hS)).to_subtype
  calc Nat.card (dualTree P S).edgeSet
      ≤ Nat.card (dualGraph P S).edgeSet :=
        Nat.card_le_card_of_injective _
          (SimpleGraph.Embedding.mapEdgeSet (SimpleGraph.Embedding.induce (regionsOf P S))).injective
    _ ≤ S.ncard := dualGraph_card_edgeSet_le hP hS

/-! ### The tree -/

/-- **The dual graph of a submap is a tree** (Chazelle's Lemma 2.2, interior version): the graph
on the regions of `S ⊆ chords P` in which two regions are adjacent when a chord of `S` touches
both is connected and acyclic. -/
theorem dual_isTree {P : Polygon} (hP : P.Simple) {S : Set (Set Point)} (hS : S ⊆ chords P) :
    (dualTree P S).IsTree := by
  have : Finite (regionsOf P S) := (regionsOf_finite hP hS).to_subtype
  rw [SimpleGraph.isTree_iff_connected_and_card]
  have hconn := dualTree_connected hP hS
  refine ⟨hconn, ?_⟩
  have h1 := hconn.card_vert_le_card_edgeSet_add_one
  have h2 := dualTree_card_edgeSet_le hP hS
  have h3 : Nat.card (regionsOf P S) = S.ncard + 1 := by
    rw [Nat.card_coe_set_eq, ncard_regionsOf hP hS]
  omega

/-- The dual tree has exactly `S.ncard` edges. -/
theorem dualTree_card_edgeSet {P : Polygon} (hP : P.Simple) {S : Set (Set Point)}
    (hS : S ⊆ chords P) : Nat.card (dualTree P S).edgeSet = S.ncard := by
  have : Finite (regionsOf P S) := (regionsOf_finite hP hS).to_subtype
  have h1 := (dualTree_connected hP hS).card_vert_le_card_edgeSet_add_one
  have h2 := dualTree_card_edgeSet_le hP hS
  have h3 : Nat.card (regionsOf P S) = S.ncard + 1 := by
    rw [Nat.card_coe_set_eq, ncard_regionsOf hP hS]
  omega

/-- The dual tree is acyclic. -/
theorem dualTree_isAcyclic {P : Polygon} (hP : P.Simple) {S : Set (Set Point)}
    (hS : S ⊆ chords P) : (dualTree P S).IsAcyclic :=
  (dual_isTree hP hS).isAcyclic

/-- The dual tree of the full visibility map. -/
theorem dual_isTree_visibilityMap {P : Polygon} (hP : P.Simple) :
    (dualTree P (chords P)).IsTree :=
  dual_isTree hP (subset_refl _)

/-! ### Contraction: the regions of a coarser submap -/

/-- Adjacency in the dual graph of `S` *through a chord of `E`*: two distinct regions of `S`
touched by a common chord of `E`.  (`DualAdj P S = DualAdjVia P S S`.) -/
def DualAdjVia (P : Polygon) (S E : Set (Set Point)) (U V : Set Point) : Prop :=
  U ∈ regionsOf P S ∧ V ∈ regionsOf P S ∧ U ≠ V ∧ ∃ c ∈ E, Touches P c U ∧ Touches P c V

theorem dualAdj_iff_dualAdjVia (P : Polygon) (S : Set (Set Point)) (U V : Set Point) :
    DualAdj P S U V ↔ DualAdjVia P S S U V := Iff.rfl

theorem DualAdjVia.symm {P : Polygon} {S E : Set (Set Point)} {U V : Set Point}
    (h : DualAdjVia P S E U V) : DualAdjVia P S E V U := by
  obtain ⟨hU, hV, hne, c, hc, h1, h2⟩ := h
  exact ⟨hV, hU, hne.symm, c, hc, h2, h1⟩

theorem DualAdjVia.mono {P : Polygon} {S E E' : Set (Set Point)} (hE : E ⊆ E') {U V : Set Point}
    (h : DualAdjVia P S E U V) : DualAdjVia P S E' U V := by
  obtain ⟨hU, hV, hne, c, hc, h1, h2⟩ := h
  exact ⟨hU, hV, hne, c, hE hc, h1, h2⟩

/-- The reflexive-transitive closure of a symmetric relation is symmetric. -/
theorem reflTransGen_symm {α : Type} {r : α → α → Prop} (hr : ∀ a b, r a b → r b a) {a b : α}
    (h : Relation.ReflTransGen r a b) : Relation.ReflTransGen r b a := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact Relation.ReflTransGen.head (hr _ _ hbc) ih

/-- Two sets lie in a common region of the submap `T`. -/
def SameRegion (P : Polygon) (T : Set (Set Point)) (U V : Set Point) : Prop :=
  ∃ W ∈ regionsOf P T, U ⊆ W ∧ V ⊆ W

theorem SameRegion.symm {P : Polygon} {T : Set (Set Point)} {U V : Set Point}
    (h : SameRegion P T U V) : SameRegion P T V U := by
  obtain ⟨W, hW, h1, h2⟩ := h
  exact ⟨W, hW, h2, h1⟩

theorem SameRegion.mono {P : Polygon} {T : Set (Set Point)} {U V U' V' : Set Point}
    (h : SameRegion P T U V) (hU : U' ⊆ U) (hV : V' ⊆ V) : SameRegion P T U' V' := by
  obtain ⟨W, hW, h1, h2⟩ := h
  exact ⟨W, hW, hU.trans h1, hV.trans h2⟩

/-- Two regions containing a common nonempty set coincide. -/
theorem regionsOf_eq_of_subset {P : Polygon} {T : Set (Set Point)} {W W' : Set Point}
    (hW : W ∈ regionsOf P T) (hW' : W' ∈ regionsOf P T) {U : Set Point} (hU : U.Nonempty)
    (h1 : U ⊆ W) (h2 : U ⊆ W') : W = W' := by
  obtain ⟨p, hp⟩ := hU
  rw [regionsOf_eq_component hW (h1 hp), regionsOf_eq_component hW' (h2 hp)]

theorem SameRegion.trans {P : Polygon} {T : Set (Set Point)} {U V X : Set Point}
    (h1 : SameRegion P T U V) (h2 : SameRegion P T V X) (hV : V.Nonempty) :
    SameRegion P T U X := by
  obtain ⟨W, hW, hUW, hVW⟩ := h1
  obtain ⟨W', hW', hVW', hXW'⟩ := h2
  rw [regionsOf_eq_of_subset hW hW' hV hVW hVW'] at hUW
  exact ⟨W', hW', hUW, hXW'⟩

/-- Every region of a submap lies in a region of any coarser submap. -/
theorem exists_regionsOf_superset {P : Polygon} {S T : Set (Set Point)} (hT : T ⊆ S)
    {U : Set Point} (hU : U ∈ regionsOf P S) : ∃ W ∈ regionsOf P T, U ⊆ W := by
  obtain ⟨u, hu, rfl⟩ := hU
  have huT : u ∈ freeOf P T := freeOf_anti P hT hu
  exact ⟨_, mem_regionsOf huT, connectedComponentIn_mono u (freeOf_anti P hT)⟩

theorem sameRegion_self {P : Polygon} {S T : Set (Set Point)} (hT : T ⊆ S) {U : Set Point}
    (hU : U ∈ regionsOf P S) : SameRegion P T U U := by
  obtain ⟨W, hW, hUW⟩ := exists_regionsOf_superset hT hU
  exact ⟨W, hW, hUW, hUW⟩

/-- Two regions of `T` lie in a common region of `T` iff they are equal. -/
theorem sameRegion_iff_eq {P : Polygon} {T : Set (Set Point)} {U V : Set Point}
    (hU : U ∈ regionsOf P T) (hV : V ∈ regionsOf P T) : SameRegion P T U V ↔ U = V := by
  constructor
  · rintro ⟨W, hW, hUW, hVW⟩
    rw [regionsOf_eq_of_subset hU hW (regionsOf_nonempty hU) subset_rfl hUW,
      regionsOf_eq_of_subset hV hW (regionsOf_nonempty hV) subset_rfl hVW]
  · rintro rfl
    exact ⟨U, hU, subset_rfl, subset_rfl⟩

/-- A subset of a region `W` of `T` and a region of `S ⊇ T` containing it lie in `W`. -/
theorem subset_of_sameRegion_superset {P : Polygon} {S T : Set (Set Point)} (hT : T ⊆ S)
    {U U' W : Set Point} (hU' : U' ∈ regionsOf P S) (hUU' : U ⊆ U') (hU : U.Nonempty)
    (hW : W ∈ regionsOf P T) (hUW : U ⊆ W) : U' ⊆ W := by
  obtain ⟨W', hW', hU'W'⟩ := exists_regionsOf_superset hT hU'
  rw [regionsOf_eq_of_subset hW hW' hU hUW (hUU'.trans hU'W')]
  exact hU'W'

/-- The contraction statement, in the form used for the induction: for disjoint `T` and `D`
with `T ∪ D ⊆ chords P`, two regions of `T ∪ D` lie in a common region of `T` iff they are
joined in the dual graph of `T ∪ D` by a walk through chords of `D` only. -/
theorem sameRegion_iff_reflTransGen_aux {P : Polygon} (hP : P.Simple) {D : Set (Set Point)}
    (hD : D.Finite) :
    ∀ T : Set (Set Point), Disjoint T D → T ∪ D ⊆ chords P →
      ∀ U ∈ regionsOf P (T ∪ D), ∀ V ∈ regionsOf P (T ∪ D),
        SameRegion P T U V ↔ Relation.ReflTransGen (DualAdjVia P (T ∪ D) D) U V := by
  induction D, hD using Set.Finite.induction_on with
  | empty =>
    intro T _ hT U hU V hV
    rw [union_empty] at hU hV ⊢
    rw [sameRegion_iff_eq hU hV, Relation.reflTransGen_iff_eq, eq_comm]
    rintro W ⟨-, -, -, c, hc, -⟩
    exact hc
  | @insert c D hcD hDfin ih =>
    intro T hTD hsub U' hU' V' hV'
    have hTD' : Disjoint T D := hTD.mono_right (subset_insert c D)
    have hcT : c ∉ T := fun h => hTD.notMem_of_mem_left h (mem_insert c D)
    set S := T ∪ D with hSdef
    have hS : S ⊆ chords P := (union_subset_union_right T (subset_insert c D)).trans hsub
    have hc : c ∈ chords P := hsub (Or.inr (mem_insert c D))
    have hcS : c ∉ S := fun h => h.elim hcT hcD
    have hS' : T ∪ insert c D = insert c S := union_insert
    have hTS : T ⊆ S := subset_union_left
    have hTS' : T ⊆ insert c S := hTS.trans (subset_insert c S)
    have hDD : D ⊆ insert c D := subset_insert c D
    rw [hS'] at hU' hV' ⊢
    have ih' := ih T hTD' hS
    obtain ⟨R, hR, hcR, R₁, R₂, hne, hunion, hR₁, hR₂, heq⟩ := regionsOf_insert hP hS hc hcS
    have htouch := touches_iff_of_split hP hS hc hcS hR hcR hunion hR₁ hR₂ heq
    have hR₁R : R₁ ⊆ R := fun p hp => by
      have : p ∈ R₁ ∪ R₂ := Or.inl hp
      rw [hunion] at this
      exact this.1
    have hR₂R : R₂ ⊆ R := fun p hp => by
      have : p ∈ R₁ ∪ R₂ := Or.inr hp
      rw [hunion] at this
      exact this.1
    -- old regions other than `R` differ from the two new ones and persist
    have hnotR : ∀ V ∈ regionsOf P S, V ≠ R → V ≠ R₁ ∧ V ≠ R₂ := by
      intro V hV hVR
      have hdisj := regionsOf_disjoint_of_ne hV hR hVR
      constructor
      · rintro rfl
        obtain ⟨p, hp⟩ := regionsOf_nonempty hR₁
        exact hdisj.notMem_of_mem_left hp (hR₁R hp)
      · rintro rfl
        obtain ⟨p, hp⟩ := regionsOf_nonempty hR₂
        exact hdisj.notMem_of_mem_left hp (hR₂R hp)
    have hold : ∀ V ∈ regionsOf P S, V ≠ R → V ∈ regionsOf P (insert c S) := by
      intro V hV hVR
      rw [heq]
      exact Or.inl ⟨hV, hVR⟩
    have hnew : ∀ U ∈ regionsOf P (insert c S), (U ∈ regionsOf P S ∧ U ≠ R) ∨ U = R₁ ∨ U = R₂ := by
      intro U hU
      rw [heq] at hU
      rcases hU with ⟨h1, h2⟩ | h
      · exact Or.inl ⟨h1, h2⟩
      · simp only [mem_insert_iff, mem_singleton_iff] at h
        exact Or.inr h
    -- the maps between old and new regions
    let φ : Set Point → Set Point := fun U => if U = R then R₁ else U
    have hφR : φ R = R₁ := by simp [φ]
    have hφ : ∀ U, U ≠ R → φ U = U := fun U h => by simp [φ, h]
    let ψ : Set Point → Set Point := fun U => if U = R₁ ∨ U = R₂ then R else U
    have hψ₁ : ψ R₁ = R := by simp [ψ]
    have hψ₂ : ψ R₂ = R := by simp [ψ]
    have hψ : ∀ U, U ≠ R₁ → U ≠ R₂ → ψ U = U := fun U h1 h2 => by simp [ψ, h1, h2]
    have hψmem : ∀ U ∈ regionsOf P (insert c S), ψ U ∈ regionsOf P S := by
      intro U hU
      rcases hnew U hU with ⟨h1, h2⟩ | rfl | rfl
      · rw [hψ U (hnotR U h1 h2).1 (hnotR U h1 h2).2]; exact h1
      · rw [hψ₁]; exact hR
      · rw [hψ₂]; exact hR
    have hψsub : ∀ U ∈ regionsOf P (insert c S), U ⊆ ψ U := by
      intro U hU
      rcases hnew U hU with ⟨h1, h2⟩ | rfl | rfl
      · rw [hψ U (hnotR U h1 h2).1 (hnotR U h1 h2).2]
      · rw [hψ₁]; exact hR₁R
      · rw [hψ₂]; exact hR₂R
    have hψtouch : ∀ U ∈ regionsOf P (insert c S), ∀ c', Touches P c' U → Touches P c' (ψ U) := by
      rintro U hU c' ⟨z, hz, hzU⟩
      exact ⟨z, hz, closure_mono (hψsub U hU) hzU⟩
    -- the new edge
    have hadj12 : DualAdjVia P (insert c S) (insert c D) R₁ R₂ :=
      ⟨hR₁, hR₂, hne, c, mem_insert c D, (htouch R₁ hR₁).2 (Or.inl rfl),
        (htouch R₂ hR₂).2 (Or.inr rfl)⟩
    -- every new region is joined to `φ (ψ U)`
    have hφψ : ∀ U ∈ regionsOf P (insert c S),
        Relation.ReflTransGen (DualAdjVia P (insert c S) (insert c D)) U (φ (ψ U)) := by
      intro U hU
      rcases hnew U hU with ⟨h1, h2⟩ | rfl | rfl
      · rw [hψ U (hnotR U h1 h2).1 (hnotR U h1 h2).2, hφ U h2]
      · rw [hψ₁, hφR]
      · rw [hψ₂, hφR]
        exact Relation.ReflTransGen.single hadj12.symm
    -- an old edge through a chord of `D` lifts to a walk between the images under `φ`
    have hedgeR : ∀ V ∈ regionsOf P S, V ≠ R → ∀ c' ∈ D, Touches P c' R → Touches P c' V →
        Relation.ReflTransGen (DualAdjVia P (insert c S) (insert c D)) R₁ V := by
      intro V hV hVR c' hc' hR' hV'
      have hV'' : V ∈ regionsOf P (insert c S) := hold V hV hVR
      have hne' := hnotR V hV hVR
      have hcc' : c ≠ c' := fun h => hcD (h ▸ hc')
      have hc'c : c' ∈ chords P := hS (Or.inr hc')
      rcases touches_split_or hP hc hc'c hcc' hunion hR' with h1 | h2
      · exact Relation.ReflTransGen.single ⟨hR₁, hV'', hne'.1.symm, c', hDD hc', h1, hV'⟩
      · exact Relation.ReflTransGen.head hadj12
          (Relation.ReflTransGen.single ⟨hR₂, hV'', hne'.2.symm, c', hDD hc', h2, hV'⟩)
    have hlift : ∀ U V, DualAdjVia P S D U V →
        Relation.ReflTransGen (DualAdjVia P (insert c S) (insert c D)) (φ U) (φ V) := by
      intro U V hUV
      obtain ⟨hU, hV, hUV', c', hc', hU', hV'⟩ := hUV
      by_cases hUR : U = R
      · subst hUR
        have hVR : V ≠ U := Ne.symm hUV'
        rw [hφR, hφ V hVR]
        exact hedgeR V hV hVR c' hc' hU' hV'
      · by_cases hVR : V = R
        · subst hVR
          rw [hφR, hφ U hUR]
          exact reflTransGen_symm (fun _ _ h => h.symm) (hedgeR U hU hUR c' hc' hV' hU')
        · rw [hφ U hUR, hφ V hVR]
          exact Relation.ReflTransGen.single
            ⟨hold U hU hUR, hold V hV hVR, hUV', c', hDD hc', hU', hV'⟩
    have hreach : ∀ U V, Relation.ReflTransGen (DualAdjVia P S D) U V →
        Relation.ReflTransGen (DualAdjVia P (insert c S) (insert c D)) (φ U) (φ V) := by
      intro U V h
      induction h with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hab ih'' => exact ih''.trans (hlift _ _ hab)
    -- a new edge joins regions in a common `T`-region
    have hstep : ∀ A B, DualAdjVia P (insert c S) (insert c D) A B → SameRegion P T A B := by
      intro A B hAB
      obtain ⟨hA, hB, hABne, c', hc', hA', hB'⟩ := hAB
      rcases (mem_insert_iff.1 hc') with rfl | hc'D
      · -- the new chord: both are `R₁` or `R₂`, inside `R`
        obtain ⟨W, hW, hRW⟩ := exists_regionsOf_superset hTS hR
        have hAR : A ⊆ R := by
          rcases (htouch A hA).1 hA' with rfl | rfl
          · exact hR₁R
          · exact hR₂R
        have hBR : B ⊆ R := by
          rcases (htouch B hB).1 hB' with rfl | rfl
          · exact hR₁R
          · exact hR₂R
        exact ⟨W, hW, hAR.trans hRW, hBR.trans hRW⟩
      · -- an old chord: pass to `ψ A`, `ψ B`
        have hψA := hψmem A hA
        have hψB := hψmem B hB
        by_cases hψeq : ψ A = ψ B
        · obtain ⟨W, hW, hAW⟩ := exists_regionsOf_superset hTS hψA
          exact ⟨W, hW, (hψsub A hA).trans hAW, (hψsub B hB).trans (hψeq ▸ hAW)⟩
        · have hadj : DualAdjVia P S D (ψ A) (ψ B) :=
            ⟨hψA, hψB, hψeq, c', hc'D, hψtouch A hA c' hA', hψtouch B hB c' hB'⟩
          have := (ih' (ψ A) hψA (ψ B) hψB).2 (Relation.ReflTransGen.single hadj)
          exact this.mono (hψsub A hA) (hψsub B hB)
    constructor
    · -- same `T`-region ⇒ walk
      rintro ⟨W, hW, hUW, hVW⟩
      have hψUW : ψ U' ⊆ W :=
        subset_of_sameRegion_superset hTS (hψmem U' hU') (hψsub U' hU') (regionsOf_nonempty hU')
          hW hUW
      have hψVW : ψ V' ⊆ W :=
        subset_of_sameRegion_superset hTS (hψmem V' hV') (hψsub V' hV') (regionsOf_nonempty hV')
          hW hVW
      have hold' := (ih' (ψ U') (hψmem U' hU') (ψ V') (hψmem V' hV')).1 ⟨W, hW, hψUW, hψVW⟩
      have hmid := hreach _ _ hold'
      exact ((hφψ U' hU').trans hmid).trans
        (reflTransGen_symm (fun _ _ h => h.symm) (hφψ V' hV'))
    · -- walk ⇒ same `T`-region
      intro h
      clear hV'
      induction h with
      | refl => exact sameRegion_self hTS' hU'
      | @tail A B _ hAB ih'' =>
        exact ih''.trans (hstep A B hAB) (regionsOf_nonempty hAB.1)

/-- **Contraction.**  Let `T ⊆ S ⊆ chords P`.  Two regions of `S` lie in a common region of
the coarser submap `T` iff they are joined, in the dual graph of `S`, by a walk whose edges
come from chords of `S \ T` only. -/
theorem sameRegion_iff_reflTransGen {P : Polygon} (hP : P.Simple) {S : Set (Set Point)}
    (hS : S ⊆ chords P) {T : Set (Set Point)} (hT : T ⊆ S) {U V : Set Point}
    (hU : U ∈ regionsOf P S) (hV : V ∈ regionsOf P S) :
    SameRegion P T U V ↔ Relation.ReflTransGen (DualAdjVia P S (S \ T)) U V := by
  have hfin : (S \ T).Finite := ((chords_finite P).subset hS).sdiff
  have hTS : T ∪ (S \ T) = S := union_sdiff_cancel hT
  have h := sameRegion_iff_reflTransGen_aux hP hfin T disjoint_sdiff_right (by rw [hTS]; exact hS)
  rw [hTS] at h
  exact h U hU V hV

/-- The regions of `S` contained in a given region `W` of `T ⊆ S` are exactly those reachable
from any one of them through chords of `S \ T`. -/
theorem subset_iff_reflTransGen {P : Polygon} (hP : P.Simple) {S : Set (Set Point)}
    (hS : S ⊆ chords P) {T : Set (Set Point)} (hT : T ⊆ S) {W : Set Point}
    (hW : W ∈ regionsOf P T) {U V : Set Point} (hU : U ∈ regionsOf P S) (hUW : U ⊆ W)
    (hV : V ∈ regionsOf P S) :
    V ⊆ W ↔ Relation.ReflTransGen (DualAdjVia P S (S \ T)) U V := by
  rw [← sameRegion_iff_reflTransGen hP hS hT hU hV]
  constructor
  · intro hVW
    exact ⟨W, hW, hUW, hVW⟩
  · rintro ⟨W', hW', hUW', hVW'⟩
    rw [regionsOf_eq_of_subset hW hW' (regionsOf_nonempty hU) hUW hUW']
    exact hVW'

end

end Chazelle.Visibility
