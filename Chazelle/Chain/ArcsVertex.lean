module

public import Chazelle.Chain.Weight
public import Chazelle.Chain.Sides

/-!
# The arcs of a region and the second half of Lemma 2.3 (Chazelle §2.2–2.3)

**Lemma 2.3** (p. 496): *any γ-granular conformal submap … has `O(n/γ + 1)` regions and each
region is bounded by `O(γ)` edges.*  The region count is `Chazelle.Chain.lemma_2_3_regions`.
This file proves the second half: a region of a conformal submap has at most
`2 · deg + 1 ≤ 9` arcs, so (by `sum_arcEdges_le`) its arcs carry at most `9 γ` edges of `∂C`
in a γ-semigranular submap.

## Separating chords (the tree structure of a submap)

* `not_sameRegion_of_touches`: the two regions touched by a chord `c ∈ S` lie in different
  components of `dom C \ c` (a lone chord separates);
* `exists_sep_of_ne_finset`: two distinct regions of a finite submap `N` are separated by a
  single chord of `N` (induction on `N` with exact splitting);
* **`exists_sep_chord`**: two distinct regions `R ≠ R'` of a submap `S` are separated by a
  chord of `S` *touching `R`* (the first chord of the dual tree path from `R` to `R'`);
* `ncard_touching_le_neighbors`, `ncard_touching_le_four`: the number of chords of `S` touching a
  region is at most its dual degree, hence at most `4` for a conformal submap.

## Positions of the pieces on the corrected boundary walk

The corrected walk `W = C.sideWalk C.sideBeta` (`Chazelle.Chain.Sides`) runs through the box, down
the slit to the top vertex, around the double boundary `∂C` (the Euler tour of the chain, each
chain edge once in each direction, the side `true` forwards and the side `false` backwards),
and back up the slit.  A piece `x = (k, b, a)` of `∂C` is the open sub-interval
`(lo x, hi x)` of the tour edge `pieceTour x` of `W`; `pieceKey x` is the key (edge index plus
parameter) of its midpoint.

* `piece_eq_of_overlap`: the intervals of distinct pieces are disjoint;
* `exists_piece_pred`: **every piece not starting at the top vertex has a predecessor** along
  `∂C`: a piece `p` with `hi p = lo x`, related to `x` by `ArcNext` (in one direction) — across
  a cut parameter, across a chain vertex, or around one of the two endpoints of the chain;
* `pieceFaces_meets`: a piece facing `R` whose walk position has its small left sector in
  a component `K` meets `K` in `R`.

## The arcs of a region

* `exists_key_between`: if a piece `x` facing `R` has a predecessor `p` facing another region
  `R'`, the separating chord `c` touching `R` (`exists_sep_chord`) is attached to the walk at a
  position whose key lies strictly between the keys of `p` and `x` (`sideArc_split`, the
  side-aware Lemma 2.1; the attachment keys of each chord are fixed once and for all by
  `splitKeys`, `splitKeys_spec`);
* **`exists_arc_reps`**: for a region `R` of a submap `S ⊆ C.chords`, the pieces facing `R` that
  start their arc (`lo` minimal in their arc, `arcStarts`) form a finite set `T` meeting every
  arc of `R`, with `|T| ≤ 2 · #{chords of S touching R} + 1` (`ncard_arcStarts_le`: at most one
  arc starts where the walk enters `∂C`; every other arc start is preceded by an attachment of a
  chord touching `R`, and distinct arc starts give distinct attachments);
* **`lemma_2_3_arcs`** (second half of Lemma 2.3, arc count): for a conformal submap, `|T| ≤ 9`;
* **`lemma_2_3_edges`** (second half of Lemma 2.3): in a conformal γ-semigranular submap, the
  arcs of a region carry at most `9 γ` edges of `∂C`, and the number of edges of `∂C` (pairs
  `(edge, side)`, `boundaryEdges`) bounding the region is at most `9 γ`.

## Arc links at the chain vertices

`ArcLink` links two consecutive pieces iff they face the same region (`arcLink_iff_eq`).  At a
junction of two consecutive tour edges of the walk (a chain vertex `w`, not the top vertex where
the walk enters `∂C`):

* **`junction_iff`** (generic): the last piece of the first tour edge and the first piece of the
  second face the same region iff no chord of `S` through `w` has a point in the open left
  sector of the walk at `w`;
* **`vertex_link_true_iff`**, **`vertex_link_false_iff`**: at an inner vertex `w = vertex (k+1)`
  (`k + 2 ≤ m`, `k + 1 ≠ topIdx`), the two pieces of the side `b` on either side of `w` face the
  same region iff no chord of `S` through `w` enters the side-`b` sector of the corner
  `vertex k → w → vertex (k+2)`; **`vertex_link_iff_det`**: the same with the sector written by
  orientation tests (`sideLeftOf_iff_det`: intersection of the two open half-planes at a turn
  towards the side `b`, union otherwise);
* **`vertex_link_last_iff`**, **`vertex_link_first_iff`**: around the two endpoints of the chain
  (`vertex m`, resp. `vertex 0`, not the top vertex) the last (resp. first) pieces of the two
  sides of the end edge face the same region iff no chord of `S` through the endpoint enters the
  full-turn sector there.

At the top vertex the walk leaves `∂C` (up the slit, around the box, down the slit); the pieces
on either side of the slit are linked iff they face the same region, by definition.
-/

namespace Chazelle.Chain

@[expose] public section

open Set Filter Topology Metric
open Chazelle.Jordan
open Chazelle.Geometry (lerp lerp_fst lerp_snd lerp_zero lerp_one lerp_mem_segment point_ext)

variable (C : Chain)

/-! ### Separating chords -/

omit C in
/-- If `f` maps `(0, ε₀)` into `A` and tends to `z` at `0⁺`, then for `0 < ε < ε₀` the point `z`
is in the closure of the component of `A` containing `f ε`. -/
theorem mem_closure_component_of_path {A : Set Point} {f : ℝ → Point} (hf : Continuous f)
    {ε₀ : ℝ} (hA : ∀ s, 0 < s → s < ε₀ → f s ∈ A) {ε : ℝ} (hε : 0 < ε) (hεε : ε < ε₀) :
    f 0 ∈ closure (connectedComponentIn A (f ε)) := by
  have hpre : IsPreconnected (f '' Ioo 0 ε₀) :=
    isPreconnected_Ioo.image _ hf.continuousOn
  have hsub : f '' Ioo 0 ε₀ ⊆ connectedComponentIn A (f ε) :=
    hpre.subset_connectedComponentIn ⟨ε, ⟨hε, hεε⟩, rfl⟩
      (by rintro _ ⟨s, hs, rfl⟩; exact hA s hs.1 hs.2)
  have ht : Tendsto f (𝓝[>] 0) (𝓝 (f 0)) := (hf.tendsto 0).mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto ht ?_
  filter_upwards [Ioo_mem_nhdsGT (lt_trans hε hεε)] with s hs
  exact hsub ⟨s, hs, rfl⟩

/-- **A lone chord separates the two regions it touches.**  If the chord `c ∈ S` touches the two
distinct regions `U`, `V` of `S`, they do not lie in a common component of `dom C \ c`. -/
theorem not_sameRegion_of_touches {S : Set (Set Point)} (hS : S ⊆ C.chords) {c : Set Point}
    (hc : c ∈ S) {U V : Set Point} (hU : U ∈ C.regionsOf S) (hV : V ∈ C.regionsOf S)
    (hUV : U ≠ V) (hcU : TouchesIn C.dom c U) (hcV : TouchesIn C.dom c V) :
    ¬ C.SameRegion {c} U V := by
  rintro ⟨W, hW, hUW, hVW⟩
  obtain ⟨⟨z, hzc, hzd⟩, -⟩ := C.chord_inter_dom_nonempty_isPreconnected (hS hc)
  obtain ⟨ε₀, hε₀, hsep⟩ := C.chord_separates hS hc hzc hzd
  have hc1 : ({c} : Set (Set Point)) ⊆ C.chords := by
    rw [singleton_subset_iff]; exact hS hc
  obtain ⟨ε₁, hε₁, hsep1⟩ := C.chord_separates hc1 (mem_singleton c) hzc hzd
  set ε := min ε₀ ε₁ / 2 with hεdef
  have hε : 0 < ε := half_pos (lt_min hε₀ hε₁)
  have hεε₀ : ε < ε₀ := by rw [hεdef]; linarith [min_le_left ε₀ ε₁, lt_min hε₀ hε₁]
  have hεε₁ : ε < ε₁ := by rw [hεdef]; linarith [min_le_right ε₀ ε₁, lt_min hε₀ hε₁]
  obtain ⟨R₁, R₂, -, hiff⟩ := C.touches_iff hS hc
  -- every region touched by `c` is `U` or `V`, hence in `W`
  have hUV' : ∀ Y ∈ C.regionsOf S, TouchesIn C.dom c Y → Y ⊆ W := by
    intro Y hY hcY
    have h1 := (hiff U hU).1 hcU
    have h2 := (hiff V hV).1 hcV
    have h3 := (hiff Y hY).1 hcY
    rcases h3 with rfl | rfl
    · rcases h1 with rfl | rfl
      · exact hUW
      · rcases h2 with rfl | rfl
        · exact hVW
        · exact absurd rfl hUV
    · rcases h1 with rfl | rfl
      · rcases h2 with rfl | rfl
        · exact absurd rfl hUV
        · exact hVW
      · exact hUW
  -- the regions of `S` above and below `z`
  have hup : ∀ s, 0 < s → s < ε₀ → ((z.1, z.2 + s) : Point) ∈ C.freeOf S :=
    fun s hs hs' => (hsep s hs hs').1
  have hdn : ∀ s, 0 < s → s < ε₀ → ((z.1, z.2 + -s) : Point) ∈ C.freeOf S := by
    intro s hs hs'
    rw [← sub_eq_add_neg]; exact (hsep s hs hs').2.1
  have hcl_up := mem_closure_component_of_path
    (f := fun s : ℝ => ((z.1, z.2 + s) : Point)) (by fun_prop) hup hε hεε₀
  have hcl_dn := mem_closure_component_of_path
    (f := fun s : ℝ => ((z.1, z.2 + -s) : Point)) (by fun_prop) hdn hε hεε₀
  simp only [add_zero, neg_zero] at hcl_up hcl_dn
  have hzeq : ((z.1, z.2) : Point) = z := rfl
  rw [hzeq] at hcl_up hcl_dn
  have hWup := hUV' _ (mem_regionsIn (D := C.dom) (hup ε hε hεε₀)) ⟨z, ⟨hzc, hzd⟩, hcl_up⟩
    (mem_connectedComponentIn (hup ε hε hεε₀))
  have hWdn := hUV' _ (mem_regionsIn (D := C.dom) (hdn ε hε hεε₀)) ⟨z, ⟨hzc, hzd⟩, hcl_dn⟩
    (mem_connectedComponentIn (hdn ε hε hεε₀))
  rw [← sub_eq_add_neg] at hWdn
  obtain ⟨-, -, hne⟩ := hsep1 ε hε hεε₁
  exact hne ((regionsIn_eq_component hW hWup).symm.trans (regionsIn_eq_component hW hWdn))

/-- Lifting: if `U ⊆ Ũ` with `Ũ` a region of `N ⊇ {c}`, and `U`, `U'` lie in a common component
of `dom C \ c`, so do `Ũ`, `Ũ'`. -/
theorem sameRegion_lift {N : Set (Set Point)} {c : Set Point} (hcN : c ∈ N) {U U' Ũ Ũ' : Set Point}
    (hŨ : Ũ ∈ C.regionsOf N) (hŨ' : Ũ' ∈ C.regionsOf N) (hUŨ : U ⊆ Ũ) (hUŨ' : U' ⊆ Ũ')
    (hUne : U.Nonempty) (hU'ne : U'.Nonempty) (h : C.SameRegion {c} U U') :
    C.SameRegion {c} Ũ Ũ' := by
  obtain ⟨W, hW, hUW, hU'W⟩ := h
  have hcN' : ({c} : Set (Set Point)) ⊆ N := singleton_subset_iff.2 hcN
  exact ⟨W, hW, subset_of_sameRegionIn_superset hcN' hŨ hUŨ hUne hW hUW,
    subset_of_sameRegionIn_superset hcN' hŨ' hUŨ' hU'ne hW hU'W⟩

/-- **Two distinct regions of a finite submap are separated by one of its chords.** -/
theorem exists_sep_of_ne_finset (hP : C.P.Simple) (N : Finset (Set Point))
    (hN : (↑N : Set (Set Point)) ⊆ C.chords) {U U' : Set Point}
    (hU : U ∈ C.regionsOf ↑N) (hU' : U' ∈ C.regionsOf ↑N) (hne : U ≠ U') :
    ∃ c ∈ N, ¬ C.SameRegion {c} U U' := by
  classical
  induction N using Finset.induction_on generalizing U U' with
  | empty =>
    rw [Finset.coe_empty, C.regionsOf_empty hP] at hU hU'
    exact absurd (hU.trans hU'.symm) hne
  | insert c F hcF ih =>
    have hF : (↑F : Set (Set Point)) ⊆ C.chords :=
      fun d hd => hN (by rw [Finset.coe_insert]; exact mem_insert_of_mem _ hd)
    have hc : c ∈ C.chords := hN (by rw [Finset.coe_insert]; exact mem_insert _ _)
    rw [Finset.coe_insert] at hU hU' hN
    obtain ⟨W, hW, hcW, W₁, W₂, hW12, hunion, hW₁, hW₂, heq⟩ :=
      C.regionsOf_insert hF hc (fun h => hcF (Finset.mem_coe.1 h))
    obtain ⟨Ũ, hŨ, hUŨ⟩ := exists_regionsIn_superset (D := C.dom) (subset_insert c (↑F)) hU
    obtain ⟨Ũ', hŨ', hUŨ'⟩ := exists_regionsIn_superset (D := C.dom) (subset_insert c (↑F)) hU'
    by_cases hŨŨ : Ũ = Ũ'
    · subst hŨŨ
      -- a region of `insert c F` inside `Ũ` is `Ũ` itself or one of `W₁`, `W₂`
      have hsplit : ∀ {X : Set Point}, X ∈ C.regionsOf (insert c ↑F) → X ⊆ Ũ →
          X = Ũ ∧ Ũ ≠ W ∨ (X = W₁ ∨ X = W₂) ∧ Ũ = W := by
        intro X hX hXŨ
        rw [heq] at hX
        rcases hX with ⟨hX, hXW⟩ | hX
        · left
          have := regionsIn_eq_of_subset (D := C.dom) hX hŨ (regionsIn_nonempty hX) subset_rfl hXŨ
          subst this
          exact ⟨rfl, hXW⟩
        · right
          have hXW : X ⊆ W := by
            simp only [mem_insert_iff, mem_singleton_iff] at hX
            intro p hp
            have : p ∈ W₁ ∪ W₂ := by rcases hX with rfl | rfl <;> simp [hp]
            rw [hunion] at this
            exact this.1
          refine ⟨by simpa using hX, ?_⟩
          have hXr : X ∈ C.regionsOf (insert c ↑F) := by rw [heq]; exact Or.inr hX
          exact regionsIn_eq_of_subset (D := C.dom) hŨ hW (regionsIn_nonempty hXr) hXŨ hXW
      rcases hsplit hU hUŨ with ⟨rfl, hŨW⟩ | ⟨hU12, hŨW⟩
      · rcases hsplit hU' hUŨ' with ⟨rfl, -⟩ | ⟨-, hŨW'⟩
        · exact absurd rfl hne
        · exact absurd hŨW' hŨW
      · rcases hsplit hU' hUŨ' with ⟨-, hŨW'⟩ | ⟨hU'12, -⟩
        · exact absurd hŨW hŨW'
        · have hins : insert c (↑F : Set (Set Point)) ⊆ C.chords := hN
          have htouch := C.chordSystem.touches_iff_of_split hF hc
            (fun h => hcF (Finset.mem_coe.1 h)) hW hcW hunion hW₁ hW₂ heq
          refine ⟨c, Finset.mem_insert_self c F, C.not_sameRegion_of_touches hins
            (mem_insert c _) hU hU' hne ((htouch U hU).2 hU12) ((htouch U' hU').2 hU'12)⟩
    · obtain ⟨d, hd, hsep⟩ := ih hF hŨ hŨ' hŨŨ
      refine ⟨d, Finset.mem_insert_of_mem hd, fun h => hsep ?_⟩
      exact C.sameRegion_lift (Finset.mem_coe.2 hd) hŨ hŨ' hUŨ hUŨ'
        (regionsIn_nonempty hU) (regionsIn_nonempty hU') h

/-- The chords of `S` touching the region `R`. -/
def touching (S : Set (Set Point)) (R : Set Point) : Set (Set Point) :=
  {c | c ∈ S ∧ TouchesIn C.dom c R}

theorem touching_subset (S : Set (Set Point)) (R : Set Point) : C.touching S R ⊆ S :=
  fun _ h => h.1

theorem touching_finite {S : Set (Set Point)} (hS : S ⊆ C.chords) (R : Set Point) :
    (C.touching S R).Finite :=
  C.chords_finite.subset ((C.touching_subset S R).trans hS)

/-- **Separating chord touching a region.**  Two distinct regions `R ≠ R'` of a submap `S` are
separated by a chord of `S` touching `R`: they lie in different components of `dom C \ c`. -/
theorem exists_sep_chord (hP : C.P.Simple) {S : Set (Set Point)} (hS : S ⊆ C.chords)
    {R R' : Set Point} (hR : R ∈ C.regionsOf S) (hR' : R' ∈ C.regionsOf S) (hne : R ≠ R') :
    ∃ c ∈ C.touching S R, ¬ C.SameRegion {c} R R' := by
  classical
  have hfin := C.touching_finite hS R
  set N := C.touching S R with hNdef
  have hNS : N ⊆ S := C.touching_subset S R
  obtain ⟨Ũ, hŨ, hRŨ⟩ := exists_regionsIn_superset (D := C.dom) hNS hR
  obtain ⟨Ũ', hŨ', hRŨ'⟩ := exists_regionsIn_superset (D := C.dom) hNS hR'
  have hŨŨ : Ũ ≠ Ũ' := by
    rintro rfl
    have hrel := (C.subset_iff_reflTransGen hS hNS hŨ hR hRŨ hR').1 hRŨ'
    rcases Relation.ReflTransGen.cases_head hrel with h | ⟨X, hX, -⟩
    · exact hne h
    · obtain ⟨-, -, -, d, ⟨hdS, hdN⟩, hdR, -⟩ := hX
      exact hdN ⟨hdS, hdR⟩
  have hNF : (↑hfin.toFinset : Set (Set Point)) = N := hfin.coe_toFinset
  rw [← hNF] at hŨ hŨ'
  obtain ⟨c, hc, hsep⟩ := C.exists_sep_of_ne_finset hP hfin.toFinset
    (by rw [hNF]; exact hNS.trans hS) hŨ hŨ' hŨŨ
  have hcN : c ∈ N := hfin.mem_toFinset.1 hc
  refine ⟨c, hcN, fun h => hsep ?_⟩
  rw [hNF] at hŨ hŨ'
  exact C.sameRegion_lift hcN hŨ hŨ' hRŨ hRŨ' (regionsIn_nonempty hR) (regionsIn_nonempty hR') h

/-- A chord of `S` touches two distinct regions of `S` (those just above and just below one of
its points). -/
theorem exists_two_touched {S : Set (Set Point)} (hS : S ⊆ C.chords) {c : Set Point}
    (hc : c ∈ S) : ∃ X ∈ C.regionsOf S, ∃ Y ∈ C.regionsOf S, X ≠ Y ∧
      TouchesIn C.dom c X ∧ TouchesIn C.dom c Y := by
  obtain ⟨⟨z, hzc, hzd⟩, -⟩ := C.chord_inter_dom_nonempty_isPreconnected (hS hc)
  obtain ⟨ε₀, hε₀, hsep⟩ := C.chord_separates hS hc hzc hzd
  have hup : ∀ s, 0 < s → s < ε₀ → ((z.1, z.2 + s) : Point) ∈ C.freeOf S :=
    fun s hs hs' => (hsep s hs hs').1
  have hdn : ∀ s, 0 < s → s < ε₀ → ((z.1, z.2 + -s) : Point) ∈ C.freeOf S := by
    intro s hs hs'
    rw [← sub_eq_add_neg]; exact (hsep s hs hs').2.1
  have hε : 0 < ε₀ / 2 := half_pos hε₀
  have hεε : ε₀ / 2 < ε₀ := half_lt_self hε₀
  have hcl_up := mem_closure_component_of_path
    (f := fun s : ℝ => ((z.1, z.2 + s) : Point)) (by fun_prop) hup hε hεε
  have hcl_dn := mem_closure_component_of_path
    (f := fun s : ℝ => ((z.1, z.2 + -s) : Point)) (by fun_prop) hdn hε hεε
  simp only [add_zero, neg_zero] at hcl_up hcl_dn
  obtain ⟨-, -, hne⟩ := hsep _ hε hεε
  refine ⟨_, mem_regionsIn (D := C.dom) (hup _ hε hεε), _,
    mem_regionsIn (D := C.dom) (hdn _ hε hεε), ?_, ⟨z, ⟨hzc, hzd⟩, hcl_up⟩,
    ⟨z, ⟨hzc, hzd⟩, hcl_dn⟩⟩
  rw [← sub_eq_add_neg]
  exact hne

/-- Two distinct chords of `S` touch distinct pairs of regions. -/
theorem touching_other_inj {S : Set (Set Point)} (hS : S ⊆ C.chords) {R X : Set Point}
    (hR : R ∈ C.regionsOf S) (hX : X ∈ C.regionsOf S) (hRX : R ≠ X) {c c' : Set Point}
    (hc : c ∈ S) (hc' : c' ∈ S) (hcR : TouchesIn C.dom c R) (hcX : TouchesIn C.dom c X)
    (hc'R : TouchesIn C.dom c' R) (hc'X : TouchesIn C.dom c' X) : c = c' := by
  by_contra hcc
  apply C.not_sameRegion_of_touches hS hc' hR hX hRX hc'R hc'X
  have hT : S \ {c} ⊆ S := sdiff_subset
  have hsame : C.SameRegion (S \ {c}) R X := by
    rw [C.sameRegion_iff_reflTransGen hS hT hR hX]
    refine Relation.ReflTransGen.single ⟨hR, hX, hRX, c, ⟨hc, fun h => h.2 rfl⟩, hcR, hcX⟩
  obtain ⟨W, hW, hRW, hXW⟩ := hsame
  have hc'T : ({c'} : Set (Set Point)) ⊆ S \ {c} :=
    singleton_subset_iff.2 ⟨hc', fun h => hcc (mem_singleton_iff.1 h).symm⟩
  obtain ⟨W', hW', hWW'⟩ := exists_regionsIn_superset (D := C.dom) hc'T hW
  exact ⟨W', hW', hRW.trans hWW', hXW.trans hWW'⟩

/-- **The number of chords touching a region is at most its dual degree.** -/
theorem ncard_touching_le_neighbors (hP : C.P.Simple) {S : Set (Set Point)} (hS : S ⊆ C.chords)
    {R : Set Point} (hR : R ∈ C.regionsOf S) :
    (C.touching S R).ncard ≤ ((C.dualTree S).neighborSet ⟨R, hR⟩).ncard := by
  classical
  -- the other region touched by a chord touching `R`
  have hother : ∀ c ∈ C.touching S R, ∃ X ∈ C.regionsOf S, X ≠ R ∧ TouchesIn C.dom c X := by
    rintro c ⟨hc, -⟩
    obtain ⟨X, hX, Y, hY, hXY, hcX, hcY⟩ := C.exists_two_touched hS hc
    by_cases hXR : X = R
    · subst hXR; exact ⟨Y, hY, Ne.symm hXY, hcY⟩
    · exact ⟨X, hX, hXR, hcX⟩
  choose! f hf using hother
  let g : Set Point → C.regionsOf S := fun c =>
    if h : c ∈ C.touching S R then ⟨f c, (hf c h).1⟩ else ⟨R, hR⟩
  have hfin : ((C.dualTree S).neighborSet ⟨R, hR⟩).Finite :=
    have : Finite (C.regionsOf S) := (C.regionsOf_finite hP hS).to_subtype
    Set.toFinite _
  refine Set.ncard_le_ncard_of_injOn g ?_ ?_ hfin
  · intro c hc
    obtain ⟨hX, hXR, hcX⟩ := hf c hc
    simp only [g, dite_eq_left hc, SimpleGraph.mem_neighborSet]
    exact ⟨hR, hX, fun h => hXR h.symm, c, hc.1, hc.2, hcX⟩
  · intro c hc c' hc' hgg
    simp only [g, dite_eq_left hc, dite_eq_left hc', Subtype.mk.injEq] at hgg
    obtain ⟨hX, hXR, hcX⟩ := hf c hc
    obtain ⟨-, -, hc'X⟩ := hf c' hc'
    rw [← hgg] at hc'X
    exact C.touching_other_inj hS hR hX (Ne.symm hXR) hc.1 hc'.1 hc.2 hcX hc'.2 hc'X

/-- **A region of a conformal submap is touched by at most four chords.** -/
theorem ncard_touching_le_four (hP : C.P.Simple) {S : Set (Set Point)} (hS : S ⊆ C.chords)
    (hconf : C.IsConformal S) {R : Set Point} (hR : R ∈ C.regionsOf S) :
    (C.touching S R).ncard ≤ 4 :=
  (C.ncard_touching_le_neighbors hP hS hR).trans (hconf ⟨R, hR⟩)


/-! ### Positions of the pieces on the corrected walk -/

/-- The corrected boundary walk of `dom C` (`Chazelle.Chain.sideWalk` with the correct turn at
the top vertex). -/
noncomputable abbrev walk : Polygon := C.sideWalk C.sideBeta

/-- The Euler-tour index at which the walk enters the double boundary (the top vertex). -/
noncomputable def tourStart : ℕ := C.sideS C.sideBeta % (2 * C.m)

theorem tourStart_lt : C.tourStart < 2 * C.m := Nat.mod_lt _ C.two_m_pos

/-- The Euler-tour index `j` of a side of a chain edge: the side `true` of edge `k` is traversed
forwards at index `k`, the side `false` backwards at index `2m - 1 - k`. -/
def pieceJ (x : ℕ × Bool × ℝ) : ℕ := if x.2.1 then x.1 else 2 * C.m - 1 - x.1

/-- The walk-tour position (edge `tourOf j + 6` of the walk) of the Euler-tour index `j`. -/
noncomputable def tourOf (j : ℕ) : ℕ :=
  if C.tourStart ≤ j then j - C.tourStart else j + 2 * C.m - C.tourStart

theorem tourOf_lt {j : ℕ} (hj : j < 2 * C.m) : C.tourOf j < 2 * C.m := by
  have := C.tourStart_lt; unfold tourOf; split_ifs <;> omega

theorem tourOf_inj {j j' : ℕ} (hj : j < 2 * C.m) (hj' : j' < 2 * C.m)
    (h : C.tourOf j = C.tourOf j') : j = j' := by
  have := C.tourStart_lt; unfold tourOf at h; split_ifs at h <;> omega

theorem sideS_add_tourOf {j : ℕ} (hj : j < 2 * C.m) :
    (C.sideS C.sideBeta + C.tourOf j) % (2 * C.m) = j := by
  have h1 : (C.sideS C.sideBeta + C.tourOf j) % (2 * C.m) =
      (C.tourStart + C.tourOf j) % (2 * C.m) := by
    unfold tourStart; rw [Nat.mod_add_mod]
  rw [h1]
  have := C.tourStart_lt
  unfold tourOf
  split_ifs with h
  · rw [show C.tourStart + (j - C.tourStart) = j by omega, Nat.mod_eq_of_lt hj]
  · rw [show C.tourStart + (j + 2 * C.m - C.tourStart) = j + 2 * C.m by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt hj]

theorem tourOf_pred {j : ℕ} (hj : j < 2 * C.m) (hj1 : 1 ≤ j) (h0 : 0 < C.tourOf j) :
    C.tourOf (j - 1) + 1 = C.tourOf j := by
  have := C.tourStart_lt; unfold tourOf at h0 ⊢; split_ifs at h0 ⊢ <;> omega

theorem tourOf_wrap (h0 : 0 < C.tourOf 0) : C.tourOf (2 * C.m - 1) + 1 = C.tourOf 0 := by
  have := C.tourStart_lt; have := C.one_le; unfold tourOf at h0 ⊢; split_ifs at h0 ⊢ <;> omega

theorem pieceJ_lt {x : ℕ × Bool × ℝ} (hx : x.1 < C.m) : C.pieceJ x < 2 * C.m := by
  unfold pieceJ; split_ifs <;> omega

theorem pieceJ_inj {x y : ℕ × Bool × ℝ} (hx : x.1 < C.m) (hy : y.1 < C.m)
    (h : C.pieceJ x = C.pieceJ y) : x.1 = y.1 ∧ x.2.1 = y.2.1 := by
  obtain ⟨k, b, a⟩ := x
  obtain ⟨k', b', a'⟩ := y
  simp only at hx hy ⊢
  cases b <;> cases b' <;> simp only [pieceJ, Bool.false_eq_true, ↓reduceIte] at h
  · exact ⟨by omega, rfl⟩
  · omega
  · omega
  · exact ⟨h, rfl⟩

/-- The walk-tour position of a piece: it lies on the edge `pieceTour x + 6` of the walk. -/
noncomputable def pieceTour (x : ℕ × Bool × ℝ) : ℕ := C.tourOf (C.pieceJ x)

theorem pieceTour_lt {x : ℕ × Bool × ℝ} (hx : x.1 < C.m) : C.pieceTour x < 2 * C.m :=
  C.tourOf_lt (C.pieceJ_lt hx)

/-- The tour edge of a piece runs from `vertex k` to `vertex (k+1)` (side `true`) or back. -/
theorem sideTour_pieceTour {x : ℕ × Bool × ℝ} (hx : x.1 < C.m) :
    C.sideTour C.sideBeta (C.pieceTour x) = C.vertex (if x.2.1 then x.1 else x.1 + 1) := by
  unfold sideTour pieceTour
  rw [sideIdx_eq, C.sideS_add_tourOf (C.pieceJ_lt hx)]
  congr 1
  unfold pieceJ sideE
  split_ifs <;> omega

theorem sideTour_pieceTour_succ {x : ℕ × Bool × ℝ} (hx : x.1 < C.m) :
    C.sideTour C.sideBeta (C.pieceTour x + 1) = C.vertex (if x.2.1 then x.1 + 1 else x.1) := by
  unfold sideTour pieceTour
  rw [sideIdx_succ, C.sideS_add_tourOf (C.pieceJ_lt hx)]
  congr 1
  unfold pieceJ sideE
  split_ifs <;> omega

theorem walk_vtx_piece {x : ℕ × Bool × ℝ} (hx : x.1 < C.m) :
    C.walk.vtx (C.pieceTour x + 6) = C.vertex (if x.2.1 then x.1 else x.1 + 1) := by
  rw [C.sideWalk_vtx_tour _ (C.pieceTour_lt hx).le, C.sideTour_pieceTour hx]

theorem walk_vtx_piece_succ {x : ℕ × Bool × ℝ} (hx : x.1 < C.m) :
    C.walk.vtx ((C.pieceTour x + 6 + 1) % C.walk.n) =
      C.vertex (if x.2.1 then x.1 + 1 else x.1) := by
  rw [C.sideWalk_next_tour _ (C.pieceTour_lt hx),
    C.sideWalk_vtx_tour _ (by have := C.pieceTour_lt hx; omega), C.sideTour_pieceTour_succ hx]

variable (S : Set (Set Point))

/-- The start of the interval of the walk tour covered by a piece (tour edge index plus
parameter). -/
noncomputable def pieceLo (x : ℕ × Bool × ℝ) : ℝ :=
  (C.pieceTour x : ℝ) + (if x.2.1 then x.2.2 else 1 - C.nextCut S x.1 x.2.2)

/-- The end of the interval of the walk tour covered by a piece. -/
noncomputable def pieceHi (x : ℕ × Bool × ℝ) : ℝ :=
  (C.pieceTour x : ℝ) + (if x.2.1 then C.nextCut S x.1 x.2.2 else 1 - x.2.2)

/-- The midpoint parameter of a piece on its chain edge. -/
noncomputable def pieceMid (x : ℕ × Bool × ℝ) : ℝ := (x.2.2 + C.nextCut S x.1 x.2.2) / 2

/-- The parameter of the midpoint of a piece on its tour edge. -/
noncomputable def pieceParam (x : ℕ × Bool × ℝ) : ℝ :=
  if x.2.1 then C.pieceMid S x else 1 - C.pieceMid S x

/-- The key (edge index plus parameter) of the walk position of the midpoint of a piece. -/
noncomputable def pieceKey (x : ℕ × Bool × ℝ) : ℝ :=
  ((C.pieceTour x + 6 : ℕ) : ℝ) + C.pieceParam S x

variable {S}

section PiecePos

variable {x : ℕ × Bool × ℝ}

theorem pieceMid_mem (hP : C.P.Simple) (hS : S ⊆ C.chords) (hx : x ∈ C.pieces S) :
    C.pieceMid S x ∈ C.pieceSet S x := by
  have h := C.lt_nextCut (C.cutSet_finite hP hS hx.1) (C.piece_start_lt_one hx)
  unfold pieceMid pieceSet
  exact ⟨by linarith, by linarith⟩

theorem pieceMid_mem_Ioo (hP : C.P.Simple) (hS : S ⊆ C.chords) (hx : x ∈ C.pieces S) :
    C.pieceMid S x ∈ Ioo (0 : ℝ) 1 :=
  C.pieceSet_subset hP hS hx (C.pieceMid_mem hP hS hx)

theorem pieceParam_mem (hP : C.P.Simple) (hS : S ⊆ C.chords) (hx : x ∈ C.pieces S) :
    C.pieceParam S x ∈ Ioo (0 : ℝ) 1 := by
  have h := C.pieceMid_mem_Ioo hP hS hx
  unfold pieceParam
  split_ifs
  · exact h
  · exact ⟨by linarith [h.2], by linarith [h.1]⟩

theorem pieceLo_lt_hi (hP : C.P.Simple) (hS : S ⊆ C.chords) (hx : x ∈ C.pieces S) :
    C.pieceLo S x < C.pieceHi S x := by
  have h := C.lt_nextCut (C.cutSet_finite hP hS hx.1) (C.piece_start_lt_one hx)
  unfold pieceLo pieceHi
  split_ifs <;> linarith

theorem pieceTour_le_lo (hP : C.P.Simple) (hS : S ⊆ C.chords) (hx : x ∈ C.pieces S) :
    (C.pieceTour x : ℝ) ≤ C.pieceLo S x := by
  have h1 := C.nextCut_le_one (C.cutSet_finite hP hS hx.1) x.2.2
  have h2 := C.piece_start_nonneg hx
  unfold pieceLo
  split_ifs <;> linarith

theorem pieceHi_le (hP : C.P.Simple) (hS : S ⊆ C.chords) (hx : x ∈ C.pieces S) :
    C.pieceHi S x ≤ (C.pieceTour x : ℝ) + 1 := by
  have h1 := C.nextCut_le_one (C.cutSet_finite hP hS hx.1) x.2.2
  have h2 := C.piece_start_nonneg hx
  unfold pieceHi
  split_ifs <;> linarith

theorem pieceKey_eq : C.pieceKey S x = 6 + (C.pieceLo S x + C.pieceHi S x) / 2 := by
  unfold pieceKey pieceLo pieceHi pieceParam pieceMid
  push_cast
  split_ifs <;> ring

theorem pieceLo_lt_key (hP : C.P.Simple) (hS : S ⊆ C.chords) (hx : x ∈ C.pieces S) :
    6 + C.pieceLo S x < C.pieceKey S x := by
  rw [pieceKey_eq]; linarith [C.pieceLo_lt_hi hP hS hx]

theorem pieceKey_lt_hi (hP : C.P.Simple) (hS : S ⊆ C.chords) (hx : x ∈ C.pieces S) :
    C.pieceKey S x < 6 + C.pieceHi S x := by
  rw [pieceKey_eq]; linarith [C.pieceLo_lt_hi hP hS hx]

/-- The walk point at the midpoint position of a piece is the midpoint of the piece on its
chain edge. -/
theorem sidePt_piece (hx : x.1 < C.m) :
    sidePt C.walk (C.pieceTour x + 6) (C.pieceParam S x) = C.edgeLerp x.1 (C.pieceMid S x) := by
  rw [C.sidePt_tour _ (C.pieceTour_lt hx), C.sideTour_pieceTour hx, C.sideTour_pieceTour_succ hx]
  unfold pieceParam edgeLerp
  split_ifs
  · rfl
  · apply point_ext <;> simp only [lerp_fst, lerp_snd] <;> ring

end PiecePos

/-- Two start parameters of pieces on the same edge whose intervals overlap coincide. -/
theorem start_eq_of_overlap {k : ℕ} (hfin : (C.cutSet S k).Finite) {a a' : ℝ}
    (ha : a = 0 ∨ a ∈ C.cutSet S k) (ha' : a' = 0 ∨ a' ∈ C.cutSet S k)
    (h1 : a < C.nextCut S k a') (h2 : a' < C.nextCut S k a) : a = a' := by
  have hpos : ∀ {b : ℝ}, (b = 0 ∨ b ∈ C.cutSet S k) → 0 ≤ b := by
    rintro b (rfl | hb)
    · exact le_rfl
    · exact hb.1.1.le
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · have hcut : a' ∈ C.cutSet S k := ha'.resolve_left (by linarith [hpos ha])
    linarith [C.nextCut_le_of_cut hfin hcut h]
  · have hcut : a ∈ C.cutSet S k := ha.resolve_left (by linarith [hpos ha'])
    linarith [C.nextCut_le_of_cut hfin hcut h]

/-- **The intervals of distinct pieces are disjoint.** -/
theorem piece_eq_of_overlap (hP : C.P.Simple) (hS : S ⊆ C.chords) {x y : ℕ × Bool × ℝ}
    (hx : x ∈ C.pieces S) (hy : y ∈ C.pieces S) (h1 : C.pieceLo S x < C.pieceHi S y)
    (h2 : C.pieceLo S y < C.pieceHi S x) : x = y := by
  have hxl := C.pieceTour_le_lo hP hS hx
  have hyl := C.pieceTour_le_lo hP hS hy
  have hxh := C.pieceHi_le hP hS hx
  have hyh := C.pieceHi_le hP hS hy
  have e1 : C.pieceTour x < C.pieceTour y + 1 := by
    have : (C.pieceTour x : ℝ) < C.pieceTour y + 1 := by linarith
    exact_mod_cast this
  have e2 : C.pieceTour y < C.pieceTour x + 1 := by
    have : (C.pieceTour y : ℝ) < C.pieceTour x + 1 := by linarith
    exact_mod_cast this
  have hT : C.pieceTour x = C.pieceTour y := by omega
  have hJ := C.tourOf_inj (C.pieceJ_lt hx.1) (C.pieceJ_lt hy.1) hT
  obtain ⟨hk, hb⟩ := C.pieceJ_inj hx.1 hy.1 hJ
  obtain ⟨k, b, a⟩ := x
  obtain ⟨k', b', a'⟩ := y
  simp only at hk hb
  subst hk hb
  have hfin := C.cutSet_finite hP hS hx.1
  unfold pieceLo pieceHi at h1 h2
  rw [hT] at h1 h2
  have ha := C.start_eq_of_overlap hfin hx.2 hy.2
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at h1 h2
  · have := ha (by linarith) (by linarith); simp only at this; rw [this]
  · have := ha (by linarith) (by linarith); simp only at this; rw [this]

/-- The start parameter of the last piece before a cut parameter (or before the end `1`). -/
theorem exists_prev_start {k : ℕ} (hfin : (C.cutSet S k).Finite) {e : ℝ}
    (he : e = 1 ∨ e ∈ C.cutSet S k) :
    ∃ a, (a = 0 ∨ a ∈ C.cutSet S k) ∧ C.nextCut S k a = e := by
  have he1 : e ≤ 1 := he.elim (fun h => h ▸ le_rfl) (fun h => h.1.2.le)
  have hle : ∀ a, a < e → C.nextCut S k a ≤ e := by
    intro a hae
    rcases he with rfl | he
    · exact C.nextCut_le_one hfin a
    · exact C.nextCut_le_of_cut hfin he hae
  set F := {c | c ∈ C.cutSet S k ∧ c < e} with hF
  have hFfin : F.Finite := hfin.subset fun _ hc => hc.1
  by_cases hne : F.Nonempty
  · set a := sSup F with ha
    have haF : a ∈ F := hne.csSup_mem hFfin
    refine ⟨a, Or.inr haF.1, le_antisymm (hle a haF.2) ?_⟩
    rcases C.nextCut_mem hfin a with h | ⟨hc, hac⟩
    · rw [h]; exact he1
    · by_contra hlt
      push Not at hlt
      have : C.nextCut S k a ≤ a := le_csSup hFfin.bddAbove ⟨hc, hlt⟩
      linarith
  · have he0 : 0 < e := he.elim (fun h => h ▸ one_pos) (fun h => h.1.1)
    refine ⟨0, Or.inl rfl, le_antisymm (hle 0 he0) ?_⟩
    rcases C.nextCut_mem hfin 0 with h | ⟨hc, -⟩
    · rw [h]; exact he1
    · by_contra hlt
      push Not at hlt
      exact hne ⟨_, hc, hlt⟩

/-- **The predecessor of a piece along `∂C`.**  A piece `x` not starting at the beginning of the
walk tour (the top vertex) is preceded by a piece `p` whose interval ends where that of `x`
starts, and `p`, `x` are consecutive along `∂C` (`ArcNext`, in one direction). -/
theorem exists_piece_pred (hP : C.P.Simple) (hS : S ⊆ C.chords) {x : ℕ × Bool × ℝ}
    (hx : x ∈ C.pieces S) (hlo : 0 < C.pieceLo S x) :
    ∃ p ∈ C.pieces S, C.pieceHi S p = C.pieceLo S x ∧ (C.ArcNext S p x ∨ C.ArcNext S x p) := by
  obtain ⟨k, b, a⟩ := x
  obtain ⟨hk, ha⟩ := hx
  simp only at hk ha
  have hfin := C.cutSet_finite hP hS hk
  have hm := C.one_le
  cases b with
  | true =>
    by_cases ha0 : a = 0
    · subst ha0
      have hlo' : 0 < C.tourOf k := by
        have : (0 : ℝ) < C.tourOf k := by
          simpa [pieceLo, pieceTour, pieceJ] using hlo
        exact_mod_cast this
      rcases Nat.eq_zero_or_pos k with rfl | hk0
      · refine ⟨(0, false, 0), ⟨hk, Or.inl rfl⟩, ?_, Or.inl ?_⟩
        · have h := C.tourOf_wrap hlo'
          simp only [pieceHi, pieceLo, pieceTour, pieceJ, Bool.false_eq_true, ↓reduceIte,
            Nat.sub_zero, sub_zero, add_zero]
          rw [← h]; push_cast; ring
        · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl, rfl⟩))
      · have hfin' := C.cutSet_finite hP hS (show k - 1 < C.m by omega)
        obtain ⟨a', ha', hn'⟩ := C.exists_prev_start hfin' (Or.inl rfl : (1 : ℝ) = 1 ∨ _)
        refine ⟨(k - 1, true, a'), ⟨by simp only; omega, ha'⟩, ?_, Or.inl ?_⟩
        · have h := C.tourOf_pred (j := k) (by omega) hk0 hlo'
          simp only [pieceHi, pieceLo, pieceTour, pieceJ, ↓reduceIte, add_zero]
          rw [hn', ← h]; push_cast; ring
        · exact Or.inr (Or.inl ⟨by simp only; omega, rfl, hn', rfl⟩)
    · have hcut : a ∈ C.cutSet S k := ha.resolve_left ha0
      obtain ⟨a', ha', hn'⟩ := C.exists_prev_start hfin (Or.inr hcut)
      refine ⟨(k, true, a'), ⟨hk, ha'⟩, ?_, Or.inl (Or.inl ⟨rfl, rfl, hn'.symm, hcut.1.2⟩)⟩
      simp only [pieceHi, pieceLo, pieceTour, pieceJ, ↓reduceIte]
      rw [hn']
  | false =>
    rcases C.nextCut_mem hfin a with hn | ⟨hncut, -⟩
    · have hlo' : 0 < C.tourOf (2 * C.m - 1 - k) := by
        have : (0 : ℝ) < C.tourOf (2 * C.m - 1 - k) := by
          simpa [pieceLo, pieceTour, pieceJ, hn] using hlo
        exact_mod_cast this
      by_cases hkm : k + 1 < C.m
      · refine ⟨(k + 1, false, 0), ⟨hkm, Or.inl rfl⟩, ?_,
          Or.inr (Or.inr (Or.inl ⟨rfl, rfl, hn, rfl⟩))⟩
        have h := C.tourOf_pred (j := 2 * C.m - 1 - k) (by omega) (by omega) hlo'
        rw [show 2 * C.m - 1 - k - 1 = 2 * C.m - 1 - (k + 1) by omega] at h
        simp only [pieceHi, pieceLo, pieceTour, pieceJ, Bool.false_eq_true, ↓reduceIte,
          sub_zero, hn, sub_self, add_zero]
        rw [← h]; push_cast; ring
      · have hkm' : k + 1 = C.m := by omega
        obtain ⟨a', ha', hn'⟩ := C.exists_prev_start hfin (Or.inl rfl : (1 : ℝ) = 1 ∨ _)
        refine ⟨(k, true, a'), ⟨hk, ha'⟩, ?_,
          Or.inl (Or.inr (Or.inr (Or.inl ⟨hkm', rfl, rfl, hn', hn⟩)))⟩
        have h := C.tourOf_pred (j := 2 * C.m - 1 - k) (by omega) (by omega) hlo'
        rw [show 2 * C.m - 1 - k - 1 = k by omega] at h
        simp only [pieceHi, pieceLo, pieceTour, pieceJ, Bool.false_eq_true, ↓reduceIte,
          hn, hn', sub_self, add_zero]
        rw [← h]; push_cast; ring
    · refine ⟨(k, false, C.nextCut S k a), ⟨hk, Or.inr hncut⟩, ?_,
        Or.inr (Or.inl ⟨rfl, rfl, rfl, hncut.1.2⟩)⟩
      simp only [pieceHi, pieceLo, pieceTour, pieceJ, Bool.false_eq_true, ↓reduceIte]


/-! ### Pieces and the walk sectors -/

/-- **A piece facing `R` meets, through `R`, every component containing the small left sector of
the walk at its midpoint position.** -/
theorem pieceFaces_meets (hP : C.P.Simple) (hS : S ⊆ C.chords) {x : ℕ × Bool × ℝ}
    (hx : x ∈ C.pieces S) {R : Set Point} (hf : C.PieceFaces S x R) {K : Set Point}
    (hK : SideSectorIn C.walk K (C.pieceTour x + 6) (C.pieceParam S x)) : (R ∩ K).Nonempty := by
  obtain ⟨r, hr, hsec⟩ := hK
  have hFa := hf _ (C.pieceMid_mem hP hS hx)
  have hcont : Tendsto (fun δ : ℝ => C.edgeOffset x.1 x.2.1 (C.pieceMid S x) δ) (𝓝[>] 0)
      (𝓝 (C.edgeLerp x.1 (C.pieceMid S x))) := by
    have hc : Continuous (fun δ : ℝ => C.edgeOffset x.1 x.2.1 (C.pieceMid S x) δ) :=
      (C.continuous_edgeOffset x.1 x.2.1).comp (continuous_const.prodMk continuous_id)
    have h0 := hc.tendsto 0
    simp only [C.edgeOffset_zero] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  have hleft : ∀ δ : ℝ, 0 < δ → sideLeft C.walk (C.pieceTour x + 6) (C.pieceParam S x)
      (C.edgeOffset x.1 x.2.1 (C.pieceMid S x) δ) := by
    intro δ hδ
    have hp : C.pieceTour x + 6 < C.walk.n := by
      rw [sideWalk_n]; have := C.pieceTour_lt hx.1; omega
    rw [sideLeft_edge (C.sideWalk_nd hP _ _ hp) (C.pieceParam_mem hP hS hx),
      C.walk_vtx_piece hx.1, C.walk_vtx_piece_succ hx.1]
    have hsq := sqLen_pos (C.vertex_ne_vertex_succ hP x.1)
    have hd := C.det_edgeOffset x.1 x.2.1 (C.pieceMid S x) δ
    obtain ⟨k, b, a⟩ := x
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte] at hd ⊢
      rw [Geometry.det_swap12, hd]
      simp only [boolSgn, Bool.false_eq_true, ↓reduceIte]
      nlinarith [mul_pos hδ hsq]
    · simp only [↓reduceIte] at hd ⊢
      rw [hd]
      simp only [boolSgn, ↓reduceIte]
      nlinarith [mul_pos hδ hsq]
  obtain ⟨δ, hδR, hδb, hδp⟩ :=
    (hFa.and ((hcont.eventually (ball_mem_nhds _ hr)).and self_mem_nhdsWithin)).exists
  exact ⟨_, hδR, hsec _ (by rw [C.sidePt_piece hx.1]; exact hδb) (hleft δ hδp)⟩

/-- The free set of the one-chord submap `{c}`. -/
theorem freeOf_singleton (c : Set Point) : C.freeOf {c} = C.dom \ c := by
  simp [freeOf]

/-! ### Splitting the walk by a chord -/

/-- The two attachment keys `ka ≠ kb` of the chord `c` to the corrected walk, with the two
distinct components of `dom C \ c` faced by the two arcs of the walk they cut. -/
def SplitKeys (c : Set Point) (ka kb : ℝ) : Prop :=
  ka ≠ kb ∧
    (∀ p < C.walk.n, ∀ t : ℝ, 0 ≤ t → t < 1 → ((p : ℝ) + t = ka ∨ (p : ℝ) + t = kb) →
      sidePt C.walk p t ∈ c) ∧
    (∃ pa pb : ℕ, ∃ ta tb : ℝ, ka = pa + ta ∧ kb = pb + tb ∧ SideAttach C.walk c pa ta ∧
      SideAttach C.walk c pb tb ∧ sidePt C.walk pa ta ≠ sidePt C.walk pb tb ∧
      c = Chazelle.segment (sidePt C.walk pa ta) (sidePt C.walk pb tb) ∧
      ∀ s ∈ Ioo (0 : ℝ) 1, lerp (sidePt C.walk pa ta) (sidePt C.walk pb tb) s ∈ C.dom) ∧
    ∃ K₁ K₂ : Set Point, K₁ ≠ K₂ ∧ (∃ c₁, K₁ = connectedComponentIn (C.dom \ c) c₁) ∧
      (∃ c₂, K₂ = connectedComponentIn (C.dom \ c) c₂) ∧
      (∀ p < C.walk.n, ∀ t : ℝ, 0 ≤ t → t < 1 → sideInArc ka kb (p + t) →
        SideSectorIn C.walk K₁ p t) ∧
      (∀ p < C.walk.n, ∀ t : ℝ, 0 ≤ t → t < 1 → sideInArc kb ka (p + t) →
        SideSectorIn C.walk K₂ p t)

/-- **Every chord splits the corrected walk** (`sideArc_split`, the side-aware Lemma 2.1). -/
theorem exists_splitKeys (hP : C.P.Simple) {c : Set Point} (hc : c ∈ C.chords) :
    ∃ ka kb : ℝ, C.SplitKeys c ka kb := by
  have hβ := C.sideGood_sideBeta hP
  set W := C.walk with hW
  obtain ⟨pa, pb, ta, tb, hA, hB, hAB⟩ := C.side_attach_exists hP C.sideBeta hc
  obtain ⟨hcab, hy, hopen, hqa, hqb⟩ := C.sideChord_attach_seg _ hc hA hB hAB
  have hA₀ := hA
  have hB₀ := hB
  have hA' := hA
  have hB' := hB
  rw [hcab] at hA' hB'
  obtain ⟨hpa, hta, hta1, haA, -⟩ := hA
  obtain ⟨hpb, htb, htb1, hbB, -⟩ := hB
  have hdisj : ∀ {pc : ℕ} {tc : ℝ}, pc < W.n → 0 ≤ tc → tc < 1 →
      (sidePt W pc tc ∈ C.set ∨ (|(sidePt W pc tc).1| = C.radius ∧
        |(sidePt W pc tc).2| < C.radius)) →
      ∀ p < W.n, ∀ t : ℝ, 0 ≤ t → t < 1 → (p = pc → t ≠ tc) → sidePt W p t = sidePt W pc tc →
        ∃ r > 0, ∀ x ∈ ball (sidePt W pc tc) r, sideLeft W pc tc x → ¬ sideLeft W p t x := by
    intro pc tc hpc htc htc1 hq p hp t ht ht1 hne heq
    exact ⟨1, one_pos, fun x _ hxA hxX =>
      C.sideWalk_disj hP hβ hpc htc htc1 hp ht ht1 hne heq hq x ⟨hxA, hxX⟩⟩
  obtain ⟨K₁, K₂, hK, ⟨c₁, hc₁⟩, ⟨c₂, hc₂⟩, harc₁, harc₂, -, -⟩ :=
    sideArc_split W C.isOpen_dom hAB (C.sideWalk_nd hP _) (C.sideWalk_trace _)
      (C.sideWalk_clean hP hβ) hopen hA' rfl hB' rfl
      (hdisj hpa hta hta1 hqa) (hdisj hpb htb htb1 hqb)
      (C.sideChord_sep hc hcab hAB hy hopen)
  rw [← hcab] at hc₁ hc₂
  refine ⟨pa + ta, pb + tb, ?_, ?_, ⟨pa, pb, ta, tb, rfl, rfl, hA₀, hB₀, hAB, hcab, hopen⟩,
    K₁, K₂, hK, ⟨c₁, hc₁⟩, ⟨c₂, hc₂⟩, harc₁, harc₂⟩
  · intro heq
    obtain ⟨h1, h2⟩ := sideKey_inj hta hta1 htb htb1 heq
    subst h1 h2
    exact hAB rfl
  · intro p _ t ht ht1 hkey
    rcases hkey with h | h
    · obtain ⟨rfl, rfl⟩ := sideKey_inj ht ht1 hta hta1 h
      exact haA
    · obtain ⟨rfl, rfl⟩ := sideKey_inj ht ht1 htb htb1 h
      exact hbB

open Classical in
/-- A fixed choice of attachment keys for each chord. -/
noncomputable def splitKeys (c : Set Point) : ℝ × ℝ :=
  if h : ∃ q : ℝ × ℝ, C.SplitKeys c q.1 q.2 then Classical.choose h else (0, 0)

theorem splitKeys_spec (hP : C.P.Simple) {c : Set Point} (hc : c ∈ C.chords) :
    C.SplitKeys c (C.splitKeys c).1 (C.splitKeys c).2 := by
  have h : ∃ q : ℝ × ℝ, C.SplitKeys c q.1 q.2 := by
    obtain ⟨ka, kb, hk⟩ := C.exists_splitKeys hP hc
    exact ⟨(ka, kb), hk⟩
  unfold splitKeys
  rw [dite_eq_left h]
  exact Classical.choose_spec h

omit C in
/-- Two keys `u < v` in different arcs cut by `ka ≠ kb` are separated by `ka` or `kb`. -/
theorem key_between {ka kb u v : ℝ} (hab : ka ≠ kb) (huv : u < v)
    (h : (sideInArc ka kb u ∧ sideInArc kb ka v) ∨ (sideInArc kb ka u ∧ sideInArc ka kb v)) :
    (u < ka ∧ ka < v) ∨ (u < kb ∧ kb < v) := by
  rcases lt_or_gt_of_ne hab with hlt | hlt
  · have e1 : ∀ w, sideInArc ka kb w ↔ ka < w ∧ w < kb := fun w => by
      simp [sideInArc, hlt]
    have e2 : ∀ w, sideInArc kb ka w ↔ kb < w ∨ w < ka := fun w => by
      simp [sideInArc, not_lt.2 hlt.le]
    simp only [e1, e2] at h
    rcases h with ⟨⟨h1, h2⟩, h3 | h3⟩ | ⟨h1 | h1, h2, h3⟩
    · exact Or.inr ⟨h2, h3⟩
    · exfalso; linarith
    · exfalso; linarith
    · exact Or.inl ⟨h1, h2⟩
  · have e1 : ∀ w, sideInArc ka kb w ↔ ka < w ∨ w < kb := fun w => by
      simp [sideInArc, not_lt.2 hlt.le]
    have e2 : ∀ w, sideInArc kb ka w ↔ kb < w ∧ w < ka := fun w => by
      simp [sideInArc, hlt]
    simp only [e1, e2] at h
    rcases h with ⟨h1 | h1, h2, h3⟩ | ⟨⟨h1, h2⟩, h3 | h3⟩
    · exfalso; linarith
    · exact Or.inr ⟨h1, h2⟩
    · exact Or.inl ⟨h2, h3⟩
    · exfalso; linarith

/-- **A chord touching `R` is attached between a piece facing `R` and a preceding piece facing
another region.**  If the piece `p` faces `R' ≠ R`, the piece `x` faces `R` and the key of `p`
is smaller than that of `x`, then some chord `c` of `S` touching `R` has one of its two
attachment keys strictly between the keys of `p` and `x`. -/
theorem exists_key_between (hP : C.P.Simple) (hS : S ⊆ C.chords) {R R' : Set Point}
    (hR : R ∈ C.regionsOf S) (hR' : R' ∈ C.regionsOf S) (hne : R ≠ R')
    {p x : ℕ × Bool × ℝ} (hp : p ∈ C.pieces S) (hx : x ∈ C.pieces S)
    (hfp : C.PieceFaces S p R') (hfx : C.PieceFaces S x R)
    (hkey : C.pieceKey S p < C.pieceKey S x) :
    ∃ c ∈ C.touching S R,
      (C.pieceKey S p < (C.splitKeys c).1 ∧ (C.splitKeys c).1 < C.pieceKey S x) ∨
      (C.pieceKey S p < (C.splitKeys c).2 ∧ (C.splitKeys c).2 < C.pieceKey S x) := by
  obtain ⟨c, hcN, hsep⟩ := C.exists_sep_chord hP hS hR hR' hne
  have hc : c ∈ C.chords := hS hcN.1
  obtain ⟨hab, hon, -, K₁, K₂, hK, ⟨c₁, hc₁⟩, ⟨c₂, hc₂⟩, harc₁, harc₂⟩ := C.splitKeys_spec hP hc
  refine ⟨c, hcN, key_between hab hkey ?_⟩
  set ka := (C.splitKeys c).1
  set kb := (C.splitKeys c).2
  -- the positions of the pieces
  have hpos : ∀ {y : ℕ × Bool × ℝ}, y ∈ C.pieces S →
      C.pieceTour y + 6 < C.walk.n ∧ 0 ≤ C.pieceParam S y ∧ C.pieceParam S y < 1 := by
    intro y hy
    have := C.pieceTour_lt hy.1
    have h := C.pieceParam_mem hP hS hy
    exact ⟨by rw [sideWalk_n]; omega, h.1.le, h.2⟩
  -- the keys of pieces are not attachment keys
  have hoff : ∀ {y : ℕ × Bool × ℝ}, y ∈ C.pieces S →
      C.pieceKey S y ≠ ka ∧ C.pieceKey S y ≠ kb := by
    intro y hy
    obtain ⟨h1, h2, h3⟩ := hpos hy
    have hnot : sidePt C.walk (C.pieceTour y + 6) (C.pieceParam S y) ∉ c := by
      rw [C.sidePt_piece hy.1]
      intro hmem
      exact C.pieceSet_not_cut hP hS hy (C.pieceMid_mem hP hS hy)
        ⟨C.pieceMid_mem_Ioo hP hS hy, c, hcN.1, hmem⟩
    constructor
    · intro h
      exact hnot (hon _ h1 _ h2 h3 (Or.inl (by rw [← h]; unfold pieceKey; push_cast; ring)))
    · intro h
      exact hnot (hon _ h1 _ h2 h3 (Or.inr (by rw [← h]; unfold pieceKey; push_cast; ring)))
  -- a region faced by a piece whose sector is in a component of `dom \ c` lies in it
  have hin : ∀ {y : ℕ × Bool × ℝ}, y ∈ C.pieces S → ∀ {Z : Set Point}, Z ∈ C.regionsOf S →
      C.PieceFaces S y Z → ∀ {K : Set Point}, (∃ c', K = connectedComponentIn (C.dom \ c) c') →
      SideSectorIn C.walk K (C.pieceTour y + 6) (C.pieceParam S y) →
      ∃ z ∈ Z, K = connectedComponentIn (C.dom \ c) z ∧ Z ⊆ K := by
    intro y hy Z hZ hfZ K ⟨c', hK'⟩ hsec
    obtain ⟨z, hzZ, hzK⟩ := C.pieceFaces_meets hP hS hy hfZ hsec
    have hKz : K = connectedComponentIn (C.dom \ c) z := by
      rw [hK'] at hzK ⊢; exact connectedComponentIn_eq hzK
    refine ⟨z, hzZ, hKz, ?_⟩
    rw [hKz]
    refine (regionsIn_isPreconnected hZ).subset_connectedComponentIn hzZ ?_
    intro q hq
    have hq' := regionsIn_subset hZ hq
    exact ⟨hq'.1, fun hqc => hq'.2 ⟨c, hcN.1, hqc⟩⟩
  -- the two pieces cannot face the same component
  have hsame : ∀ {K : Set Point}, (∃ c', K = connectedComponentIn (C.dom \ c) c') →
      SideSectorIn C.walk K (C.pieceTour p + 6) (C.pieceParam S p) →
      SideSectorIn C.walk K (C.pieceTour x + 6) (C.pieceParam S x) → False := by
    intro K hK hsp hsx
    obtain ⟨z', hz'R', -, hR'K⟩ := hin hp hR' hfp hK hsp
    obtain ⟨z, hzR, hKz, hRK⟩ := hin hx hR hfx hK hsx
    apply hsep
    have hzfree : z ∈ C.freeOf {c} := by
      rw [freeOf_singleton]
      have hq' := regionsIn_subset hR hzR
      exact ⟨hq'.1, fun hqc => hq'.2 ⟨c, hcN.1, hqc⟩⟩
    refine ⟨K, ⟨z, hzfree, by rw [hKz, ← C.freeOf_singleton]; rfl⟩, hRK, hR'K⟩
  obtain ⟨hp1, hp2, hp3⟩ := hpos hp
  obtain ⟨hx1, hx2, hx3⟩ := hpos hx
  obtain ⟨hpa, hpb⟩ := hoff hp
  obtain ⟨hxa, hxb⟩ := hoff hx
  have ekey : ∀ y : ℕ × Bool × ℝ, C.pieceKey S y =
      ((C.pieceTour y + 6 : ℕ) : ℝ) + C.pieceParam S y := fun _ => rfl
  have hswap := fun {u : ℝ} (hua : u ≠ ka) (hub : u ≠ kb) => sideInArc_swap hab hua hub
  by_cases hpA : sideInArc ka kb (C.pieceKey S p)
  · by_cases hxA : sideInArc ka kb (C.pieceKey S x)
    · exact (hsame ⟨c₁, hc₁⟩ (harc₁ _ hp1 _ hp2 hp3 (by rw [← ekey]; exact hpA))
        (harc₁ _ hx1 _ hx2 hx3 (by rw [← ekey]; exact hxA))).elim
    · have hxB : sideInArc kb ka (C.pieceKey S x) := by
        by_contra h; exact hxA ((hswap hxa hxb).2 h)
      exact Or.inl ⟨hpA, hxB⟩
  · have hpB : sideInArc kb ka (C.pieceKey S p) := by
      by_contra h; exact hpA ((hswap hpa hpb).2 h)
    by_cases hxA : sideInArc ka kb (C.pieceKey S x)
    · exact Or.inr ⟨hpB, hxA⟩
    · have hxB : sideInArc kb ka (C.pieceKey S x) := by
        by_contra h; exact hxA ((hswap hxa hxb).2 h)
      exact (hsame ⟨c₂, hc₂⟩ (harc₂ _ hp1 _ hp2 hp3 (by rw [← ekey]; exact hpB))
        (harc₂ _ hx1 _ hx2 hx3 (by rw [← ekey]; exact hxB))).elim


/-! ### The arcs of a region -/

/-- Linking is symmetric. -/
theorem arcLink_symm {S : Set (Set Point)} {x y : ℕ × Bool × ℝ} (h : C.ArcLink S x y) :
    C.ArcLink S y x := by
  obtain ⟨hx, hy, hn, R, hR, hfx, hfy⟩ := h
  exact ⟨hy, hx, hn.symm, R, hR, hfy, hfx⟩

/-- Membership in arcs is symmetric. -/
theorem mem_arcOf_symm {S : Set (Set Point)} {x y : ℕ × Bool × ℝ} (h : y ∈ C.arcOf S x) :
    x ∈ C.arcOf S y :=
  reflTransGen_symm (fun _ _ h' => C.arcLink_symm h') h

/-- The *arc starts* of a region: the pieces facing it whose interval starts first (in the
order of the walk tour from the top vertex) in their arc. -/
def arcStarts (S : Set (Set Point)) (R : Set Point) : Set (ℕ × Bool × ℝ) :=
  {x | x ∈ C.facingPieces S R ∧ ∀ y ∈ C.arcOf S x, C.pieceLo S x ≤ C.pieceLo S y}

theorem arcStarts_subset (R : Set Point) : C.arcStarts S R ⊆ C.facingPieces S R :=
  fun _ hx => hx.1

theorem arcStarts_finite (hP : C.P.Simple) (hS : S ⊆ C.chords) (R : Set Point) :
    (C.arcStarts S R).Finite :=
  (C.facingPieces_finite hP hS R).subset (C.arcStarts_subset R)

/-- **Every arc of `R` contains an arc start.** -/
theorem exists_arcStart (hP : C.P.Simple) (hS : S ⊆ C.chords) {R : Set Point}
    (hR : R ∈ C.regionsOf S) {x : ℕ × Bool × ℝ} (hx : x ∈ C.facingPieces S R) :
    ∃ y ∈ C.arcStarts S R, y ∈ C.arcOf S x := by
  have hsub := C.arcOf_subset_facingPieces hP hS hR hx
  have hfin : (C.arcOf S x).Finite := (C.facingPieces_finite hP hS R).subset hsub
  obtain ⟨y, hy, hmin⟩ := Set.exists_min_image (C.arcOf S x) (C.pieceLo S) hfin
    ⟨x, Relation.ReflTransGen.refl⟩
  refine ⟨y, ⟨hsub hy, fun z hz => hmin z (Relation.ReflTransGen.trans hy hz)⟩, hy⟩

/-- An arc start of `R` not at the beginning of the tour is preceded by a piece facing another
region, and a chord touching `R` is attached strictly between the two. -/
theorem arcStart_sep (hP : C.P.Simple) (hS : S ⊆ C.chords) {R : Set Point}
    (hR : R ∈ C.regionsOf S) {x : ℕ × Bool × ℝ} (hx : x ∈ C.arcStarts S R)
    (hlo : 0 < C.pieceLo S x) :
    ∃ p ∈ C.pieces S, C.pieceHi S p = C.pieceLo S x ∧ ∃ c ∈ C.touching S R,
      (C.pieceKey S p < (C.splitKeys c).1 ∧ (C.splitKeys c).1 < C.pieceKey S x) ∨
      (C.pieceKey S p < (C.splitKeys c).2 ∧ (C.splitKeys c).2 < C.pieceKey S x) := by
  obtain ⟨⟨hxp, hfx⟩, hmin⟩ := hx
  obtain ⟨p, hp, hhi, hnext⟩ := C.exists_piece_pred hP hS hxp hlo
  obtain ⟨R', hR', hfp⟩ := C.exists_pieceFaces hP hS hp
  have hne : R ≠ R' := by
    rintro rfl
    have hlink : C.ArcLink S x p := ⟨hxp, hp, hnext.symm, R, hR, hfx, hfp⟩
    have := hmin p (Relation.ReflTransGen.single hlink)
    linarith [C.pieceLo_lt_hi hP hS hp]
  have hkey : C.pieceKey S p < C.pieceKey S x := by
    linarith [C.pieceKey_lt_hi hP hS hp, C.pieceLo_lt_key hP hS hxp]
  exact ⟨p, hp, hhi, C.exists_key_between hP hS hR hR' hne hp hxp hfp hfx hkey⟩

/-- The key of a piece is at most the key of any piece whose interval ends after it starts
and does not come before it. -/
theorem pieceKey_le_of_lo_lt (hP : C.P.Simple) (hS : S ⊆ C.chords) {x p x' : ℕ × Bool × ℝ}
    (hx : x ∈ C.pieces S) (hp : p ∈ C.pieces S) (hhi : C.pieceHi S p = C.pieceLo S x')
    (hlt : C.pieceLo S x < C.pieceLo S x') : C.pieceKey S x ≤ C.pieceKey S p := by
  by_cases hpx : p = x
  · rw [hpx]
  · have hle : C.pieceHi S x ≤ C.pieceLo S p := by
      by_contra h
      push Not at h
      exact hpx (C.piece_eq_of_overlap hP hS hp hx h (by rw [hhi]; exact hlt))
    linarith [C.pieceKey_lt_hi hP hS hx, C.pieceLo_lt_key hP hS hp]

/-- **Arc starts and chords.**  The number of arc starts of a region `R` is at most
`2 · #{chords of S touching R} + 1`: every arc start not at the beginning of the tour is
followed, just before it, by an attachment of a chord touching `R`, and distinct arc starts give
distinct attachments. -/
theorem ncard_arcStarts_le (hP : C.P.Simple) (hS : S ⊆ C.chords) {R : Set Point}
    (hR : R ∈ C.regionsOf S) :
    (C.arcStarts S R).ncard ≤ 2 * (C.touching S R).ncard + 1 := by
  classical
  set A := C.arcStarts S R with hA
  set A₀ := {x | x ∈ A ∧ C.pieceLo S x ≤ 0} with hA₀
  set A₁ := {x | x ∈ A ∧ 0 < C.pieceLo S x} with hA₁
  have hAeq : A = A₀ ∪ A₁ := by
    ext x
    simp only [hA₀, hA₁, mem_union, mem_ofPred_eq]
    constructor
    · intro hx
      rcases le_or_gt (C.pieceLo S x) 0 with h | h
      · exact Or.inl ⟨hx, h⟩
      · exact Or.inr ⟨hx, h⟩
    · rintro (⟨hx, -⟩ | ⟨hx, -⟩) <;> exact hx
  -- at most one arc start at the beginning of the tour
  have h₀ : A₀.ncard ≤ 1 := by
    refine (Set.ncard_le_one ((C.arcStarts_finite hP hS R).subset fun _ h => h.1)).2
      fun x hx y hy => ?_
    have hxp := hx.1.1.1
    have hyp := hy.1.1.1
    have hx0 : C.pieceLo S x = 0 :=
      le_antisymm hx.2 ((Nat.cast_nonneg _).trans (C.pieceTour_le_lo hP hS hxp))
    have hy0 : C.pieceLo S y = 0 :=
      le_antisymm hy.2 ((Nat.cast_nonneg _).trans (C.pieceTour_le_lo hP hS hyp))
    exact C.piece_eq_of_overlap hP hS hxp hyp
      (by rw [hx0, ← hy0]; exact C.pieceLo_lt_hi hP hS hyp)
      (by rw [hy0, ← hx0]; exact C.pieceLo_lt_hi hP hS hxp)
  -- the other arc starts inject into the attachments of the chords touching `R`
  have hspec : ∀ x ∈ A₁, ∃ q : Set Point × Bool, q ∈ C.touching S R ×ˢ (univ : Set Bool) ∧
      ∃ p ∈ C.pieces S, C.pieceHi S p = C.pieceLo S x ∧
        C.pieceKey S p < (if q.2 then (C.splitKeys q.1).1 else (C.splitKeys q.1).2) ∧
        (if q.2 then (C.splitKeys q.1).1 else (C.splitKeys q.1).2) < C.pieceKey S x := by
    intro x hx
    obtain ⟨p, hp, hhi, c, hc, h⟩ := C.arcStart_sep hP hS hR hx.1 hx.2
    rcases h with h | h
    · exact ⟨(c, true), ⟨hc, mem_univ _⟩, p, hp, hhi, h⟩
    · exact ⟨(c, false), ⟨hc, mem_univ _⟩, p, hp, hhi, h⟩
  choose! g hg using hspec
  have h₁ : A₁.ncard ≤ (C.touching S R ×ˢ (univ : Set Bool)).ncard := by
    refine Set.ncard_le_ncard_of_injOn g (fun x hx => (hg x hx).1) ?_
      ((C.touching_finite hS R).prod (Set.toFinite _))
    intro x hx x' hx' hgg
    by_contra hne
    obtain ⟨-, p, hp, hhi, hk1, hk2⟩ := hg x hx
    obtain ⟨-, p', hp', hhi', hk1', hk2'⟩ := hg x' hx'
    rw [hgg] at hk1 hk2
    have hxp := hx.1.1.1
    have hxp' := hx'.1.1.1
    rcases lt_trichotomy (C.pieceLo S x) (C.pieceLo S x') with hlt | heq | hgt
    · have := C.pieceKey_le_of_lo_lt hP hS hxp hp' hhi' hlt
      linarith
    · exact hne (C.piece_eq_of_overlap hP hS hxp hxp'
        (by rw [heq]; exact C.pieceLo_lt_hi hP hS hxp')
        (by rw [← heq]; exact C.pieceLo_lt_hi hP hS hxp))
    · have := C.pieceKey_le_of_lo_lt hP hS hxp' hp hhi hgt
      linarith
  have hprod : (C.touching S R ×ˢ (univ : Set Bool)).ncard = (C.touching S R).ncard * 2 := by
    rw [Set.ncard_prod, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_bool]
  calc A.ncard = (A₀ ∪ A₁).ncard := by rw [← hAeq]
    _ ≤ A₀.ncard + A₁.ncard := Set.ncard_union_le _ _
    _ ≤ 2 * (C.touching S R).ncard + 1 := by rw [hprod] at h₁; omega

/-- **The arcs of a region (Lemma 2.2 counting form).**  For a region `R` of a submap
`S ⊆ C.chords`, there is a finite set `T` of pieces facing `R` meeting every arc of `R`, with
`|T| ≤ 2 · #{chords of S touching R} + 1`. -/
theorem exists_arc_reps (hP : C.P.Simple) (hS : S ⊆ C.chords) {R : Set Point}
    (hR : R ∈ C.regionsOf S) :
    ∃ T : Finset (ℕ × Bool × ℝ), (↑T : Set (ℕ × Bool × ℝ)) ⊆ C.facingPieces S R ∧
      (∀ x ∈ C.facingPieces S R, ∃ y ∈ T, y ∈ C.arcOf S x) ∧
      T.card ≤ 2 * (C.touching S R).ncard + 1 := by
  have hfin := C.arcStarts_finite hP hS R
  refine ⟨hfin.toFinset, by rw [hfin.coe_toFinset]; exact C.arcStarts_subset R, ?_, ?_⟩
  · intro x hx
    obtain ⟨y, hy, hyx⟩ := C.exists_arcStart hP hS hR hx
    exact ⟨y, hfin.mem_toFinset.2 hy, hyx⟩
  · rw [← Set.ncard_eq_toFinset_card _ hfin]
    exact C.ncard_arcStarts_le hP hS hR

/-- **Lemma 2.3, second half, arc count.**  A region of a conformal submap `S ⊆ C.chords` has
at most `9` arcs: a set `T` of at most `9` pieces facing `R` meets every arc of `R`. -/
theorem lemma_2_3_arcs (hP : C.P.Simple) (hS : S ⊆ C.chords) (hconf : C.IsConformal S)
    {R : Set Point} (hR : R ∈ C.regionsOf S) :
    ∃ T : Finset (ℕ × Bool × ℝ), (↑T : Set (ℕ × Bool × ℝ)) ⊆ C.facingPieces S R ∧
      (∀ x ∈ C.facingPieces S R, ∃ y ∈ T, y ∈ C.arcOf S x) ∧ T.card ≤ 9 := by
  obtain ⟨T, hT, hmeet, hcard⟩ := C.exists_arc_reps hP hS hR
  have h4 := C.ncard_touching_le_four hP hS hconf hR
  exact ⟨T, hT, hmeet, by omega⟩

/-- The edges of `∂C` (pairs `(edge, side)`) bounding a region: those carrying a piece facing
it. -/
def boundaryEdges (S : Set (Set Point)) (R : Set Point) : Set (ℕ × Bool) :=
  (fun y : ℕ × Bool × ℝ => (y.1, y.2.1)) '' C.facingPieces S R

/-- **Lemma 2.3, second half (Chazelle, p. 496): each region is bounded by `O(γ)` edges.**  In a
conformal γ-semigranular submap `S ⊆ C.chords`, a region `R` has a set `T` of at most `9`
pieces meeting all its arcs, its arcs carry (counted arc by arc) at most `9 γ` edges of `∂C`,
and the number of edges of `∂C` bounding `R` is at most `9 γ`. -/
theorem lemma_2_3_edges (hP : C.P.Simple) (hS : S ⊆ C.chords) (hconf : C.IsConformal S)
    {γ : ℕ} (hsemi : C.IsSemigranular S γ) {R : Set Point} (hR : R ∈ C.regionsOf S) :
    ∃ T : Finset (ℕ × Bool × ℝ), (↑T : Set (ℕ × Bool × ℝ)) ⊆ C.facingPieces S R ∧
      (∀ x ∈ C.facingPieces S R, ∃ y ∈ T, y ∈ C.arcOf S x) ∧ T.card ≤ 9 ∧
      ∑ x ∈ T, (C.arcEdges S x).ncard ≤ 9 * γ ∧ (C.boundaryEdges S R).ncard ≤ 9 * γ := by
  obtain ⟨T, hT, hmeet, hcard⟩ := C.lemma_2_3_arcs hP hS hconf hR
  have hsum := C.sum_arcEdges_le hP hS hsemi hR T hT
  have hsum9 : ∑ x ∈ T, (C.arcEdges S x).ncard ≤ 9 * γ :=
    hsum.trans (Nat.mul_le_mul_right _ hcard)
  refine ⟨T, hT, hmeet, hcard, hsum9, ?_⟩
  have hsub : C.boundaryEdges S R ⊆ ⋃ x ∈ T, C.arcEdges S x := by
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨x, hxT, hxy⟩ := hmeet y hy
    exact mem_biUnion hxT ⟨y, C.mem_arcOf_symm hxy, rfl⟩
  have hfin : (⋃ x ∈ T, C.arcEdges S x).Finite :=
    T.finite_toSet.biUnion fun x hx =>
      ((C.facingPieces_finite hP hS R).subset
        (C.arcOf_subset_facingPieces hP hS hR (hT hx))).image _
  exact (Set.ncard_le_ncard hsub hfin).trans ((ncard_biUnion_finset_le T _).trans hsum9)


/-! ### Arc links at the vertices of the chain -/

/-- A region facing a piece whose walk sector lies in a component `K` of `dom C \ c` (`c ∈ S`)
is contained in `K`. -/
theorem region_subset_of_sector (hP : C.P.Simple) (hS : S ⊆ C.chords) {c : Set Point}
    (hcS : c ∈ S) {y : ℕ × Bool × ℝ} (hy : y ∈ C.pieces S) {Z : Set Point}
    (hZ : Z ∈ C.regionsOf S) (hfZ : C.PieceFaces S y Z) {K : Set Point}
    (hK : ∃ c', K = connectedComponentIn (C.dom \ c) c')
    (hsec : SideSectorIn C.walk K (C.pieceTour y + 6) (C.pieceParam S y)) : Z ⊆ K := by
  obtain ⟨c', hK'⟩ := hK
  obtain ⟨z, hzZ, hzK⟩ := C.pieceFaces_meets hP hS hy hfZ hsec
  have hKz : K = connectedComponentIn (C.dom \ c) z := by
    rw [hK'] at hzK ⊢; exact connectedComponentIn_eq hzK
  rw [hKz]
  refine (regionsIn_isPreconnected hZ).subset_connectedComponentIn hzZ ?_
  intro q hq
  have hq' := regionsIn_subset hZ hq
  exact ⟨hq'.1, fun hqc => hq'.2 ⟨c, hcS, hqc⟩⟩

/-- The walk points on the tour edge of a piece. -/
theorem sidePt_piece_gen {x : ℕ × Bool × ℝ} (hx : x.1 < C.m) (t : ℝ) :
    sidePt C.walk (C.pieceTour x + 6) t = C.edgeLerp x.1 (if x.2.1 then t else 1 - t) := by
  rw [C.sidePt_tour _ (C.pieceTour_lt hx), C.sideTour_pieceTour hx, C.sideTour_pieceTour_succ hx]
  unfold edgeLerp
  split_ifs
  · rfl
  · apply point_ext <;> simp only [lerp_fst, lerp_snd] <;> ring

/-- The walk points inside the interval of a piece are on no chord of `S`. -/
theorem sidePt_piece_not_mem (hP : C.P.Simple) (hS : S ⊆ C.chords) {x : ℕ × Bool × ℝ}
    (hx : x ∈ C.pieces S) {t : ℝ} (h1 : C.pieceLo S x < C.pieceTour x + t)
    (h2 : (C.pieceTour x : ℝ) + t < C.pieceHi S x) :
    sidePt C.walk (C.pieceTour x + 6) t ∉ ⋃₀ S := by
  rw [C.sidePt_piece_gen hx.1]
  have hmem : (if x.2.1 then t else 1 - t) ∈ C.pieceSet S x := by
    unfold pieceLo at h1
    unfold pieceHi at h2
    unfold pieceSet
    split_ifs at h1 h2 ⊢ <;> constructor <;> linarith
  intro hin
  exact C.pieceSet_not_cut hP hS hx hmem ⟨C.pieceSet_subset hP hS hx hmem, hin⟩

/-- At a junction of two consecutive tour edges, the second piece starts at its tour edge. -/
theorem pieceLo_junction (hP : C.P.Simple) (hS : S ⊆ C.chords) {x y : ℕ × Bool × ℝ}
    (hx : x ∈ C.pieces S) (hy : y ∈ C.pieces S) (hhi : C.pieceHi S x = C.pieceLo S y)
    (htour : C.pieceTour y = C.pieceTour x + 1) : C.pieceLo S y = C.pieceTour y := by
  apply le_antisymm _ (C.pieceTour_le_lo hP hS hy)
  rw [← hhi, htour]
  have := C.pieceHi_le hP hS hx
  push_cast
  linarith

/-- **Walk positions at a junction.**  If the piece `x` ends at the end of its tour edge and the
piece `y` starts the next tour edge, the only walk position strictly between their midpoints
whose point lies on a chord of `S` is the vertex between them. -/
theorem junction_pos (hP : C.P.Simple) (hS : S ⊆ C.chords) {x y : ℕ × Bool × ℝ}
    (hx : x ∈ C.pieces S) (hy : y ∈ C.pieces S) (hhi : C.pieceHi S x = C.pieceLo S y)
    (htour : C.pieceTour y = C.pieceTour x + 1) {p : ℕ} {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1)
    (hk1 : C.pieceKey S x < p + t) (hk2 : p + t < C.pieceKey S y)
    (hmem : sidePt C.walk p t ∈ ⋃₀ S) : p = C.pieceTour y + 6 ∧ t = 0 := by
  have hlo := C.pieceLo_junction hP hS hx hy hhi htour
  have hkx' : (C.pieceTour x : ℝ) + 6 < C.pieceKey S x := by
    have := C.pieceLo_lt_key hP hS hx; have := C.pieceTour_le_lo hP hS hx; linarith
  have hky : C.pieceKey S y < C.pieceTour x + 8 := by
    have h1 := C.pieceKey_lt_hi hP hS hy
    have h2 := C.pieceHi_le hP hS hy
    rw [htour] at h2
    push_cast at h2
    linarith
  have hp1 : C.pieceTour x + 6 ≤ p := by
    have : (C.pieceTour x : ℝ) + 6 < p + 1 := by linarith
    have : C.pieceTour x + 6 < p + 1 := by exact_mod_cast this
    omega
  have hp2 : p ≤ C.pieceTour x + 7 := by
    have : (p : ℝ) < C.pieceTour x + 8 := by linarith
    have : p < C.pieceTour x + 8 := by exact_mod_cast this
    omega
  rcases (show p = C.pieceTour x + 6 ∨ p = C.pieceTour x + 7 by omega) with rfl | rfl
  · exfalso
    refine C.sidePt_piece_not_mem hP hS hx ?_ ?_ hmem
    · have := C.pieceLo_lt_key hP hS hx; push_cast at hk1; linarith
    · rw [hhi, hlo, htour]; push_cast; linarith
  · rcases ht0.lt_or_eq with htp | rfl
    · exfalso
      rw [show C.pieceTour x + 7 = C.pieceTour y + 6 by omega] at hmem hk2
      refine C.sidePt_piece_not_mem hP hS hy ?_ ?_ hmem
      · rw [hlo]; linarith
      · have := C.pieceKey_lt_hi hP hS hy; push_cast at hk2; linarith
    · exact ⟨by omega, rfl⟩

omit C in
/-- A segment from the point of a position of the walk, with a point in the left sector there,
is attached at that position. -/
theorem attach_of_sector {W : Polygon} {c : Set Point} {w e : Point}
    (hc : c = Chazelle.segment w e) {p : ℕ} {t : ℝ} (hp : p < W.n) (ht0 : 0 ≤ t) (ht1 : t < 1)
    (hw : sidePt W p t = w) {z : Point} (hz : z ∈ c) (hzl : sideLeft W p t z) :
    SideAttach W c p t := by
  refine ⟨hp, ht0, ht1, by rw [hw, hc]; exact Geometry.left_mem_segment _ _, 1, one_pos, ?_⟩
  rw [hc] at hz
  obtain ⟨s, hs0, hs1, rfl⟩ := Geometry.mem_segment_iff_lerp.1 hz
  have hsub : ∀ r : ℝ, lerp w e r - w = r • (e - w) := fun r => by
    apply point_ext <;> simp [lerp]
  unfold sideLeft sideLeftOf at hzl
  rw [hw] at hzl
  have hs : 0 < s := by
    rcases hs0.lt_or_eq with h | h
    · exact h
    · exfalso
      rw [← h, lerp_zero, sub_self] at hzl
      exact sideCcw_zero _ _ hzl
  intro z' hz' hne _
  rw [hc] at hz'
  obtain ⟨s', hs0', hs1', rfl⟩ := Geometry.mem_segment_iff_lerp.1 hz'
  have hs' : 0 < s' := by
    rcases hs0'.lt_or_eq with h | h
    · exact h
    · exfalso; exact hne (by rw [← h, lerp_zero, hw])
  unfold sideLeft sideLeftOf
  rw [hw]
  have e1 : lerp w e s' - w = (s' / s) • (lerp w e s - w) := by
    rw [hsub, hsub, smul_smul, div_mul_cancel₀ _ hs.ne']
  rw [e1, sideCcw_smul (div_pos hs' hs)]
  exact hzl

omit C in
theorem inArc_of_between {a b u v : ℝ} (hua : u < a) (hav : a < v) (hb : b < u ∨ v < b) :
    sideInArc a b v ∧ sideInArc b a u := by
  unfold sideInArc
  rcases hb with hb | hb
  · have h1 : ¬ a < b := by linarith
    have h2 : b < a := by linarith
    simp only [h1, h2, ↓reduceIte]
    exact ⟨Or.inl hav, hb, hua⟩
  · have h1 : a < b := by linarith
    have h2 : ¬ b < a := by linarith
    simp only [h1, h2, ↓reduceIte]
    exact ⟨⟨hav, hb⟩, Or.inr hua⟩

/-- **Arc links at a junction of the walk tour (generic form).**  Let the piece `x` end at the
end of its tour edge and the piece `y` start the next tour edge (so they are consecutive along
`∂C` across the chain vertex `w` between the two tour edges, and `w` is not where the walk
enters `∂C`).  Then `x` and `y` face the same region iff no chord of `S` through `w` has a point
in the open left sector of the walk at `w`. -/
theorem junction_iff (hP : C.P.Simple) (hS : S ⊆ C.chords) {x y : ℕ × Bool × ℝ}
    (hx : x ∈ C.pieces S) (hy : y ∈ C.pieces S) (hhi : C.pieceHi S x = C.pieceLo S y)
    (htour : C.pieceTour y = C.pieceTour x + 1) {R R' : Set Point} (hR : R ∈ C.regionsOf S)
    (hR' : R' ∈ C.regionsOf S) (hfx : C.PieceFaces S x R) (hfy : C.PieceFaces S y R') :
    R = R' ↔ ¬ ∃ c ∈ S, sidePt C.walk (C.pieceTour y + 6) 0 ∈ c ∧
      ∃ z ∈ c, sideLeft C.walk (C.pieceTour y + 6) 0 z := by
  have hβ := C.sideGood_sideBeta hP
  set q := C.pieceTour y + 6 with hq
  have hqn : q < C.walk.n := by rw [sideWalk_n]; have := C.pieceTour_lt hy.1; omega
  have hlo := C.pieceLo_junction hP hS hx hy hhi htour
  have hkx : C.pieceKey S x < q := by
    have := C.pieceKey_lt_hi hP hS hx
    rw [hhi, hlo] at this
    rw [hq]; push_cast; linarith
  have hky : (q : ℝ) < C.pieceKey S y := by
    have := C.pieceLo_lt_key hP hS hy
    rw [hlo] at this
    rw [hq]; push_cast; linarith
  have hkey : C.pieceKey S x < C.pieceKey S y := hkx.trans hky
  have ekey : ∀ z : ℕ × Bool × ℝ, C.pieceKey S z =
      ((C.pieceTour z + 6 : ℕ) : ℝ) + C.pieceParam S z := fun _ => rfl
  -- the midpoints of pieces are on no chord of `S`
  have hnotc : ∀ {z : ℕ × Bool × ℝ}, z ∈ C.pieces S →
      sidePt C.walk (C.pieceTour z + 6) (C.pieceParam S z) ∉ ⋃₀ S := by
    intro z hz hmem
    rw [C.sidePt_piece hz.1] at hmem
    exact C.pieceSet_not_cut hP hS hz (C.pieceMid_mem hP hS hz)
      ⟨C.pieceMid_mem_Ioo hP hS hz, hmem⟩
  -- a walk position with the key of a piece is its midpoint position
  have hkeypos : ∀ {z : ℕ × Bool × ℝ}, z ∈ C.pieces S → ∀ {p : ℕ} {t : ℝ}, 0 ≤ t → t < 1 →
      (p : ℝ) + t = C.pieceKey S z → sidePt C.walk p t ∉ ⋃₀ S := by
    intro z hz p t ht0 ht1 heq
    have hpar := C.pieceParam_mem hP hS hz
    rw [ekey] at heq
    obtain ⟨rfl, rfl⟩ := sideKey_inj ht0 ht1 hpar.1.le hpar.2 heq
    exact hnotc hz
  -- the other attachment key is outside `[key x, key y]`
  have hout : ∀ {c : Set Point}, c ∈ S → ∀ {p : ℕ} {t : ℝ}, p < C.walk.n → 0 ≤ t → t < 1 →
      sidePt C.walk p t ∈ c → sidePt C.walk p t ≠ sidePt C.walk q 0 →
      (p : ℝ) + t < C.pieceKey S x ∨ C.pieceKey S y < p + t := by
    intro c hcS p t _ ht0 ht1 hmem hne
    have hmem' : sidePt C.walk p t ∈ ⋃₀ S := ⟨c, hcS, hmem⟩
    by_contra hcon
    push Not at hcon
    rcases hcon.1.lt_or_eq with h1 | h1
    · rcases hcon.2.lt_or_eq with h2 | h2
      · obtain ⟨rfl, rfl⟩ := C.junction_pos hP hS hx hy hhi htour ht0 ht1 h1 h2 hmem'
        exact hne rfl
      · exact hkeypos hy ht0 ht1 h2 hmem'
    · exact hkeypos hx ht0 ht1 h1.symm hmem'
  constructor
  · rintro rfl ⟨c, hcS, hwc, z, hzc, hzl⟩
    have hc := hS hcS
    obtain ⟨hab, -, ⟨pa, pb, ta, tb, hka, hkb, hA, hB, hAB, hcab, hopen⟩, K₁, K₂, hK, hK₁, hK₂,
      harc₁, harc₂⟩ := C.splitKeys_spec hP hc
    set ka := (C.splitKeys c).1
    set kb := (C.splitKeys c).2
    have hA₀ := hA
    have hB₀ := hB
    obtain ⟨hpa, hta, hta1, haA, -⟩ := hA
    obtain ⟨hpb, htb, htb1, hbB, -⟩ := hB
    have hw_nd : sidePt C.walk q 0 ∉ C.dom :=
      C.sideWalk_trace _ q hqn 0 le_rfl zero_le_one
    have hends := C.sideSeg_endpoints hopen (hcab ▸ hwc) hw_nd
    obtain ⟨hpy1, hpy2, hpy3⟩ : C.pieceTour y + 6 < C.walk.n ∧ 0 ≤ C.pieceParam S y ∧
        C.pieceParam S y < 1 := by
      have := C.pieceParam_mem hP hS hy; exact ⟨hqn, this.1.le, this.2⟩
    obtain ⟨hpx1, hpx2, hpx3⟩ : C.pieceTour x + 6 < C.walk.n ∧ 0 ≤ C.pieceParam S x ∧
        C.pieceParam S x < 1 := by
      have := C.pieceParam_mem hP hS hx
      refine ⟨?_, this.1.le, this.2⟩
      rw [sideWalk_n]; have := C.pieceTour_lt hx.1; omega
    -- the regions faced by `x` and `y` lie in the components faced by their positions
    have hfin : ∀ {K K' : Set Point}, (∃ c', K = connectedComponentIn (C.dom \ c) c') →
        (∃ c', K' = connectedComponentIn (C.dom \ c) c') →
        SideSectorIn C.walk K (C.pieceTour y + 6) (C.pieceParam S y) →
        SideSectorIn C.walk K' (C.pieceTour x + 6) (C.pieceParam S x) → K = K' := by
      intro K K' hK hK' hsK hsK'
      have h1 := C.region_subset_of_sector hP hS hcS hy hR hfy hK hsK
      have h2 := C.region_subset_of_sector hP hS hcS hx hR hfx hK' hsK'
      obtain ⟨r, hr⟩ := regionsIn_nonempty hR
      obtain ⟨c', rfl⟩ := hK
      obtain ⟨c'', rfl⟩ := hK'
      rw [connectedComponentIn_eq (h1 hr), connectedComponentIn_eq (h2 hr)]
    rcases hends with h | h
    · -- the attachment `A` is at the junction
      have hatt : SideAttach C.walk c q 0 :=
        attach_of_sector (e := sidePt C.walk pb tb) (by rw [hcab, ← h]) hqn le_rfl one_pos rfl
          hzc hzl
      obtain ⟨rfl, rfl⟩ := C.sideAttach_unique hP hβ hc hatt hA₀ h
      have hkaq : ka = (q : ℝ) := by rw [hka]; simp
      have hbo := hout hcS hpb htb htb1 hbB (by rw [h]; exact Ne.symm hAB)
      rw [← hkb] at hbo
      obtain ⟨h1, h2⟩ := inArc_of_between (a := ka) (b := kb) (by rw [hkaq]; exact hkx)
        (by rw [hkaq]; exact hky) hbo
      exact hK (hfin hK₁ hK₂ (harc₁ _ hpy1 _ hpy2 hpy3 (by rw [← ekey]; exact h1))
        (harc₂ _ hpx1 _ hpx2 hpx3 (by rw [← ekey]; exact h2)))
    · have hatt : SideAttach C.walk c q 0 :=
        attach_of_sector (e := sidePt C.walk pa ta) (by rw [hcab, ← h, segment_comm]) hqn
          le_rfl one_pos rfl hzc hzl
      obtain ⟨rfl, rfl⟩ := C.sideAttach_unique hP hβ hc hatt hB₀ h
      have hkbq : kb = (q : ℝ) := by rw [hkb]; simp
      have hao := hout hcS hpa hta hta1 haA (by rw [h]; exact hAB)
      rw [← hka] at hao
      obtain ⟨h1, h2⟩ := inArc_of_between (a := kb) (b := ka) (by rw [hkbq]; exact hkx)
        (by rw [hkbq]; exact hky) hao
      exact hK (hfin hK₂ hK₁ (harc₂ _ hpy1 _ hpy2 hpy3 (by rw [← ekey]; exact h1))
        (harc₁ _ hpx1 _ hpx2 hpx3 (by rw [← ekey]; exact h2))).symm
  · intro hno
    by_contra hne
    apply hno
    obtain ⟨c, hcN, hbet⟩ := C.exists_key_between hP hS hR' hR (Ne.symm hne) hx hy hfx hfy hkey
    have hcS : c ∈ S := hcN.1
    have hc := hS hcS
    obtain ⟨-, -, ⟨pa, pb, ta, tb, hka, hkb, hA, hB, hAB, hcab, -⟩, -⟩ :=
      C.splitKeys_spec hP hc
    have hA' := hA
    have hB' := hB
    obtain ⟨-, hta, hta1, haA, -⟩ := hA
    obtain ⟨-, htb, htb1, hbB, -⟩ := hB
    rcases hbet with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [hka] at h1 h2
      obtain ⟨rfl, rfl⟩ := C.junction_pos hP hS hx hy hhi htour hta hta1 h1 h2 ⟨c, hcS, haA⟩
      obtain ⟨s, hs, hs1⟩ :=
        ((sideAttach_eventually hA' hcab hAB).and (Ioo_mem_nhdsGT one_pos)).exists
      exact ⟨c, hcS, haA, _, by rw [hcab]; exact lerp_mem_segment _ _ hs1.1.le hs1.2.le, hs⟩
    · rw [hkb] at h1 h2
      obtain ⟨rfl, rfl⟩ := C.junction_pos hP hS hx hy hhi htour htb htb1 h1 h2 ⟨c, hcS, hbB⟩
      have hcba : c = Chazelle.segment (sidePt C.walk (C.pieceTour y + 6) 0)
          (sidePt C.walk pa ta) := by
        rw [hcab, segment_comm]
      obtain ⟨s, hs, hs1⟩ :=
        ((sideAttach_eventually hB' hcba (Ne.symm hAB)).and (Ioo_mem_nhdsGT one_pos)).exists
      exact ⟨c, hcS, hbB, _, by rw [hcba]; exact lerp_mem_segment _ _ hs1.1.le hs1.2.le, hs⟩


/-! ### Arc links at the chain vertices: explicit forms -/

theorem tourOf_pos_of_ne_top {j : ℕ} (h : sideE C.m j ≠ C.topIdx) :
    0 < C.tourOf j := by
  have hts := C.tourStart_lt
  by_contra h0
  push Not at h0
  unfold tourOf at h0
  split_ifs at h0 with hle
  · have hj' : j = C.tourStart := by omega
    apply h
    rw [hj']
    exact C.sideE_sideS C.sideBeta
  · omega

theorem sideTour_tourOf {j : ℕ} (hj : j < 2 * C.m) :
    C.sideTour C.sideBeta (C.tourOf j) = C.vertex (sideE C.m j) := by
  unfold sideTour; rw [sideIdx_eq, C.sideS_add_tourOf hj]

theorem sideTour_tourOf_succ {j : ℕ} (hj : j < 2 * C.m) :
    C.sideTour C.sideBeta (C.tourOf j + 1) = C.vertex (sideE C.m (j + 1)) := by
  unfold sideTour; rw [sideIdx_succ, C.sideS_add_tourOf hj]

/-- The walk vertex and its left sector at the junction of the tour indices `jp`, `j`. -/
theorem junction_vertex {j jp : ℕ} (hj : j < 2 * C.m) (hjp : jp < 2 * C.m) (h0 : 0 < C.tourOf j)
    (hpred : C.tourOf jp + 1 = C.tourOf j) :
    sidePt C.walk (C.tourOf j + 6) 0 = C.vertex (sideE C.m j) ∧
      ∀ z, sideLeft C.walk (C.tourOf j + 6) 0 z ↔
        sideLeftOf (C.vertex (sideE C.m jp)) (C.vertex (sideE C.m j))
          (C.vertex (sideE C.m (j + 1))) z := by
  refine ⟨?_, fun z => ?_⟩
  · rw [sidePt_zero, C.sideWalk_vtx_tour _ (C.tourOf_lt hj).le, C.sideTour_tourOf hj]
  · rw [C.sideLeft_tour_inner _ h0 (C.tourOf_lt hj), show C.tourOf j - 1 = C.tourOf jp by omega,
      C.sideTour_tourOf hjp, C.sideTour_tourOf hj, C.sideTour_tourOf_succ hj]

omit C in
theorem sideE_of_le {m j : ℕ} (h : j ≤ m) : sideE m j = j := by simp [sideE, h]

omit C in
theorem sideE_of_gt {m j : ℕ} (h : m < j) : sideE m j = 2 * m - j := by
  simp [sideE, not_le.2 h]

/-- Linking of two consecutive pieces is equality of the regions they face. -/
theorem arcLink_iff_eq (hP : C.P.Simple) (hS : S ⊆ C.chords) {x y : ℕ × Bool × ℝ}
    (hx : x ∈ C.pieces S) (hy : y ∈ C.pieces S) (hnext : C.ArcNext S x y ∨ C.ArcNext S y x)
    {R R' : Set Point} (hR : R ∈ C.regionsOf S) (hR' : R' ∈ C.regionsOf S)
    (hf : C.PieceFaces S x R) (hf' : C.PieceFaces S y R') : C.ArcLink S x y ↔ R = R' := by
  constructor
  · rintro ⟨-, -, -, R₀, hR₀, h1, h2⟩
    rw [C.pieceFaces_unique hP hS hx hR hR₀ hf h1, C.pieceFaces_unique hP hS hy hR' hR₀ hf' h2]
  · rintro rfl
    exact ⟨hx, hy, hnext, R, hR, hf, hf'⟩

/-- **Arc links at an inner chain vertex, left side** (open obligation 1, side `true`).  Let
`k + 2 ≤ m` and `vertex (k+1)` not the top vertex.  The last piece `(k, true, a)` of the left side
of edge `k` (facing `R`) and the first piece `(k+1, true, 0)` of the left side of edge `k + 1`
(facing `R'`) face the same region iff no chord of `S` through `vertex (k+1)` enters the left
sector of the corner `vertex k → vertex (k+1) → vertex (k+2)`. -/
theorem vertex_link_true_iff (hP : C.P.Simple) (hS : S ⊆ C.chords) {k : ℕ} {a : ℝ}
    (hk : k + 2 ≤ C.m) (hT : k + 1 ≠ C.topIdx) (hx : (k, true, a) ∈ C.pieces S)
    (hn : C.nextCut S k a = 1) {R R' : Set Point} (hR : R ∈ C.regionsOf S)
    (hR' : R' ∈ C.regionsOf S) (hf : C.PieceFaces S (k, true, a) R)
    (hf' : C.PieceFaces S (k + 1, true, 0) R') :
    R = R' ↔ ¬ ∃ c ∈ S, C.vertex (k + 1) ∈ c ∧
      ∃ z ∈ c, sideLeftOf (C.vertex k) (C.vertex (k + 1)) (C.vertex (k + 2)) z := by
  have hy : (k + 1, true, (0 : ℝ)) ∈ C.pieces S := ⟨by simp only; omega, Or.inl rfl⟩
  have hj : k + 1 < 2 * C.m := by omega
  have h0 : 0 < C.tourOf (k + 1) :=
    C.tourOf_pos_of_ne_top (by rw [sideE_of_le (by omega)]; exact hT)
  have hpred : C.tourOf k + 1 = C.tourOf (k + 1) := C.tourOf_pred hj (by omega) h0
  have eT : C.pieceTour (k + 1, true, (0 : ℝ)) = C.tourOf (k + 1) := rfl
  have htour : C.pieceTour (k + 1, true, (0 : ℝ)) = C.pieceTour (k, true, a) + 1 := by
    rw [eT, ← hpred]; rfl
  have hhi : C.pieceHi S (k, true, a) = C.pieceLo S (k + 1, true, 0) := by
    simp only [pieceHi, pieceLo, ↓reduceIte, hn, add_zero]
    rw [htour]; push_cast; rfl
  rw [C.junction_iff hP hS hx hy hhi htour hR hR' hf hf', eT]
  obtain ⟨hpt, hleft⟩ := C.junction_vertex hj (by omega) h0 hpred
  simp only [hpt, hleft, sideE_of_le (show k ≤ C.m by omega),
    sideE_of_le (show k + 1 ≤ C.m by omega), sideE_of_le (show k + 1 + 1 ≤ C.m by omega)]

/-- **Arc links at an inner chain vertex, right side** (open obligation 1, side `false`).  The
last piece `(k, false, a)` of the right side of edge `k` (facing `R`) and the first piece
`(k+1, false, 0)` of the right side of edge `k + 1` (facing `R'`) face the same region iff no
chord of `S` through `vertex (k+1)` enters the left sector of the corner
`vertex (k+2) → vertex (k+1) → vertex k` (the right sector of `vertex k → vertex (k+1) →
vertex (k+2)`). -/
theorem vertex_link_false_iff (hP : C.P.Simple) (hS : S ⊆ C.chords) {k : ℕ} {a : ℝ}
    (hk : k + 2 ≤ C.m) (hT : k + 1 ≠ C.topIdx) (hx : (k, false, a) ∈ C.pieces S)
    (hn : C.nextCut S k a = 1) {R R' : Set Point} (hR : R ∈ C.regionsOf S)
    (hR' : R' ∈ C.regionsOf S) (hf : C.PieceFaces S (k, false, a) R)
    (hf' : C.PieceFaces S (k + 1, false, 0) R') :
    R = R' ↔ ¬ ∃ c ∈ S, C.vertex (k + 1) ∈ c ∧
      ∃ z ∈ c, sideLeftOf (C.vertex (k + 2)) (C.vertex (k + 1)) (C.vertex k) z := by
  have hy : (k + 1, false, (0 : ℝ)) ∈ C.pieces S := ⟨by simp only; omega, Or.inl rfl⟩
  have hj : 2 * C.m - 1 - k < 2 * C.m := by omega
  have h0 : 0 < C.tourOf (2 * C.m - 1 - k) :=
    C.tourOf_pos_of_ne_top (by rw [sideE_of_gt (by omega)]; omega)
  have hpred : C.tourOf (2 * C.m - 1 - (k + 1)) + 1 = C.tourOf (2 * C.m - 1 - k) := by
    have := C.tourOf_pred hj (by omega) h0
    rwa [show 2 * C.m - 1 - k - 1 = 2 * C.m - 1 - (k + 1) by omega] at this
  have eT : C.pieceTour (k, false, a) = C.tourOf (2 * C.m - 1 - k) := rfl
  have eT' : C.pieceTour (k + 1, false, (0 : ℝ)) = C.tourOf (2 * C.m - 1 - (k + 1)) := rfl
  have htour : C.pieceTour (k, false, a) = C.pieceTour (k + 1, false, (0 : ℝ)) + 1 := by
    rw [eT, eT', hpred]
  have hhi : C.pieceHi S (k + 1, false, 0) = C.pieceLo S (k, false, a) := by
    simp only [pieceHi, pieceLo, Bool.false_eq_true, ↓reduceIte, hn, sub_zero, sub_self,
      add_zero]
    rw [htour]; push_cast; rfl
  rw [eq_comm, C.junction_iff hP hS hy hx hhi htour hR' hR hf' hf, eT]
  obtain ⟨hpt, hleft⟩ := C.junction_vertex hj (show 2 * C.m - 1 - (k + 1) < 2 * C.m by omega)
    h0 hpred
  simp only [hpt, hleft, sideE_of_gt (show C.m < 2 * C.m - 1 - k by omega),
    sideE_of_gt (show C.m < 2 * C.m - 1 - k + 1 by omega),
    show 2 * C.m - (2 * C.m - 1 - k) = k + 1 by omega,
    show 2 * C.m - (2 * C.m - 1 - k + 1) = k by omega]
  rcases (show 2 * C.m - 1 - (k + 1) = C.m ∨ C.m < 2 * C.m - 1 - (k + 1) by omega) with h | h
  · rw [h, sideE_of_le le_rfl, show C.m = k + 2 by omega]
  · rw [sideE_of_gt h, show 2 * C.m - (2 * C.m - 1 - (k + 1)) = k + 2 by omega]

/-- **Arc links around the last vertex of the chain** (open obligation 1, vertex `m`).  Let
`k + 1 = m` and `vertex m` not the top vertex.  The last pieces `(k, true, a)` (facing `R`) and
`(k, false, a')` (facing `R'`) of the two sides of the last edge face the same region iff no chord
of `S` through `vertex m` enters the (full-turn) left sector of `vertex k → vertex m → vertex k`,
i.e. iff no chord of `S` ends at `vertex m`. -/
theorem vertex_link_last_iff (hP : C.P.Simple) (hS : S ⊆ C.chords) {k : ℕ} {a a' : ℝ}
    (hk : k + 1 = C.m) (hT : k + 1 ≠ C.topIdx) (hx : (k, true, a) ∈ C.pieces S)
    (hx' : (k, false, a') ∈ C.pieces S) (hn : C.nextCut S k a = 1) (hn' : C.nextCut S k a' = 1)
    {R R' : Set Point} (hR : R ∈ C.regionsOf S) (hR' : R' ∈ C.regionsOf S)
    (hf : C.PieceFaces S (k, true, a) R) (hf' : C.PieceFaces S (k, false, a') R') :
    R = R' ↔ ¬ ∃ c ∈ S, C.vertex (k + 1) ∈ c ∧
      ∃ z ∈ c, sideLeftOf (C.vertex k) (C.vertex (k + 1)) (C.vertex k) z := by
  have hj : k + 1 < 2 * C.m := by omega
  have eJ : 2 * C.m - 1 - k = k + 1 := by omega
  have h0 : 0 < C.tourOf (k + 1) :=
    C.tourOf_pos_of_ne_top (by rw [sideE_of_le (by omega)]; exact hT)
  have hpred : C.tourOf k + 1 = C.tourOf (k + 1) := C.tourOf_pred hj (by omega) h0
  have eT : C.pieceTour (k, false, a') = C.tourOf (k + 1) := by
    show C.tourOf (2 * C.m - 1 - k) = _; rw [eJ]
  have htour : C.pieceTour (k, false, a') = C.pieceTour (k, true, a) + 1 := by
    rw [eT, ← hpred]; rfl
  have hhi : C.pieceHi S (k, true, a) = C.pieceLo S (k, false, a') := by
    simp only [pieceHi, pieceLo, Bool.false_eq_true, ↓reduceIte, hn, hn', sub_self, add_zero]
    rw [htour]; push_cast; rfl
  rw [C.junction_iff hP hS hx hx' hhi htour hR hR' hf hf', eT]
  obtain ⟨hpt, hleft⟩ := C.junction_vertex hj (show k < 2 * C.m by omega) h0 hpred
  simp only [hpt, hleft, sideE_of_le (show k ≤ C.m by omega),
    sideE_of_le (show k + 1 ≤ C.m by omega), sideE_of_gt (show C.m < k + 1 + 1 by omega),
    show 2 * C.m - (k + 1 + 1) = k by omega]

/-- **Arc links around the first vertex of the chain** (open obligation 1, vertex `0`).  If
`vertex 0` is not the top vertex, the first pieces `(0, false, 0)` (facing `R`) and
`(0, true, 0)` (facing `R'`) of the two sides of the first edge face the same region iff no chord
of `S` through `vertex 0` enters the (full-turn) left sector of `vertex 1 → vertex 0 → vertex 1`,
i.e. iff no chord of `S` ends at `vertex 0`. -/
theorem vertex_link_first_iff (hP : C.P.Simple) (hS : S ⊆ C.chords) (hT : 0 ≠ C.topIdx)
    {R R' : Set Point} (hR : R ∈ C.regionsOf S) (hR' : R' ∈ C.regionsOf S)
    (hf : C.PieceFaces S (0, false, 0) R) (hf' : C.PieceFaces S (0, true, 0) R') :
    R = R' ↔ ¬ ∃ c ∈ S, C.vertex 0 ∈ c ∧
      ∃ z ∈ c, sideLeftOf (C.vertex 1) (C.vertex 0) (C.vertex 1) z := by
  have hm := C.one_le
  have hx : ((0 : ℕ), false, (0 : ℝ)) ∈ C.pieces S := ⟨by simp only; omega, Or.inl rfl⟩
  have hy : ((0 : ℕ), true, (0 : ℝ)) ∈ C.pieces S := ⟨by simp only; omega, Or.inl rfl⟩
  have hj : 0 < 2 * C.m := by omega
  have h0 : 0 < C.tourOf 0 :=
    C.tourOf_pos_of_ne_top (by rw [sideE_of_le (by omega)]; exact hT)
  have hpred : C.tourOf (2 * C.m - 1) + 1 = C.tourOf 0 := C.tourOf_wrap h0
  have eT : C.pieceTour ((0 : ℕ), false, (0 : ℝ)) = C.tourOf (2 * C.m - 1) := by
    show C.tourOf (2 * C.m - 1 - 0) = _; rw [Nat.sub_zero]
  have eT' : C.pieceTour ((0 : ℕ), true, (0 : ℝ)) = C.tourOf 0 := rfl
  have htour : C.pieceTour ((0 : ℕ), true, (0 : ℝ)) =
      C.pieceTour ((0 : ℕ), false, (0 : ℝ)) + 1 := by
    rw [eT, eT', hpred]
  have hhi : C.pieceHi S (0, false, 0) = C.pieceLo S (0, true, 0) := by
    simp only [pieceHi, pieceLo, Bool.false_eq_true, ↓reduceIte, sub_zero, add_zero]
    rw [htour]; push_cast; rfl
  rw [C.junction_iff hP hS hx hy hhi htour hR hR' hf hf', eT']
  obtain ⟨hpt, hleft⟩ := C.junction_vertex hj (show 2 * C.m - 1 < 2 * C.m by omega) h0 hpred
  have e1 : sideE C.m (2 * C.m - 1) = 1 := by unfold sideE; split_ifs <;> omega
  simp only [hpt, hleft, sideE_of_le (show 0 ≤ C.m by omega), zero_add,
    sideE_of_le (show 1 ≤ C.m by omega), e1]


omit C in
/-- **The left sector of a non-spike corner by orientation tests**: the intersection of the two
open left half-planes at a left turn, their union otherwise (at a straight corner both are the
same half-plane). -/
theorem sideLeftOf_iff_det {a v b x : Point} (hav : a ≠ v) (hbv : b ≠ v)
    (hns : sideNonSpike (b - v) (a - v)) :
    sideLeftOf a v b x ↔ if 0 < det a v b then 0 < det a v x ∧ 0 < det v b x
      else 0 < det a v x ∨ 0 < det v b x := by
  rcases lt_trichotomy (det a v b) 0 with hneg | hzero | hpos
  · rw [ite_eq_right (not_lt.2 hneg.le), sideLeftOf_iff_neg hneg, Geometry.det_swap12 b v x,
      Geometry.det_swap12 v a x]
    constructor
    · rintro (h | h)
      · right; linarith
      · left; linarith
    · rintro (h | h)
      · right; linarith
      · left; linarith
  · rw [ite_eq_right (by rw [hzero]; exact lt_irrefl 0)]
    have hc : sideCross (b - v) (a - v) = 0 := by rw [sideCross_corner]; exact hzero
    have hBB := sideDot_self_pos (sub_ne_zero_of_ne' hbv)
    have hAA := sideDot_self_pos (sub_ne_zero_of_ne' hav)
    have hL := side_lagrange (b - v) (a - v)
    have hd : sideDot (b - v) (a - v) < 0 := by
      rcases lt_trichotomy (sideDot (b - v) (a - v)) 0 with h | h | h
      · exact h
      · rw [hc, h] at hL; nlinarith [mul_pos hBB hAA]
      · exact absurd ⟨hc, h⟩ hns
    rw [sideLeftOf_iff_zero hbv hzero hd, one_mul]
    have D := side_dotCross (b - v) (x - v) (a - v)
    rw [hc, mul_zero, sideCross_out v b x, sideCross_in a v x] at D
    constructor
    · exact Or.inl
    · rintro (h | h)
      · exact h
      · nlinarith [mul_pos h (neg_pos.2 hd)]
  · rw [ite_eq_left hpos, sideLeftOf_iff_pos hpos, one_mul, one_mul]

/-- **Arc links at an inner chain vertex, orientation form** (open obligation 1 in the form of
the earlier statement).  Let `k + 2 ≤ m`, `k + 1 ≠ topIdx`, `u = vertex k`,
`w = vertex (k+1)`, `v = vertex (k+2)`, `σ = boolSgn b`, and let the last piece `(k, b, a)` of the
side `b` of edge `k` face `R` and the first piece `(k+1, b, 0)` of the side `b` of edge `k + 1`
face `R'`.  Then `R = R'` iff no chord of `S` through `w` has a point in the sector
`{p | 0 < σ det u w p ∧ 0 < σ det w v p}` if `0 < σ det u w v`, and
`{p | 0 < σ det u w p ∨ 0 < σ det w v p}` otherwise. -/
theorem vertex_link_iff_det (hP : C.P.Simple) (hS : S ⊆ C.chords) {k : ℕ} {b : Bool} {a : ℝ}
    (hk : k + 2 ≤ C.m) (hT : k + 1 ≠ C.topIdx) (hx : (k, b, a) ∈ C.pieces S)
    (hn : C.nextCut S k a = 1) {R R' : Set Point} (hR : R ∈ C.regionsOf S)
    (hR' : R' ∈ C.regionsOf S) (hf : C.PieceFaces S (k, b, a) R)
    (hf' : C.PieceFaces S (k + 1, b, 0) R') :
    R = R' ↔ ¬ ∃ c ∈ S, C.vertex (k + 1) ∈ c ∧ ∃ p ∈ c,
      if 0 < boolSgn b * det (C.vertex k) (C.vertex (k + 1)) (C.vertex (k + 2)) then
        0 < boolSgn b * det (C.vertex k) (C.vertex (k + 1)) p ∧
          0 < boolSgn b * det (C.vertex (k + 1)) (C.vertex (k + 2)) p
      else 0 < boolSgn b * det (C.vertex k) (C.vertex (k + 1)) p ∨
          0 < boolSgn b * det (C.vertex (k + 1)) (C.vertex (k + 2)) p := by
  have huw : C.vertex k ≠ C.vertex (k + 1) := C.vertex_ne_vertex_succ hP k
  have hwv : C.vertex (k + 1) ≠ C.vertex (k + 2) := C.vertex_ne_vertex_succ hP (k + 1)
  obtain ⟨hns1, hns2⟩ := C.sideChain_nonSpike hP (k := k + 1) (by omega) (by omega)
  simp only [Nat.add_sub_cancel] at hns1 hns2
  cases b with
  | true =>
    rw [C.vertex_link_true_iff hP hS hk hT hx hn hR hR' hf hf']
    simp only [boolSgn, ↓reduceIte, one_mul]
    simp only [sideLeftOf_iff_det huw hwv.symm hns1]
  | false =>
    rw [C.vertex_link_false_iff hP hS hk hT hx hn hR hR' hf hf']
    have key : ∀ p, sideLeftOf (C.vertex (k + 2)) (C.vertex (k + 1)) (C.vertex k) p ↔
        if 0 < -1 * det (C.vertex k) (C.vertex (k + 1)) (C.vertex (k + 2)) then
          0 < -1 * det (C.vertex k) (C.vertex (k + 1)) p ∧
            0 < -1 * det (C.vertex (k + 1)) (C.vertex (k + 2)) p
        else 0 < -1 * det (C.vertex k) (C.vertex (k + 1)) p ∨
            0 < -1 * det (C.vertex (k + 1)) (C.vertex (k + 2)) p := by
      intro p
      rw [sideLeftOf_iff_det hwv.symm huw hns2]
      have e1 : det (C.vertex (k + 2)) (C.vertex (k + 1)) (C.vertex k) =
          -1 * det (C.vertex k) (C.vertex (k + 1)) (C.vertex (k + 2)) := by
        rw [Geometry.det_swap13]; ring
      have e2 : det (C.vertex (k + 2)) (C.vertex (k + 1)) p =
          -1 * det (C.vertex (k + 1)) (C.vertex (k + 2)) p := by
        rw [Geometry.det_swap12]; ring
      have e3 : det (C.vertex (k + 1)) (C.vertex k) p =
          -1 * det (C.vertex k) (C.vertex (k + 1)) p := by
        rw [Geometry.det_swap12]; ring
      rw [e1, e2, e3]
      split_ifs
      · exact and_comm
      · exact or_comm
    simp only [boolSgn, Bool.false_eq_true, ↓reduceIte]
    simp only [key]

end

end Chazelle.Chain
