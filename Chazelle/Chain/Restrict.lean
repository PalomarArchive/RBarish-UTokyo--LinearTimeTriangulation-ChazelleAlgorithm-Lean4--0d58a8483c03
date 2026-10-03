module

public import Chazelle.Chain.Submap

/-!
# Reading off the interior visibility map of a closed polygon from a punctured chain

The paper handles a closed polygon by puncturing "a little hole" (p. 497).  Here the hole is a
whole edge: `puncture P hn e₀` is the chain of all edges of `P` except `e₀` (so its missing
edge is `e₀`, `puncture_missingIdx`, and its vertices are all vertices of `P`).

For a vertex `P.vtx i` (`i = C.edgeIdx k`) and a direction `σ` that is *locally interior* for
`P` (`Visibility.DirInterior P i σ`):

* the direction is free for the chain (`dirFree_of_dirInterior`);
* the chain chord starts with the interior chord of `P` (`chordParam_le`,
  `chordSet_subset_chain`);
* the part of the chain chord inside the interior of `P` is exactly the open chord of `P`
  (`chainChord_inter_interior`): beyond the first hit of `P` — which is then a relative
  interior point of the non-horizontal missing edge `e₀` — the ray is *exterior* until it hits
  the chain again (`exterior_after_hit`, by the horizontal parity flip across `e₀`, obtained from
  `Jordan.parity_flip` on the transposed polygon).

**Restriction lemma** (`freeRegion_eq`): the free interior of `P` is the free set of the
submap `interiorChords P hn e₀` of the chain (the chain chords issued in interior directions)
intersected with the interior of `P`; consequently the interior regions of `V(P)` are the
components of that intersection (`regions_eq`).  Chain chords issued in exterior directions
(those "the missing edge would have blocked") are simply discarded.
-/

namespace Chazelle.Chain

@[expose] public section

open Set Filter Topology Metric
open Chazelle.Jordan
open Chazelle.Visibility (rayPt rayPt_fst rayPt_snd rayPt_zero continuous_rayPt hseg
  segment_horizontal_eq_hseg transpose transpose_n transpose_vtx transpose_edge
  mem_transpose_boundary_iff parityH mem_filled_iff_parityH DirInterior)

/-! ### The punctured chain -/

/-- The chain of all edges of `P` except edge `e₀`, starting at `e₀ + 1`. -/
def puncture (P : Polygon) (hn : 3 ≤ P.n) (e₀ : ℕ) : Chain :=
  ⟨P, (e₀ + 1) % P.n, P.n - 1, by omega, by omega⟩

variable {P : Polygon} {hn : 3 ≤ P.n} {e₀ : ℕ}

@[simp] theorem puncture_P : (puncture P hn e₀).P = P := rfl

@[simp] theorem puncture_m : (puncture P hn e₀).m = P.n - 1 := rfl

theorem puncture_edgeIdx (k : ℕ) : (puncture P hn e₀).edgeIdx k = (e₀ + 1 + k) % P.n := by
  show ((e₀ + 1) % P.n + k) % P.n = (e₀ + 1 + k) % P.n
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]

/-- The missing edge of the punctured chain is `e₀`. -/
theorem puncture_missingIdx (he : e₀ < P.n) : (puncture P hn e₀).missingIdx = e₀ := by
  unfold missingIdx
  rw [puncture_edgeIdx, puncture_m, show e₀ + 1 + (P.n - 1) = e₀ + P.n by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt he]

/-- Every vertex of `P` is a vertex of the punctured chain. -/
theorem puncture_exists_index {i : ℕ} (hi : i < P.n) :
    ∃ k, k ≤ (puncture P hn e₀).m ∧ (puncture P hn e₀).edgeIdx k = i := by
  obtain ⟨k, hk, hki⟩ := Existence.exists_rot_index (by omega : 0 < P.n) (e₀ + 1) i hi
  exact ⟨k, by simp only [puncture_m]; omega, by rw [puncture_edgeIdx]; exact hki⟩

/-- Every edge of `P` other than `e₀` is a chain edge. -/
theorem puncture_exists_edge (he : e₀ < P.n) {j : ℕ} (hj : j < P.n) (hje : j ≠ e₀) :
    ∃ k, k < (puncture P hn e₀).m ∧ (puncture P hn e₀).edgeIdx k = j := by
  obtain ⟨k, hk, hkj⟩ := Existence.exists_rot_index (by omega : 0 < P.n) (e₀ + 1) j hj
  refine ⟨k, ?_, by rw [puncture_edgeIdx]; exact hkj⟩
  simp only [puncture_m]
  by_contra h
  have hk' : k = P.n - 1 := by omega
  subst hk'
  apply hje
  rw [← hkj, show e₀ + 1 + (P.n - 1) = e₀ + P.n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt he]

/-- A boundary point of `P` is on the chain or on the edge `e₀`. -/
theorem mem_set_or_mem_edge (he : e₀ < P.n) {p : Point} (hp : p ∈ P.boundary) :
    p ∈ (puncture P hn e₀).set ∨ p ∈ P.edge e₀ := by
  obtain ⟨j, hj, hpj⟩ := hp
  by_cases hje : j = e₀
  · subst hje; exact Or.inr hpj
  · obtain ⟨k, hk, hkj⟩ := puncture_exists_edge (hn := hn) he hj hje
    exact Or.inl ⟨k, hk, by unfold chainEdge; rw [hkj]; exact hpj⟩

/-! ### Interior directions are free -/

/-- An interior point of `P` is in the domain of the punctured chain. -/
theorem interior_subset_dom (hP : P.Simple) :
    P.filled \ P.boundary ⊆ (puncture P hn e₀).dom := by
  intro p hp
  set C := puncture P hn e₀ with hC
  have hbox : p ∈ box C.radius := by
    have := filled_subset_square P hp.1
    exact ⟨lt_of_le_of_lt this.1 C.coordBound_lt_radius, lt_of_le_of_lt this.2 C.coordBound_lt_radius⟩
  rw [mem_dom_iff]
  refine ⟨hbox, fun h => hp.2 (C.set_subset_boundary h), fun hs => ?_⟩
  -- an interior point on the slit would be the top vertex (on the boundary) or above `P`
  obtain ⟨h1, h2, -⟩ := C.mem_slit_iff.1 hs
  rcases h2.lt_or_eq with hlt | heq
  · -- above every vertex: even parity, hence not filled
    have hpar : parity P p = false := by
      rw [parity_eq_false_iff]
      unfold crossSum
      apply Finset.sum_eq_zero
      intro j hj
      have hj' : j < P.n := Finset.mem_range.1 hj
      have hj2 : (j + 1) % P.n < P.n := Nat.mod_lt _ (by omega)
      apply crossInd_of_not_crosses
      obtain ⟨k, hk, hkj⟩ := puncture_exists_index (hn := hn) (e₀ := e₀) hj'
      obtain ⟨k2, hk2, hkj2⟩ := puncture_exists_index (hn := hn) (e₀ := e₀) hj2
      have hv1 : (P.vtx j).2 ≤ C.top.2 := by
        have := C.vertex_snd_le_top hk
        unfold vertex at this; rwa [hkj] at this
      have hv2 : (P.vtx ((j + 1) % P.n)).2 ≤ C.top.2 := by
        have := C.vertex_snd_le_top hk2
        unfold vertex at this; rwa [hkj2] at this
      exact not_crosses_of_below (by linarith) (by linarith)
    have := (mem_filled_iff hP hp.2).1 hp.1
    rw [hpar] at this
    exact Bool.false_ne_true this
  · apply hp.2
    have : p = C.top := Prod.ext h1 heq.symm
    rw [this]
    exact C.set_subset_boundary C.top_mem_set

/-- A locally interior direction of `P` at a vertex is a free direction of the punctured chain. -/
theorem dirFree_of_dirInterior (hP : P.Simple) {k : ℕ} {σ : ℝ}
    (h : DirInterior P ((puncture P hn e₀).edgeIdx k) σ) :
    (puncture P hn e₀).DirFree k σ := by
  unfold DirFree
  have : (puncture P hn e₀).vertex k = P.vtx ((puncture P hn e₀).edgeIdx k) := rfl
  rw [this]
  filter_upwards [h] with t ht
  exact interior_subset_dom (hn := hn) (e₀ := e₀) hP ht

/-! ### The chain chord contains the interior chord -/

/-- The interior chord of `P` ends no later than the chain chord. -/
theorem chordParam_le (hP : P.Simple) {k : ℕ} (hk : k ≤ (puncture P hn e₀).m) {σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) (h : DirInterior P ((puncture P hn e₀).edgeIdx k) σ) :
    Visibility.chordParam P ((puncture P hn e₀).edgeIdx k) σ ≤ (puncture P hn e₀).chordParam k σ := by
  set C := puncture P hn e₀ with hC
  set i := C.edgeIdx k with hi
  have hi' : i < P.n := C.edgeIdx_lt k
  obtain ⟨hpos, hend, hint⟩ := Visibility.chord_spec hP hi' h
  obtain ⟨hposC, hendC, hintC⟩ := C.chord_spec hk hσ (dirFree_of_dirInterior hP h)
  by_contra hlt
  push Not at hlt
  have hv : C.vertex k = P.vtx i := rfl
  have hmem := hint _ hposC hlt
  rw [← hv] at hmem
  -- the chain chord's endpoint is not interior to `P`
  apply hendC
  exact interior_subset_dom (hn := hn) (e₀ := e₀) hP hmem

/-- The interior chord of `P` lies in the chain chord. -/
theorem chordSet_subset_chain (hP : P.Simple) {k : ℕ} (hk : k ≤ (puncture P hn e₀).m) {σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) (h : DirInterior P ((puncture P hn e₀).edgeIdx k) σ) :
    Visibility.chordSet P ((puncture P hn e₀).edgeIdx k) σ ⊆ (puncture P hn e₀).chordSet k σ := by
  set C := puncture P hn e₀ with hC
  have hi' : C.edgeIdx k < P.n := C.edgeIdx_lt k
  have hfree := dirFree_of_dirInterior hP h
  rw [Visibility.chordSet_eq_image hP hi' h, C.chordSet_eq_image hk hσ hfree]
  rintro _ ⟨t, ⟨ht0, ht1⟩, rfl⟩
  exact ⟨t, ⟨ht0, ht1.trans (chordParam_le hP hk hσ h)⟩, rfl⟩

/-! ### Beyond the first hit the ray is exterior -/

/-- A non-horizontal segment meets a horizontal line in at most one point. -/
theorem eq_of_mem_segment_of_snd_eq {u w p q : Point} (huw : u.2 ≠ w.2)
    (hp : p ∈ Chazelle.segment u w) (hq : q ∈ Chazelle.segment u w) (hpq : p.2 = q.2) : p = q := by
  obtain ⟨s, -, -, rfl⟩ := hp
  obtain ⟨s', -, -, rfl⟩ := hq
  simp only at hpq
  have hss : s = s' := by
    have : (s - s') * (w.2 - u.2) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · exact absurd (by linarith : u.2 = w.2) huw
  rw [hss]

/-- **Horizontal parity flip** across a non-horizontal open edge, from the vertical flip on the
transposed polygon. -/
theorem horizontal_flip (hP : P.Simple) {j : ℕ} (hj : j < P.n) {z : Point} (hz : z ∈ P.edge j)
    (hne : (P.vtx j).2 ≠ (P.vtx ((j + 1) % P.n)).2) (hzu : z ≠ P.vtx j)
    (hzv : z ≠ P.vtx ((j + 1) % P.n)) (hother : ∀ l, l < P.n → l ≠ j → z ∉ P.edge l) :
    ∃ ε₀ > (0 : ℝ), ∀ ε, 0 < ε → ε < ε₀ →
      (z.1 + ε, z.2) ∉ P.boundary ∧ (z.1 - ε, z.2) ∉ P.boundary ∧
        ((z.1 + ε, z.2) ∈ P.filled ↔ (z.1 - ε, z.2) ∉ P.filled) := by
  have hj' : j < (transpose P).n := by rw [transpose_n]; exact hj
  have hz' : z.swap ∈ (transpose P).edge j := by rw [transpose_edge]; exact hz
  have hne' : ((transpose P).vtx j).1 ≠ ((transpose P).vtx ((j + 1) % (transpose P).n)).1 := by
    rw [transpose_n, transpose_vtx, transpose_vtx]; exact hne
  have hzu' : z.swap ≠ (transpose P).vtx j := by
    rw [transpose_vtx]; intro h; exact hzu (Prod.swap_injective h)
  have hzv' : z.swap ≠ (transpose P).vtx ((j + 1) % (transpose P).n) := by
    rw [transpose_n, transpose_vtx]; intro h; exact hzv (Prod.swap_injective h)
  have hother' : ∀ l, l < (transpose P).n → l ≠ j → z.swap ∉ (transpose P).edge l := by
    intro l hl hlj hmem
    rw [transpose_n] at hl
    rw [transpose_edge] at hmem
    exact hother l hl hlj hmem
  obtain ⟨ε₀, hε₀, hflip⟩ := parity_flip (transpose P) hj' hz' hne' hzu' hzv' hother'
  refine ⟨ε₀, hε₀, fun ε h1 h2 => ?_⟩
  obtain ⟨hb1, hb2, hpar⟩ := hflip ε h1 h2
  have e1 : ((z.swap.1, z.swap.2 + ε) : Point) = ((z.1 + ε, z.2) : Point).swap := rfl
  have e2 : ((z.swap.1, z.swap.2 - ε) : Point) = ((z.1 - ε, z.2) : Point).swap := rfl
  rw [e1, mem_transpose_boundary_iff, Prod.swap_swap] at hb1
  rw [e2, mem_transpose_boundary_iff, Prod.swap_swap] at hb2
  refine ⟨hb1, hb2, ?_⟩
  rw [mem_filled_iff_parityH hP hb1, mem_filled_iff_parityH hP hb2]
  unfold parityH
  rw [← e1, ← e2]
  revert hpar
  generalize parity (transpose P) (z.swap.1, z.swap.2 + ε) = b1
  generalize parity (transpose P) (z.swap.1, z.swap.2 - ε) = b2
  cases b1 <;> cases b2 <;> simp

/-- The far endpoint of the interior chord, when strictly before the chain hit, is a relative
interior point of the edge `e₀`, which is then not horizontal. -/
theorem chordEnd_open_missing (hP : P.Simple) (he : e₀ < P.n) {k : ℕ}
    (hk : k ≤ (puncture P hn e₀).m) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (h : DirInterior P ((puncture P hn e₀).edgeIdx k) σ)
    (hlt : Visibility.chordParam P ((puncture P hn e₀).edgeIdx k) σ <
      (puncture P hn e₀).chordParam k σ) :
    Visibility.chordEnd P ((puncture P hn e₀).edgeIdx k) σ ∈ P.edge e₀ ∧
      Visibility.chordEnd P ((puncture P hn e₀).edgeIdx k) σ ≠ P.vtx e₀ ∧
      Visibility.chordEnd P ((puncture P hn e₀).edgeIdx k) σ ≠ P.vtx ((e₀ + 1) % P.n) ∧
      (∀ l, l < P.n → l ≠ e₀ → Visibility.chordEnd P ((puncture P hn e₀).edgeIdx k) σ ∉ P.edge l) ∧
      (P.vtx e₀).2 ≠ (P.vtx ((e₀ + 1) % P.n)).2 := by
  set C := puncture P hn e₀ with hC
  set i := C.edgeIdx k with hi
  have hi' : i < P.n := C.edgeIdx_lt k
  set e := Visibility.chordEnd P i σ with he_def
  obtain ⟨hpos, hend, hint⟩ := Visibility.chord_spec hP hi' h
  have hfree := dirFree_of_dirInterior hP h
  obtain ⟨hposC, hendC, hintC⟩ := C.chord_spec hk hσ hfree
  -- `e` is in the domain, hence off the chain
  have heD : e ∈ C.dom := hintC _ hpos hlt
  have heC : e ∉ C.set := C.not_mem_set_of_mem_dom heD
  have he₀ : e ∈ P.edge e₀ := by
    rcases mem_set_or_mem_edge (hn := hn) he hend with h1 | h1
    · exact absurd h1 heC
    · exact h1
  -- vertices of `P` are on the chain
  have hvtx : ∀ j, j < P.n → e ≠ P.vtx j := by
    intro j hj hej
    obtain ⟨k', hk', hk'j⟩ := puncture_exists_index (hn := hn) (e₀ := e₀) hj
    apply heC
    rw [hej, ← hk'j]
    exact C.vertex_mem_set hk'
  have hother : ∀ l, l < P.n → l ≠ e₀ → e ∉ P.edge l := by
    intro l hl hle hel
    obtain ⟨k', hk', hk'l⟩ := puncture_exists_edge (hn := hn) he hl hle
    exact heC ⟨k', hk', by unfold chainEdge; rw [hk'l]; exact hel⟩
  refine ⟨he₀, hvtx e₀ he, hvtx _ (Nat.mod_lt _ (by omega)), hother, ?_⟩
  -- `e₀` is not horizontal: otherwise it would overlap the open interior chord
  intro hhor
  set w₁ := P.vtx e₀ with hw₁
  set w₂ := P.vtx ((e₀ + 1) % P.n) with hw₂
  have hy : e.2 = w₁.2 := by
    obtain ⟨s, -, -, hs⟩ := he₀
    rw [hs]; simp only; rw [← hhor]; ring
  have hv2 : (P.vtx i).2 = w₁.2 := by rw [← hy]; rfl
  have hchord := Visibility.isHChord_chord hP hi' hσ h
  have hedge : P.edge e₀ = hseg w₁.2 (min w₁.1 w₂.1) (max w₁.1 w₂.1) :=
    segment_horizontal_eq_hseg hhor
  -- `e.1` is strictly between the abscissae of `w₁` and `w₂`
  have hebetween : min w₁.1 w₂.1 < e.1 ∧ e.1 < max w₁.1 w₂.1 := by
    have hmem : e ∈ hseg w₁.2 (min w₁.1 w₂.1) (max w₁.1 w₂.1) := hedge ▸ he₀
    obtain ⟨-, h1, h2⟩ := hmem
    refine ⟨lt_of_le_of_ne h1 fun heq => ?_, lt_of_le_of_ne h2 fun heq => ?_⟩
    · rcases le_total w₁.1 w₂.1 with hle | hle
      · rw [min_eq_left hle] at heq
        exact hvtx e₀ he (Prod.ext heq.symm hy)
      · rw [min_eq_right hle] at heq
        exact hvtx _ (Nat.mod_lt _ (by omega)) (Prod.ext heq.symm (hy.trans hhor))
    · rcases le_total w₁.1 w₂.1 with hle | hle
      · rw [max_eq_right hle] at heq
        exact hvtx _ (Nat.mod_lt _ (by omega)) (Prod.ext heq (hy.trans hhor))
      · rw [max_eq_left hle] at heq
        exact hvtx e₀ he (Prod.ext heq hy)
  -- a point of the open interior chord next to `e` lies on `e₀`: contradiction
  set a := min (P.vtx i).1 e.1 with ha
  set b := max (P.vtx i).1 e.1 with hb
  have hab : a < b := hchord.lt
  have hea : e.1 = a ∨ e.1 = b := by
    rcases le_total (P.vtx i).1 e.1 with hle | hle
    · right; rw [hb, max_eq_right hle]
    · left; rw [ha, min_eq_right hle]
  rcases hea with hea | hea
  · -- `e.1 = a`: the point `x` just right of `a` is on the open chord and on `e₀`
    set x := (a + min b (max w₁.1 w₂.1)) / 2 with hx
    have hx1 : a < x := by
      rw [hx]; linarith [lt_min hab (hea ▸ hebetween.2)]
    have hx2 : x < b := by rw [hx]; linarith [min_le_left b (max w₁.1 w₂.1)]
    have hx3 : x < max w₁.1 w₂.1 := by rw [hx]; linarith [min_le_right b (max w₁.1 w₂.1)]
    have hint' := hchord.open_int x hx1 hx2
    apply hint'.2
    rw [hv2]
    refine ⟨e₀, he, ?_⟩
    rw [hedge]
    exact ⟨rfl, by linarith [hebetween.1], hx3.le⟩
  · set x := (max a (min w₁.1 w₂.1) + b) / 2 with hx
    have hx1 : x < b := by
      rw [hx]; linarith [max_lt hab (hea ▸ hebetween.1)]
    have hx2 : a < x := by rw [hx]; linarith [le_max_left a (min w₁.1 w₂.1)]
    have hx3 : min w₁.1 w₂.1 < x := by rw [hx]; linarith [le_max_right a (min w₁.1 w₂.1)]
    have hint' := hchord.open_int x hx2 hx1
    apply hint'.2
    rw [hv2]
    refine ⟨e₀, he, ?_⟩
    rw [hedge]
    exact ⟨rfl, hx3.le, by linarith [hebetween.2]⟩

/-- **Beyond the first hit of `P`, the chain chord is exterior to `P`.** -/
theorem exterior_after_hit (hP : P.Simple) (he : e₀ < P.n) {k : ℕ}
    (hk : k ≤ (puncture P hn e₀).m) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (h : DirInterior P ((puncture P hn e₀).edgeIdx k) σ) {t : ℝ}
    (ht1 : Visibility.chordParam P ((puncture P hn e₀).edgeIdx k) σ < t)
    (ht2 : t < (puncture P hn e₀).chordParam k σ) :
    rayPt ((puncture P hn e₀).vertex k) σ t ∉ P.filled := by
  set C := puncture P hn e₀ with hC
  set i := C.edgeIdx k with hi
  have hi' : i < P.n := C.edgeIdx_lt k
  set tP := Visibility.chordParam P i σ with htP
  set e := Visibility.chordEnd P i σ with he_def
  have hv : C.vertex k = P.vtx i := rfl
  have hlt : tP < C.chordParam k σ := ht1.trans ht2
  obtain ⟨hpos, hend, hint⟩ := Visibility.chord_spec hP hi' h
  have hfree := dirFree_of_dirInterior hP h
  obtain ⟨hposC, hendC, hintC⟩ := C.chord_spec hk hσ hfree
  obtain ⟨he₀, heu, hev, hother, hhor⟩ := chordEnd_open_missing hP he hk hσ h hlt
  -- points of the ray strictly between `tP` and the chain hit are off the boundary of `P`
  have hoff : ∀ s, tP < s → s < C.chordParam k σ → rayPt (C.vertex k) σ s ∉ P.boundary := by
    intro s hs1 hs2 hmem
    have hsD : rayPt (C.vertex k) σ s ∈ C.dom := hintC s (hpos.trans hs1) hs2
    rcases mem_set_or_mem_edge (hn := hn) he hmem with h1 | h1
    · exact C.not_mem_set_of_mem_dom hsD h1
    · -- on `e₀` at the height of the ray: it is `e`, at a different parameter
      have heq : rayPt (C.vertex k) σ s = e :=
        eq_of_mem_segment_of_snd_eq hhor h1 he₀ rfl
      have := congrArg Prod.fst heq
      simp only [rayPt_fst, he_def, Visibility.chordEnd_fst, hv] at this
      have hσ0 : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
      have : s = tP := by
        have h2 : σ * (s - tP) = 0 := by linarith
        rcases mul_eq_zero.1 h2 with h3 | h3
        · exact absurd h3 hσ0
        · linarith
      exact absurd this hs1.ne'
  -- the horizontal flip across `e₀` at `e`
  obtain ⟨ε₀, hε₀, hflip⟩ := horizontal_flip hP he he₀ hhor heu hev hother
  -- choose `ε` small: before `e` the ray is interior, so just after `e` it is exterior
  set ε := min (min ε₀ tP) (C.chordParam k σ - tP) / 2 with hε
  have hε0 : 0 < ε := by
    rw [hε]; exact half_pos (lt_min (lt_min hε₀ hpos) (by linarith))
  have hm1 : min (min ε₀ tP) (C.chordParam k σ - tP) ≤ min ε₀ tP := min_le_left _ _
  have hm2 : min (min ε₀ tP) (C.chordParam k σ - tP) ≤ C.chordParam k σ - tP := min_le_right _ _
  have hm3 : min ε₀ tP ≤ ε₀ := min_le_left _ _
  have hm4 : min ε₀ tP ≤ tP := min_le_right _ _
  have hε1 : ε < ε₀ := by rw [hε]; linarith
  have hε2 : ε < tP := by rw [hε]; linarith
  have hε3 : ε < C.chordParam k σ - tP := by rw [hε]; linarith
  obtain ⟨-, -, hiff⟩ := hflip ε hε0 hε1
  -- the ray point at `tP - σ·ε`-ish: use the sign of `σ`
  have hbefore : rayPt (C.vertex k) σ (tP - ε) ∈ P.filled := by
    rw [hv]; exact (hint _ (by linarith) (by linarith)).1
  have hafter : rayPt (C.vertex k) σ (tP + ε) ∉ P.filled := by
    have hbeq : rayPt (C.vertex k) σ (tP - ε) = if σ = 1 then ((e.1 - ε, e.2) : Point)
        else (e.1 + ε, e.2) := by
      rcases hσ with rfl | rfl
      · rw [ite_eq_left rfl]
        simp only [rayPt, he_def, Visibility.chordEnd_fst, Visibility.chordEnd_snd, hv, one_mul]
        ext
        · simp; ring
        · simp
      · rw [ite_eq_right (by norm_num)]
        simp only [rayPt, he_def, Visibility.chordEnd_fst, Visibility.chordEnd_snd, hv, neg_one_mul]
        ext
        · simp; ring
        · simp
    have haeq : rayPt (C.vertex k) σ (tP + ε) = if σ = 1 then ((e.1 + ε, e.2) : Point)
        else (e.1 - ε, e.2) := by
      rcases hσ with rfl | rfl
      · rw [ite_eq_left rfl]
        simp only [rayPt, he_def, Visibility.chordEnd_fst, Visibility.chordEnd_snd, hv, one_mul]
        ext
        · simp; ring
        · simp
      · rw [ite_eq_right (by norm_num)]
        simp only [rayPt, he_def, Visibility.chordEnd_fst, Visibility.chordEnd_snd, hv, neg_one_mul]
        ext
        · simp; ring
        · simp
    rw [haeq]
    rw [hbeq] at hbefore
    rcases hσ with rfl | rfl
    · rw [ite_eq_left rfl] at hbefore ⊢
      exact fun hf => (hiff.1 hf) hbefore
    · rw [ite_eq_right (by norm_num)] at hbefore ⊢
      exact fun hf => (hiff.1 hbefore) hf
  -- parity is constant on the stretch `(tP, chordParam C)` of the ray
  have hI : IsPreconnected (rayPt (C.vertex k) σ '' Ioo tP (C.chordParam k σ)) :=
    isPreconnected_Ioo.image _ (continuous_rayPt _ σ).continuousOn
  have hsub : rayPt (C.vertex k) σ '' Ioo tP (C.chordParam k σ) ⊆ P.boundaryᶜ := by
    rintro _ ⟨s, hs, rfl⟩; exact hoff s hs.1 hs.2
  have hpar := parity_eq_of_isPreconnected P hI hsub
    (mem_image_of_mem _ (⟨by linarith, by linarith⟩ : tP + ε ∈ Ioo tP (C.chordParam k σ)))
    (mem_image_of_mem _ (⟨ht1, ht2⟩ : t ∈ Ioo tP (C.chordParam k σ)))
  intro hf
  apply hafter
  rw [mem_filled_iff hP (hoff _ (by linarith) (by linarith)), hpar,
    ← mem_filled_iff hP (hoff _ ht1 ht2)]
  exact hf

/-- **The part of the chain chord inside the interior of `P` is the open interior chord.** -/
theorem chainChord_inter_interior (hP : P.Simple) (he : e₀ < P.n) {k : ℕ}
    (hk : k ≤ (puncture P hn e₀).m) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (h : DirInterior P ((puncture P hn e₀).edgeIdx k) σ) :
    (puncture P hn e₀).chordSet k σ ∩ (P.filled \ P.boundary) =
      Visibility.openChordSet P ((puncture P hn e₀).edgeIdx k) σ := by
  set C := puncture P hn e₀ with hC
  set i := C.edgeIdx k with hi
  have hi' : i < P.n := C.edgeIdx_lt k
  have hv : C.vertex k = P.vtx i := rfl
  obtain ⟨hpos, hend, hint⟩ := Visibility.chord_spec hP hi' h
  have hfree := dirFree_of_dirInterior hP h
  have hle := chordParam_le (hn := hn) hP hk hσ h
  ext p
  constructor
  · rintro ⟨hp, hpint⟩
    rw [C.chordSet_eq_image hk hσ hfree] at hp
    obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := hp
    refine ⟨t, ⟨?_, ?_⟩, by rw [hv]⟩
    · rcases ht0.lt_or_eq with h0 | h0
      · exact h0
      · exfalso
        rw [← h0, rayPt_zero, hv] at hpint
        exact hpint.2 (Existence.vtx_mem_boundary P hi')
    · by_contra hge
      push Not at hge
      rcases hge.lt_or_eq with hlt | heq
      · have htC : t ≠ C.chordParam k σ := by
          intro h1
          rw [h1] at hpint
          exact C.chordEnd_not_mem_dom hk hσ hfree
            (interior_subset_dom (hn := hn) (e₀ := e₀) hP hpint)
        exact exterior_after_hit hP he hk hσ h hlt (lt_of_le_of_ne ht1 htC) hpint.1
      · rw [← heq, hv] at hpint
        exact hpint.2 hend
  · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
    refine ⟨?_, by rw [← hv]; exact hint t ht0 ht1⟩
    rw [C.chordSet_eq_image hk hσ hfree]
    exact ⟨t, ⟨ht0.le, ht1.le.trans hle⟩, by rw [hv]⟩

/-! ### The restriction lemma -/

/-- The chain chords issued in the locally interior directions of `P`. -/
def interiorChords (P : Polygon) (hn : 3 ≤ P.n) (e₀ : ℕ) : Set (Set Point) :=
  {c | ∃ k σ, k ≤ (puncture P hn e₀).m ∧ (σ = 1 ∨ σ = -1) ∧
    DirInterior P ((puncture P hn e₀).edgeIdx k) σ ∧ c = (puncture P hn e₀).chordSet k σ}

theorem interiorChords_subset_chords (hP : P.Simple) :
    interiorChords P hn e₀ ⊆ (puncture P hn e₀).chords := by
  rintro c ⟨k, σ, hk, hσ, h, rfl⟩
  exact ⟨k, σ, hk, hσ, dirFree_of_dirInterior hP h, rfl⟩

/-- **Restriction lemma.**  The free interior of the closed polygon `P` (its interior minus all
its vertex chords) is the free set of the submap `interiorChords` of the punctured chain,
intersected with the interior of `P`. -/
theorem freeRegion_eq (hP : P.Simple) (he : e₀ < P.n) :
    Visibility.freeRegion P =
      (puncture P hn e₀).freeOf (interiorChords P hn e₀) ∩ (P.filled \ P.boundary) := by
  set C := puncture P hn e₀ with hC
  ext p
  simp only [Visibility.freeRegion, Visibility.chordUnion, freeOf, Set.mem_sdiff, mem_inter_iff,
    mem_sUnion, not_exists, not_and]
  constructor
  · rintro ⟨hpint, hpc⟩
    refine ⟨⟨interior_subset_dom (hn := hn) (e₀ := e₀) hP hpint, ?_⟩, hpint⟩
    rintro c ⟨k, σ, hk, hσ, h, rfl⟩ hpc'
    have hmem : p ∈ C.chordSet k σ ∩ (P.filled \ P.boundary) := ⟨hpc', hpint⟩
    rw [chainChord_inter_interior hP he hk hσ h] at hmem
    have hi' : C.edgeIdx k < P.n := C.edgeIdx_lt k
    refine hpc (Visibility.chordSet P (C.edgeIdx k) σ) ⟨C.edgeIdx k, σ, hi', hσ, h, rfl⟩ ?_
    rw [Visibility.chordSet_eq_openChordSet_union hP hi' h]
    exact Or.inl hmem
  · rintro ⟨⟨-, hpc⟩, hpint⟩
    refine ⟨hpint, ?_⟩
    rintro c ⟨i, σ, hi, hσ, h, rfl⟩ hpc'
    obtain ⟨k, hk, hki⟩ := puncture_exists_index (hn := hn) (e₀ := e₀) hi
    have h' : DirInterior P (C.edgeIdx k) σ := by rw [hki]; exact h
    refine hpc (C.chordSet k σ) ⟨k, σ, hk, hσ, h', rfl⟩ ?_
    have := chordSet_subset_chain (hn := hn) hP hk hσ h'
    rw [hki] at this
    exact this hpc'

/-- **The interior regions of `V(P)` are the components of the restricted chain map.** -/
theorem regions_eq (hP : P.Simple) (he : e₀ < P.n) :
    Visibility.regions P =
      {U | ∃ z ∈ (puncture P hn e₀).freeOf (interiorChords P hn e₀) ∩ (P.filled \ P.boundary),
        U = connectedComponentIn
          ((puncture P hn e₀).freeOf (interiorChords P hn e₀) ∩ (P.filled \ P.boundary)) z} := by
  unfold Visibility.regions
  rw [freeRegion_eq (hn := hn) hP he]

end

end Chazelle.Chain
