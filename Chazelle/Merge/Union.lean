module

public import Chazelle.Chain.Chord

/-!
# The union of two adjacent subchains (the setting of Chazelle §3)

Chazelle merges the submaps of two polygonal curves `C₁`, `C₂` "whose union `C` forms a connected
vertex-to-vertex piece of the input" with `C₁ ∩ C₂` a vertex (p. 500).  In the subchain model
(`docs/design-subchain-model.md`) this is a `Junction`: a polygon `P`, a start index `s` and two
lengths `m₁, m₂ ≥ 1` with `m₁ + m₂ + 1 ≤ n`; the three chains are

* `J.left  = (P, s, m₁)`       (Chazelle's `C₁`),
* `J.right = (P, s + m₁, m₂)`  (Chazelle's `C₂`),
* `J.whole = (P, s, m₁ + m₂)`  (Chazelle's `C`),

sharing the vertex `J.shared = left.vertex m₁ = right.vertex 0 = whole.vertex m₁`.  All three
chains have the same box (`radius = coordBound P + 1` depends only on `P`) but in general
different slits.

## Main results

* `whole_set : whole.set = left.set ∪ right.set`; with a simple polygon,
  `left_inter_right : left.set ∩ right.set = {shared}`.
* **The slit is invisible to chords.**  For a point `v` at height `≤ C.top.2` (in particular for
  every chain vertex) the hit set of the horizontal ray from `v` does not see the slit:
  `hitSet_eq_rayHitSet : C.hitSet v σ = rayHitSet C.radius C.set v σ`, where `rayHitSet r A v σ`
  is the slit-free hit set of the obstacle `A` inside the open box of half-side `r`
  (`chordParam_eq_rayHit`).  So chord sets do not depend on which topmost vertex carries the
  slit.
* **Chord truncation** (`whole_chordParam_left`, `whole_chordParam_right`): for a vertex `k` of
  `C₁`,
  `whole.chordParam k σ = min (left.chordParam k σ) (rayHit R right.set (left.vertex k) σ)` —
  the chord of `C` from `v` is the chord of `C₁` from `v` truncated at its first point on `C₂`
  (`whole_chordSet_left`, `whole_chordSet_subset_left`, `whole_chordSet_eq_left`,
  `whole_chordEnd_mem_right`).  Symmetrically for the vertices of `C₂`.
* **Free directions** (`whole_dirFree_left_iff`): a direction is free for `C` at a vertex of
  `C₁` iff it is free for `C₁` and the ray does not start along `C₂`; the second condition is
  automatic except at the shared vertex (`whole_dirFree_left_iff_of_lt`), where it is freeness
  for `C₂` (`whole_dirFree_shared_iff`).
* **The chords of the union** (`whole_chords_eq`): `C.chords` is the set of truncations of the
  `C₁`-chords at `C₂` together with the truncations of the `C₂`-chords at `C₁`, over the
  directions that are free for `C`.
-/

namespace Chazelle.Merge

@[expose] public section

open Set Filter Topology
open Chazelle.Jordan
open Chazelle.Visibility (rayPt rayPt_fst rayPt_snd rayPt_zero continuous_rayPt)

/-! ### Slit-free first hits -/

/-- The parameters `t > 0` at which the horizontal ray from `v` in direction `σ` has left the
open box of half-side `r` or meets the obstacle `A`. -/
def rayHitSet (r : ℝ) (A : Set Point) (v : Point) (σ : ℝ) : Set ℝ :=
  {t : ℝ | 0 < t ∧ (rayPt v σ t ∉ Chain.box r ∨ rayPt v σ t ∈ A)}

/-- The first-hit parameter of the horizontal ray from `v` in direction `σ` against the
obstacle `A` inside the box of half-side `r` (Chazelle's "ray of light shot from `v`"). -/
noncomputable def rayHit (r : ℝ) (A : Set Point) (v : Point) (σ : ℝ) : ℝ :=
  sInf (rayHitSet r A v σ)

/-- The hit set is bounded below by `0`. -/
theorem rayHitSet_bddBelow (r : ℝ) (A : Set Point) (v : Point) (σ : ℝ) :
    BddBelow (rayHitSet r A v σ) :=
  ⟨0, fun _ ht => ht.1.le⟩

/-- A horizontal ray eventually leaves every box. -/
theorem rayHitSet_nonempty (r : ℝ) (A : Set Point) (v : Point) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    (rayHitSet r A v σ).Nonempty := by
  refine ⟨|r| + |v.1| + 1, by positivity, Or.inl ?_⟩
  intro hbox
  have hx := abs_lt.1 hbox.1
  simp only [rayPt_fst] at hx
  have h1 := le_abs_self r
  have h2 := neg_abs_le v.1
  have h3 := le_abs_self v.1
  rcases hσ with rfl | rfl
  · linarith [hx.2]
  · linarith [hx.1]

/-- The first-hit parameter is nonnegative. -/
theorem rayHit_nonneg (r : ℝ) (A : Set Point) (v : Point) (σ : ℝ) : 0 ≤ rayHit r A v σ :=
  Real.sInf_nonneg fun _ ht => ht.1.le

/-- The first hit is at or before every hit. -/
theorem rayHit_le {r : ℝ} {A : Set Point} {v : Point} {σ t : ℝ} (ht : t ∈ rayHitSet r A v σ) :
    rayHit r A v σ ≤ t :=
  csInf_le (rayHitSet_bddBelow r A v σ) ht

/-- The hit set of a union is the union of the hit sets. -/
theorem rayHitSet_union (r : ℝ) (A B : Set Point) (v : Point) (σ : ℝ) :
    rayHitSet r (A ∪ B) v σ = rayHitSet r A v σ ∪ rayHitSet r B v σ := by
  ext t
  simp only [rayHitSet, mem_ofPred_eq, mem_union]
  tauto

/-- **First hit against a union**: the ray hits `A ∪ B` first at the earlier of its first hits
of `A` and of `B`. -/
theorem rayHit_union (r : ℝ) (A B : Set Point) (v : Point) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    rayHit r (A ∪ B) v σ = min (rayHit r A v σ) (rayHit r B v σ) := by
  unfold rayHit
  rw [rayHitSet_union]
  exact csInf_union (rayHitSet_bddBelow r A v σ) (rayHitSet_nonempty r A v hσ)
    (rayHitSet_bddBelow r B v σ) (rayHitSet_nonempty r B v hσ)

/-- A larger obstacle is hit earlier. -/
theorem rayHit_anti {r : ℝ} {A B : Set Point} (hAB : A ⊆ B) (v : Point) {σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) : rayHit r B v σ ≤ rayHit r A v σ :=
  csInf_le_csInf (rayHitSet_bddBelow r B v σ) (rayHitSet_nonempty r A v hσ)
    fun _ ht => ⟨ht.1, ht.2.imp id fun h => hAB h⟩

/-- If the open stretch `(0, t₀)` of the ray is in the box and off `A`, the first hit is at or
after `t₀`. -/
theorem le_rayHit {r : ℝ} {A : Set Point} {v : Point} {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {t₀ : ℝ}
    (h : ∀ t, 0 < t → t < t₀ → rayPt v σ t ∈ Chain.box r ∧ rayPt v σ t ∉ A) :
    t₀ ≤ rayHit r A v σ := by
  refine le_csInf (rayHitSet_nonempty r A v hσ) fun t ht => ?_
  by_contra hlt
  push Not at hlt
  obtain ⟨h1, h2⟩ := h t ht.1 hlt
  rcases ht.2 with h3 | h3
  · exact h3 h1
  · exact h2 h3

/-- **The first hit.**  Every point of the ray strictly before the first hit is in the box and
off `A`; if the first-hit parameter is positive, the first-hit point is outside the box or on
`A` (for closed `A`). -/
theorem rayHit_spec {r : ℝ} {A : Set Point} (hA : IsClosed A) (v : Point) {σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) :
    (∀ t, 0 < t → t < rayHit r A v σ → rayPt v σ t ∈ Chain.box r ∧ rayPt v σ t ∉ A) ∧
      (0 < rayHit r A v σ →
        rayPt v σ (rayHit r A v σ) ∉ Chain.box r ∨ rayPt v σ (rayHit r A v σ) ∈ A) := by
  have hne := rayHitSet_nonempty r A v hσ
  have hbdd := rayHitSet_bddBelow r A v σ
  refine ⟨fun t ht1 ht2 => ?_, fun hpos => ?_⟩
  · by_contra hc
    have hmem : t ∈ rayHitSet r A v σ := by
      refine ⟨ht1, ?_⟩
      by_cases hb : rayPt v σ t ∈ Chain.box r
      · right
        by_contra hA'
        exact hc ⟨hb, hA'⟩
      · exact Or.inl hb
    exact absurd (rayHit_le hmem) (not_le.2 ht2)
  · have hset : rayHitSet r A v σ =
        Ici (rayHit r A v σ) ∩ rayPt v σ ⁻¹' ((Chain.box r)ᶜ ∪ A) := by
      ext t
      constructor
      · intro ht
        exact ⟨rayHit_le ht, ht.2⟩
      · rintro ⟨ht1, ht2⟩
        exact ⟨lt_of_lt_of_le hpos ht1, ht2⟩
    have hclosed : IsClosed (rayHitSet r A v σ) := by
      rw [hset]
      exact isClosed_Ici.inter
        (((Chain.isOpen_box r).isClosed_compl.union hA).preimage (continuous_rayPt v σ))
    exact (hclosed.csInf_mem hne hbdd).2

/-! ### The slit is invisible to horizontal rays below the top -/

/-- At a height `≤ C.top.2`, a point is outside the domain iff it is outside the box or on the
chain: the slit plays no role. -/
theorem not_mem_dom_iff (C : Chain) {p : Point} (hp : p.2 ≤ C.top.2) :
    p ∉ C.dom ↔ p ∉ Chain.box C.radius ∨ p ∈ C.set := by
  rw [C.mem_dom_iff]
  constructor
  · intro h
    by_cases hb : p ∈ Chain.box C.radius
    · right
      by_contra hs
      apply h
      refine ⟨hb, hs, fun hsl => hs ?_⟩
      obtain ⟨h1, h2, -⟩ := C.mem_slit_iff.1 hsl
      have : p = C.top := Prod.ext h1 (le_antisymm hp h2)
      rw [this]
      exact C.top_mem_set
    · exact Or.inl hb
  · rintro (h | h) ⟨h1, h2, -⟩
    · exact h h1
    · exact h2 h

/-- **The slit is invisible.**  For a point `v` at height `≤ C.top.2`, the hit set of the
horizontal ray from `v` (defined with the slit) equals the slit-free hit set of the chain. -/
theorem hitSet_eq_rayHitSet (C : Chain) {v : Point} (hv : v.2 ≤ C.top.2) (σ : ℝ) :
    C.hitSet v σ = rayHitSet C.radius C.set v σ := by
  ext t
  simp only [Chain.hitSet, rayHitSet, mem_ofPred_eq, mem_compl_iff]
  rw [not_mem_dom_iff C (by rw [rayPt_snd]; exact hv)]

/-- The first-hit parameter of a chain ignores the slit below the top. -/
theorem hitParam_eq_rayHit (C : Chain) {v : Point} (hv : v.2 ≤ C.top.2) (σ : ℝ) :
    C.hitParam v σ = rayHit C.radius C.set v σ := by
  unfold Chain.hitParam rayHit
  rw [hitSet_eq_rayHitSet C hv]

/-- **Chord parameters ignore the slit**: the chord of a chain vertex is computed by the
slit-free first hit of the chain inside the box. -/
theorem chordParam_eq_rayHit (C : Chain) {k : ℕ} (hk : k ≤ C.m) (σ : ℝ) :
    C.chordParam k σ = rayHit C.radius C.set (C.vertex k) σ :=
  hitParam_eq_rayHit C (C.vertex_snd_le_top hk) σ

/-- First-hit parameters are nonnegative. -/
theorem hitParam_nonneg (C : Chain) (v : Point) (σ : ℝ) : 0 ≤ C.hitParam v σ :=
  Real.sInf_nonneg fun _ ht => ht.1.le

/-- Chord parameters are nonnegative. -/
theorem chordParam_nonneg (C : Chain) (k : ℕ) (σ : ℝ) : 0 ≤ C.chordParam k σ :=
  hitParam_nonneg C _ σ

/-- A direction at a chain vertex is free iff the initial part of the ray avoids the chain
(the box and the slit are never met near a vertex). -/
theorem dirFree_iff_eventually (C : Chain) {k : ℕ} (hk : k ≤ C.m) {σ : ℝ} (hσ : σ ≠ 0) :
    C.DirFree k σ ↔ ∀ᶠ t in 𝓝[>] (0 : ℝ), rayPt (C.vertex k) σ t ∉ C.set :=
  ⟨fun h => h.mono fun _ ht => C.not_mem_set_of_mem_dom ht,
    C.dirFree_of_eventually_not_mem_set hk hσ⟩

/-- Two vertices of a chain of a simple polygon coincide only if their indices do. -/
theorem vertex_inj (C : Chain) (hP : C.P.Simple) {a b : ℕ} (ha : a ≤ C.m) (hb : b ≤ C.m)
    (h : C.vertex a = C.vertex b) : a = b := by
  have hm := C.m_lt
  have h1 := simple_vtx_inj hP (C.edgeIdx_lt a) (C.edgeIdx_lt b) h
  have h2 : a ≡ b [MOD C.P.n] := Nat.ModEq.add_left_cancel' C.s h1
  unfold Nat.ModEq at h2
  rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h2

/-- Distinct chain edges have distinct indices in the polygon. -/
theorem edgeIdx_inj (C : Chain) {a b : ℕ} (ha : a < C.P.n) (hb : b < C.P.n)
    (h : C.edgeIdx a = C.edgeIdx b) : a = b := by
  have h2 : a ≡ b [MOD C.P.n] := Nat.ModEq.add_left_cancel' C.s h
  unfold Nat.ModEq at h2
  rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h2

/-- A point common to two chain edges `a ≠ b` of a simple polygon is a common vertex. -/
theorem mem_chainEdge_inter (C : Chain) (hP : C.P.Simple) {a b : ℕ} (ha : a < C.P.n)
    (hb : b < C.P.n) (hab : a ≠ b) {p : Point} (hpa : p ∈ C.chainEdge a)
    (hpb : p ∈ C.chainEdge b) :
    (p = C.vertex a ∨ p = C.vertex (a + 1)) ∧ (p = C.vertex b ∨ p = C.vertex (b + 1)) := by
  have hne : C.edgeIdx a ≠ C.edgeIdx b := fun h => hab (edgeIdx_inj C ha hb h)
  have hmem : p ∈ C.P.edge (C.edgeIdx a) ∩ C.P.edge (C.edgeIdx b) := ⟨hpa, hpb⟩
  rw [simple_edge_inter hP (C.edgeIdx_lt a) (C.edgeIdx_lt b) hne] at hmem
  obtain ⟨h1, h2⟩ := hmem
  rw [C.edgeIdx_succ] at h1 h2
  exact ⟨h1, h2⟩

/-! ### Horizontal rays: elementary facts -/

/-- An initial piece of a horizontal segment from `v` is contained in a longer one. -/
theorem segment_rayPt_subset (v : Point) (σ : ℝ) {t t' : ℝ} (ht : 0 ≤ t) (htt' : t ≤ t') :
    Chazelle.segment v (rayPt v σ t) ⊆ Chazelle.segment v (rayPt v σ t') := by
  apply Geometry.segment_subset_of_convex (Geometry.segment_convex _ _)
    (Geometry.left_mem_segment _ _)
  rcases (ht.trans htt').lt_or_eq with hpos | h0
  · refine ⟨t / t', div_nonneg ht hpos.le, (div_le_one hpos).2 htt', ?_⟩
    refine Prod.ext ?_ ?_
    · simp only [rayPt_fst]
      field_simp
      ring
    · simp only [rayPt_snd, sub_self, mul_zero, add_zero]
  · have ht0 : t = 0 := le_antisymm (h0 ▸ htt') ht
    rw [ht0, rayPt_zero]
    exact Geometry.left_mem_segment _ _

/-- The initial part of a ray from a point off a closed set avoids the set. -/
theorem eventually_not_mem_of_not_mem {A : Set Point} (hA : IsClosed A) {v : Point}
    (hv : v ∉ A) (σ : ℝ) : ∀ᶠ t in 𝓝[>] (0 : ℝ), rayPt v σ t ∉ A := by
  have hcont : ContinuousAt (rayPt v σ) 0 := (continuous_rayPt v σ).continuousAt
  have hmem : Aᶜ ∈ 𝓝 (rayPt v σ 0) := by
    rw [rayPt_zero]; exact hA.isOpen_compl.mem_nhds hv
  exact nhdsWithin_le_nhds (hcont.preimage_mem_nhds hmem)

/-! ### Two adjacent subchains -/

/-- Two adjacent subchains `(P, s, m₁)` and `(P, s + m₁, m₂)` of the same polygon, sharing the
vertex `s + m₁`, whose union `(P, s, m₁ + m₂)` still misses an edge of `P`. -/
structure Junction where
  /-- The ambient polygon. -/
  P : Polygon
  /-- The first edge of the left chain (and of the union). -/
  s : ℕ
  /-- The number of edges of the left chain `C₁`. -/
  m₁ : ℕ
  /-- The number of edges of the right chain `C₂`. -/
  m₂ : ℕ
  one_le_m₁ : 1 ≤ m₁
  one_le_m₂ : 1 ≤ m₂
  /-- The union misses at least one edge of `P`. -/
  add_le : m₁ + m₂ + 1 ≤ P.n

namespace Junction

variable (J : Junction)

/-- The left chain `C₁ = (P, s, m₁)`. -/
def left : Chain := ⟨J.P, J.s, J.m₁, J.one_le_m₁, by have := J.add_le; omega⟩

/-- The right chain `C₂ = (P, s + m₁, m₂)`. -/
def right : Chain := ⟨J.P, J.s + J.m₁, J.m₂, J.one_le_m₂, by have := J.add_le; omega⟩

/-- The union `C = (P, s, m₁ + m₂)`. -/
def whole : Chain := ⟨J.P, J.s, J.m₁ + J.m₂, by have := J.one_le_m₁; omega, J.add_le⟩

/-- The junction of two given adjacent chains `C₁ = (P, s, m₁)` and `C₂ = (P, s + m₁, m₂)`. -/
def ofChains (C₁ C₂ : Chain) (hn : C₁.m + C₂.m + 1 ≤ C₁.P.n) : Junction :=
  ⟨C₁.P, C₁.s, C₁.m, C₂.m, C₁.one_le, C₂.one_le, hn⟩

/-- The left chain of `ofChains C₁ C₂` is `C₁`. -/
theorem ofChains_left (C₁ C₂ : Chain) (hn : C₁.m + C₂.m + 1 ≤ C₁.P.n) :
    (ofChains C₁ C₂ hn).left = C₁ := by
  cases C₁; rfl

/-- The right chain of `ofChains C₁ C₂` is `C₂` when `C₂` starts where `C₁` ends. -/
theorem ofChains_right (C₁ C₂ : Chain) (hn : C₁.m + C₂.m + 1 ≤ C₁.P.n) (hP : C₂.P = C₁.P)
    (hs : C₂.s = C₁.s + C₁.m) : (ofChains C₁ C₂ hn).right = C₂ := by
  cases C₂ with
  | mk P₂ s₂ m₂ h₁ h₂ =>
    simp only at hP hs
    subst hP hs
    rfl

@[simp] theorem left_P : J.left.P = J.P := rfl
@[simp] theorem right_P : J.right.P = J.P := rfl
@[simp] theorem whole_P : J.whole.P = J.P := rfl
@[simp] theorem left_m : J.left.m = J.m₁ := rfl
@[simp] theorem right_m : J.right.m = J.m₂ := rfl
@[simp] theorem whole_m : J.whole.m = J.m₁ + J.m₂ := rfl

theorem left_radius : J.left.radius = J.whole.radius := rfl
theorem right_radius : J.right.radius = J.whole.radius := rfl

/-- The shared vertex `C₁ ∩ C₂`. -/
def shared : Point := J.left.vertex J.m₁

/-- The vertices of `C₁` are the first vertices of `C`. -/
theorem whole_vertex (k : ℕ) : J.whole.vertex k = J.left.vertex k := rfl

/-- Vertex `m₁ + j` of `C` is vertex `j` of `C₂`. -/
theorem whole_vertex_add (j : ℕ) : J.whole.vertex (J.m₁ + j) = J.right.vertex j := by
  show J.P.vtx ((J.s + (J.m₁ + j)) % J.P.n) = J.P.vtx ((J.s + J.m₁ + j) % J.P.n)
  rw [Nat.add_assoc]

/-- The first vertex of `C₂` is the shared vertex. -/
theorem right_vertex_zero : J.right.vertex 0 = J.shared := by
  show J.P.vtx ((J.s + J.m₁ + 0) % J.P.n) = J.P.vtx ((J.s + J.m₁) % J.P.n)
  rw [Nat.add_zero]

/-- Vertex `m₁` of `C` is the shared vertex. -/
theorem whole_vertex_m₁ : J.whole.vertex J.m₁ = J.shared := rfl

/-- The edges of `C₁` are the first edges of `C`. -/
theorem whole_chainEdge (k : ℕ) : J.whole.chainEdge k = J.left.chainEdge k := rfl

/-- Edge `m₁ + j` of `C` is edge `j` of `C₂`. -/
theorem whole_chainEdge_add (j : ℕ) : J.whole.chainEdge (J.m₁ + j) = J.right.chainEdge j := by
  show J.P.edge ((J.s + (J.m₁ + j)) % J.P.n) = J.P.edge ((J.s + J.m₁ + j) % J.P.n)
  rw [Nat.add_assoc]

/-- **The union of the two chains.** -/
theorem whole_set : J.whole.set = J.left.set ∪ J.right.set := by
  ext p
  constructor
  · rintro ⟨k, hk, hp⟩
    rw [whole_m] at hk
    by_cases hk1 : k < J.m₁
    · exact Or.inl ⟨k, hk1, hp⟩
    · right
      refine ⟨k - J.m₁, by rw [right_m]; omega, ?_⟩
      have hk' : k = J.m₁ + (k - J.m₁) := by omega
      rw [hk', whole_chainEdge_add] at hp
      exact hp
  · rintro (⟨k, hk, hp⟩ | ⟨j, hj, hp⟩)
    · exact ⟨k, by rw [whole_m]; rw [left_m] at hk; omega, hp⟩
    · refine ⟨J.m₁ + j, by rw [whole_m]; rw [right_m] at hj; omega, ?_⟩
      rw [whole_chainEdge_add]
      exact hp

/-- `C₁ ⊆ C`. -/
theorem left_set_subset : J.left.set ⊆ J.whole.set := by
  rw [whole_set]; exact subset_union_left

/-- `C₂ ⊆ C`. -/
theorem right_set_subset : J.right.set ⊆ J.whole.set := by
  rw [whole_set]; exact subset_union_right

/-- The shared vertex is on `C₁`. -/
theorem shared_mem_left : J.shared ∈ J.left.set := J.left.vertex_mem_set le_rfl

/-- The shared vertex is on `C₂`. -/
theorem shared_mem_right : J.shared ∈ J.right.set := by
  rw [← right_vertex_zero]; exact J.right.vertex_mem_set (Nat.zero_le _)

/-- The top of `C₁` is not above the top of `C`. -/
theorem left_top_le : J.left.top.2 ≤ J.whole.top.2 :=
  J.whole.vertex_snd_le_top (j := J.left.topIdx) (by rw [whole_m]; have := J.left.topIdx_le; rw [left_m] at this; omega)

/-- The top of `C₂` is not above the top of `C`. -/
theorem right_top_le : J.right.top.2 ≤ J.whole.top.2 := by
  have h := J.whole.vertex_snd_le_top (j := J.m₁ + J.right.topIdx)
    (by rw [whole_m]; have := J.right.topIdx_le; rw [right_m] at this; omega)
  rw [whole_vertex_add] at h
  exact h

/-- The top of `C` is the higher of the tops of `C₁` and `C₂`. -/
theorem whole_top_eq : J.whole.top.2 = max J.left.top.2 J.right.top.2 := by
  refine le_antisymm ?_ (max_le J.left_top_le J.right_top_le)
  have hT := J.whole.topIdx_le
  rw [whole_m] at hT
  by_cases h : J.whole.topIdx ≤ J.m₁
  · have : J.whole.top.2 ≤ J.left.top.2 := J.left.vertex_snd_le_top (j := J.whole.topIdx) h
    exact this.trans (le_max_left _ _)
  · have hj : J.whole.topIdx = J.m₁ + (J.whole.topIdx - J.m₁) := by omega
    have : J.whole.top.2 ≤ J.right.top.2 := by
      have h' := J.right.vertex_snd_le_top (j := J.whole.topIdx - J.m₁) (by rw [right_m]; omega)
      rw [← whole_vertex_add, ← hj] at h'
      exact h'
    exact this.trans (le_max_right _ _)

/-- The vertices of `C₁` are not above the top of `C`. -/
theorem left_vertex_snd_le {k : ℕ} (hk : k ≤ J.m₁) : (J.left.vertex k).2 ≤ J.whole.top.2 :=
  (J.left.vertex_snd_le_top hk).trans J.left_top_le

/-- **The two chains meet exactly in the shared vertex** (for a simple polygon). -/
theorem left_inter_right (hP : J.P.Simple) : J.left.set ∩ J.right.set = {J.shared} := by
  apply Subset.antisymm
  · rintro p ⟨⟨k, hk, hpk⟩, ⟨j, hj, hpj⟩⟩
    rw [left_m] at hk
    rw [right_m] at hj
    have hn := J.add_le
    have hpk' : p ∈ J.whole.chainEdge k := hpk
    have hpj' : p ∈ J.whole.chainEdge (J.m₁ + j) := by rw [whole_chainEdge_add]; exact hpj
    have hwP : J.whole.P.Simple := hP
    obtain ⟨h1, h2⟩ := mem_chainEdge_inter J.whole hwP (a := k) (b := J.m₁ + j)
      (by show k < J.P.n; omega) (by show J.m₁ + j < J.P.n; omega) (by omega) hpk' hpj'
    have hinj : ∀ a b, a ≤ J.m₁ + J.m₂ → b ≤ J.m₁ + J.m₂ → J.whole.vertex a = J.whole.vertex b →
        a = b := fun a b ha hb h => vertex_inj J.whole hwP ha hb h
    rw [mem_singleton_iff]
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · have := hinj _ _ (by omega) (by omega) (h1.symm.trans h2); omega
    · have := hinj _ _ (by omega) (by omega) (h1.symm.trans h2); omega
    · have := hinj _ _ (by omega) (by omega) (h1.symm.trans h2)
      rw [h1, show k + 1 = J.m₁ by omega]
      rfl
    · have := hinj _ _ (by omega) (by omega) (h1.symm.trans h2); omega
  · rintro p rfl
    exact ⟨J.shared_mem_left, J.shared_mem_right⟩

/-- A vertex of `C₁` other than the shared one is not on `C₂`. -/
theorem left_vertex_not_mem_right (hP : J.P.Simple) {k : ℕ} (hk : k < J.m₁) :
    J.left.vertex k ∉ J.right.set := by
  intro h
  have hmem : J.left.vertex k ∈ J.left.set ∩ J.right.set :=
    ⟨J.left.vertex_mem_set (by rw [left_m]; omega), h⟩
  rw [J.left_inter_right hP, mem_singleton_iff] at hmem
  have := vertex_inj J.left hP (a := k) (b := J.m₁) (by rw [left_m]; omega) (by rw [left_m]) hmem
  omega

/-- A vertex of `C₂` other than the shared one is not on `C₁`. -/
theorem right_vertex_not_mem_left (hP : J.P.Simple) {j : ℕ} (hj0 : 0 < j) (hj : j ≤ J.m₂) :
    J.right.vertex j ∉ J.left.set := by
  intro h
  have hmem : J.right.vertex j ∈ J.left.set ∩ J.right.set :=
    ⟨h, J.right.vertex_mem_set (by rw [right_m]; omega)⟩
  rw [J.left_inter_right hP, mem_singleton_iff, ← right_vertex_zero] at hmem
  have := vertex_inj J.right hP (a := j) (b := 0) (by rw [right_m]; omega)
    (Nat.zero_le _) hmem
  omega

/-! ### Chord truncation -/

/-- **Chord truncation, left vertices.**  For a vertex `k` of `C₁`, the chord parameter of `C` is
the minimum of that of `C₁` and of the first hit of the ray on `C₂`: the chord of `C` from
`v = left.vertex k` is the chord of `C₁` from `v` truncated at its first point on `C₂`.  No
freeness hypothesis is needed. -/
theorem whole_chordParam_left {k : ℕ} (hk : k ≤ J.m₁) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    J.whole.chordParam k σ =
      min (J.left.chordParam k σ) (rayHit J.whole.radius J.right.set (J.left.vertex k) σ) := by
  rw [chordParam_eq_rayHit J.whole (show k ≤ J.whole.m by rw [whole_m]; omega),
    chordParam_eq_rayHit J.left (show k ≤ J.left.m from hk), whole_set, rayHit_union _ _ _ _ hσ]
  rfl

/-- **Chord truncation, right vertices.**  For a vertex `j` of `C₂` (vertex `m₁ + j` of `C`),
the chord of `C` is the chord of `C₂` truncated at its first point on `C₁`. -/
theorem whole_chordParam_right {j : ℕ} (hj : j ≤ J.m₂) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    J.whole.chordParam (J.m₁ + j) σ =
      min (J.right.chordParam j σ) (rayHit J.whole.radius J.left.set (J.right.vertex j) σ) := by
  rw [chordParam_eq_rayHit J.whole (show J.m₁ + j ≤ J.whole.m by rw [whole_m]; omega),
    chordParam_eq_rayHit J.right (show j ≤ J.right.m from hj), whole_set, rayHit_union _ _ _ _ hσ,
    min_comm, whole_vertex_add]
  rfl

/-- The truncation of the `C₁`-chord of vertex `k` in direction `σ` at `C₂`. -/
noncomputable def truncL (k : ℕ) (σ : ℝ) : Set Point :=
  Chazelle.segment (J.left.vertex k) (rayPt (J.left.vertex k) σ
    (min (J.left.chordParam k σ) (rayHit J.whole.radius J.right.set (J.left.vertex k) σ)))

/-- The truncation of the `C₂`-chord of vertex `j` in direction `σ` at `C₁`. -/
noncomputable def truncR (j : ℕ) (σ : ℝ) : Set Point :=
  Chazelle.segment (J.right.vertex j) (rayPt (J.right.vertex j) σ
    (min (J.right.chordParam j σ) (rayHit J.whole.radius J.left.set (J.right.vertex j) σ)))

/-- The chord of `C` from a vertex of `C₁` is the truncation of the `C₁`-chord. -/
theorem whole_chordSet_left {k : ℕ} (hk : k ≤ J.m₁) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    J.whole.chordSet k σ = J.truncL k σ := by
  unfold Chain.chordSet Chain.chordEnd truncL
  rw [whole_chordParam_left J hk hσ]
  rfl

/-- The chord of `C` from a vertex of `C₂` is the truncation of the `C₂`-chord. -/
theorem whole_chordSet_right {j : ℕ} (hj : j ≤ J.m₂) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    J.whole.chordSet (J.m₁ + j) σ = J.truncR j σ := by
  unfold Chain.chordSet Chain.chordEnd truncR
  rw [whole_chordParam_right J hj hσ, whole_vertex_add]

/-- The chord of `C` from a vertex of `C₁` is contained in the chord of `C₁`. -/
theorem whole_chordSet_subset_left {k : ℕ} (hk : k ≤ J.m₁) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    J.whole.chordSet k σ ⊆ J.left.chordSet k σ := by
  rw [whole_chordSet_left J hk hσ]
  exact segment_rayPt_subset _ _
    (le_min (chordParam_nonneg _ _ _) (rayHit_nonneg _ _ _ _)) (min_le_left _ _)

/-- The chord of `C` from a vertex of `C₂` is contained in the chord of `C₂`. -/
theorem whole_chordSet_subset_right {j : ℕ} (hj : j ≤ J.m₂) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    J.whole.chordSet (J.m₁ + j) σ ⊆ J.right.chordSet j σ := by
  rw [whole_chordSet_right J hj hσ]
  exact segment_rayPt_subset _ _
    (le_min (chordParam_nonneg _ _ _) (rayHit_nonneg _ _ _ _)) (min_le_left _ _)

/-- If the ray does not meet `C₂` before the end of the `C₁`-chord, the chord is unchanged. -/
theorem whole_chordSet_eq_left {k : ℕ} (hk : k ≤ J.m₁) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (h : J.left.chordParam k σ ≤ rayHit J.whole.radius J.right.set (J.left.vertex k) σ) :
    J.whole.chordSet k σ = J.left.chordSet k σ := by
  rw [whole_chordSet_left J hk hσ, truncL, min_eq_left h]
  rfl

/-- If the ray does not meet `C₁` before the end of the `C₂`-chord, the chord is unchanged. -/
theorem whole_chordSet_eq_right {j : ℕ} (hj : j ≤ J.m₂) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (h : J.right.chordParam j σ ≤ rayHit J.whole.radius J.left.set (J.right.vertex j) σ) :
    J.whole.chordSet (J.m₁ + j) σ = J.right.chordSet j σ := by
  rw [whole_chordSet_right J hj hσ, truncR, min_eq_left h]
  rfl

/-! ### Free directions -/

/-- **Free directions at a vertex of `C₁`**: free for `C` iff free for `C₁` and the ray does not
start along `C₂`. -/
theorem whole_dirFree_left_iff {k : ℕ} (hk : k ≤ J.m₁) {σ : ℝ} (hσ : σ ≠ 0) :
    J.whole.DirFree k σ ↔
      J.left.DirFree k σ ∧ ∀ᶠ t in 𝓝[>] (0 : ℝ), rayPt (J.left.vertex k) σ t ∉ J.right.set := by
  rw [dirFree_iff_eventually J.whole (show k ≤ J.whole.m by rw [whole_m]; omega) hσ,
    dirFree_iff_eventually J.left (show k ≤ J.left.m from hk) hσ]
  constructor
  · intro h
    refine ⟨h.mono fun t ht h' => ht ?_, h.mono fun t ht h' => ht ?_⟩
    · rw [whole_set]; exact Or.inl h'
    · rw [whole_set]; exact Or.inr h'
  · rintro ⟨h1, h2⟩
    filter_upwards [h1, h2] with t ht1 ht2 h'
    rw [whole_set] at h'
    exact h'.elim ht1 ht2

/-- **Free directions at a vertex of `C₂`**. -/
theorem whole_dirFree_right_iff {j : ℕ} (hj : j ≤ J.m₂) {σ : ℝ} (hσ : σ ≠ 0) :
    J.whole.DirFree (J.m₁ + j) σ ↔
      J.right.DirFree j σ ∧ ∀ᶠ t in 𝓝[>] (0 : ℝ), rayPt (J.right.vertex j) σ t ∉ J.left.set := by
  rw [dirFree_iff_eventually J.whole (show J.m₁ + j ≤ J.whole.m by rw [whole_m]; omega) hσ,
    dirFree_iff_eventually J.right (show j ≤ J.right.m from hj) hσ, whole_vertex_add]
  constructor
  · intro h
    refine ⟨h.mono fun t ht h' => ht ?_, h.mono fun t ht h' => ht ?_⟩
    · rw [whole_set]; exact Or.inr h'
    · rw [whole_set]; exact Or.inl h'
  · rintro ⟨h1, h2⟩
    filter_upwards [h1, h2] with t ht1 ht2 h'
    rw [whole_set] at h'
    exact h'.elim ht2 ht1

/-- Away from the shared vertex, freeness for `C` is freeness for `C₁`. -/
theorem whole_dirFree_left_iff_of_lt (hP : J.P.Simple) {k : ℕ} (hk : k < J.m₁) {σ : ℝ}
    (hσ : σ ≠ 0) : J.whole.DirFree k σ ↔ J.left.DirFree k σ := by
  rw [J.whole_dirFree_left_iff hk.le hσ]
  exact and_iff_left
    (eventually_not_mem_of_not_mem J.right.isClosed_set (J.left_vertex_not_mem_right hP hk) σ)

/-- Away from the shared vertex, freeness for `C` is freeness for `C₂`. -/
theorem whole_dirFree_right_iff_of_pos (hP : J.P.Simple) {j : ℕ} (hj0 : 0 < j) (hj : j ≤ J.m₂)
    {σ : ℝ} (hσ : σ ≠ 0) : J.whole.DirFree (J.m₁ + j) σ ↔ J.right.DirFree j σ := by
  rw [J.whole_dirFree_right_iff hj hσ]
  exact and_iff_left
    (eventually_not_mem_of_not_mem J.left.isClosed_set (J.right_vertex_not_mem_left hP hj0 hj) σ)

/-- **At the shared vertex**, a direction is free for `C` iff it is free for both chains. -/
theorem whole_dirFree_shared_iff {σ : ℝ} (hσ : σ ≠ 0) :
    J.whole.DirFree J.m₁ σ ↔ J.left.DirFree J.m₁ σ ∧ J.right.DirFree 0 σ := by
  rw [J.whole_dirFree_left_iff le_rfl hσ,
    dirFree_iff_eventually J.right (Nat.zero_le _) hσ, right_vertex_zero]
  rfl

/-- A direction free for `C` at a vertex of `C₁` is free for `C₁`. -/
theorem left_dirFree_of_whole {k : ℕ} (hk : k ≤ J.m₁) {σ : ℝ} (hσ : σ ≠ 0)
    (h : J.whole.DirFree k σ) : J.left.DirFree k σ :=
  ((J.whole_dirFree_left_iff hk hσ).1 h).1

/-- A direction free for `C` at a vertex of `C₂` is free for `C₂`. -/
theorem right_dirFree_of_whole {j : ℕ} (hj : j ≤ J.m₂) {σ : ℝ} (hσ : σ ≠ 0)
    (h : J.whole.DirFree (J.m₁ + j) σ) : J.right.DirFree j σ :=
  ((J.whole_dirFree_right_iff hj hσ).1 h).1

/-- If the chord of `C` from a vertex of `C₁` is strictly shorter than the chord of `C₁`, its far
endpoint is on `C₂`: the truncation happens at the first point of `C₂`. -/
theorem whole_chordEnd_mem_right {k : ℕ} (hk : k ≤ J.m₁) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hfree : J.whole.DirFree k σ)
    (h : rayHit J.whole.radius J.right.set (J.left.vertex k) σ < J.left.chordParam k σ) :
    J.whole.chordEnd k σ ∈ J.right.set := by
  have hσ0 : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  have hkw : k ≤ J.whole.m := by rw [whole_m]; omega
  obtain ⟨hpos, hend, -⟩ := J.whole.chord_spec hkw hσ hfree
  have hlf := J.left_dirFree_of_whole hk hσ0 hfree
  obtain ⟨-, -, hint⟩ := J.left.chord_spec (show k ≤ J.left.m from hk) hσ hlf
  have hT : J.whole.chordParam k σ < J.left.chordParam k σ := by
    rw [J.whole_chordParam_left hk hσ, min_eq_right h.le]; exact h
  have hin := hint _ hpos hT
  have hsnd : (J.whole.chordEnd k σ).2 ≤ J.whole.top.2 := by
    rw [Chain.chordEnd_snd]; exact J.whole.vertex_snd_le_top hkw
  rcases (not_mem_dom_iff J.whole hsnd).1 hend with hb | hs
  · exact absurd (J.left.dom_subset_box hin) hb
  · rw [whole_set] at hs
    rcases hs with hs | hs
    · exact absurd hs (J.left.not_mem_set_of_mem_dom hin)
    · exact hs

/-- If the chord of `C` from a vertex of `C₂` is strictly shorter than the chord of `C₂`, its
far endpoint is on `C₁`. -/
theorem whole_chordEnd_mem_left {j : ℕ} (hj : j ≤ J.m₂) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hfree : J.whole.DirFree (J.m₁ + j) σ)
    (h : rayHit J.whole.radius J.left.set (J.right.vertex j) σ < J.right.chordParam j σ) :
    J.whole.chordEnd (J.m₁ + j) σ ∈ J.left.set := by
  have hσ0 : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  have hkw : J.m₁ + j ≤ J.whole.m := by rw [whole_m]; omega
  obtain ⟨hpos, hend, -⟩ := J.whole.chord_spec hkw hσ hfree
  have hlf := J.right_dirFree_of_whole hj hσ0 hfree
  obtain ⟨-, -, hint⟩ := J.right.chord_spec (show j ≤ J.right.m from hj) hσ hlf
  have hT : J.whole.chordParam (J.m₁ + j) σ < J.right.chordParam j σ := by
    rw [J.whole_chordParam_right hj hσ, min_eq_right h.le]; exact h
  have hin := hint _ hpos hT
  have hsnd : (J.whole.chordEnd (J.m₁ + j) σ).2 ≤ J.whole.top.2 := by
    rw [Chain.chordEnd_snd]; exact J.whole.vertex_snd_le_top hkw
  have heq : J.whole.chordEnd (J.m₁ + j) σ = rayPt (J.right.vertex j) σ
      (J.whole.chordParam (J.m₁ + j) σ) := by
    unfold Chain.chordEnd; rw [whole_vertex_add]
  rcases (not_mem_dom_iff J.whole hsnd).1 hend with hb | hs
  · rw [heq] at hb; exact absurd (J.right.dom_subset_box hin) hb
  · rw [whole_set] at hs
    rcases hs with hs | hs
    · exact hs
    · rw [heq] at hs; exact absurd hs (J.right.not_mem_set_of_mem_dom hin)

/-! ### The chords of the union -/

/-- **The chords of the union are the truncated chords of the two parts.**  The vertex chords of
`C` are exactly the truncations at `C₂` of the chords of `C₁` and the truncations at `C₁` of the
chords of `C₂`, over the directions that are free for `C` (free for the part, and not starting
along the other part — a condition that only matters at the shared vertex). -/
theorem whole_chords_eq :
    J.whole.chords =
      {c | ∃ k σ, k ≤ J.m₁ ∧ (σ = 1 ∨ σ = -1) ∧ J.left.DirFree k σ ∧
          (∀ᶠ t in 𝓝[>] (0 : ℝ), rayPt (J.left.vertex k) σ t ∉ J.right.set) ∧
          c = J.truncL k σ} ∪
      {c | ∃ j σ, j ≤ J.m₂ ∧ (σ = 1 ∨ σ = -1) ∧ J.right.DirFree j σ ∧
          (∀ᶠ t in 𝓝[>] (0 : ℝ), rayPt (J.right.vertex j) σ t ∉ J.left.set) ∧
          c = J.truncR j σ} := by
  ext c
  constructor
  · rintro ⟨k, σ, hk, hσ, hfree, rfl⟩
    have hσ0 : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
    rw [whole_m] at hk
    by_cases hk1 : k ≤ J.m₁
    · left
      obtain ⟨h1, h2⟩ := (J.whole_dirFree_left_iff hk1 hσ0).1 hfree
      exact ⟨k, σ, hk1, hσ, h1, h2, J.whole_chordSet_left hk1 hσ⟩
    · right
      have hk' : k = J.m₁ + (k - J.m₁) := by omega
      rw [hk'] at hfree ⊢
      obtain ⟨h1, h2⟩ := (J.whole_dirFree_right_iff (by omega) hσ0).1 hfree
      exact ⟨k - J.m₁, σ, by omega, hσ, h1, h2, J.whole_chordSet_right (by omega) hσ⟩
  · rintro (⟨k, σ, hk, hσ, h1, h2, rfl⟩ | ⟨j, σ, hj, hσ, h1, h2, rfl⟩)
    · have hσ0 : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
      exact ⟨k, σ, by rw [whole_m]; omega, hσ, (J.whole_dirFree_left_iff hk hσ0).2 ⟨h1, h2⟩,
        (J.whole_chordSet_left hk hσ).symm⟩
    · have hσ0 : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
      exact ⟨J.m₁ + j, σ, by rw [whole_m]; omega, hσ,
        (J.whole_dirFree_right_iff hj hσ0).2 ⟨h1, h2⟩, (J.whole_chordSet_right hj hσ).symm⟩

/-- A chord of `C` from a vertex of `C₁` is the truncation of a chord of `C₁`. -/
theorem truncL_mem_whole_chords {k : ℕ} (hk : k ≤ J.m₁) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (h : J.whole.DirFree k σ) : J.truncL k σ ∈ J.whole.chords :=
  ⟨k, σ, by rw [whole_m]; omega, hσ, h, (J.whole_chordSet_left hk hσ).symm⟩

/-- A chord of `C` from a vertex of `C₂` is the truncation of a chord of `C₂`. -/
theorem truncR_mem_whole_chords {j : ℕ} (hj : j ≤ J.m₂) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (h : J.whole.DirFree (J.m₁ + j) σ) : J.truncR j σ ∈ J.whole.chords :=
  ⟨J.m₁ + j, σ, by rw [whole_m]; omega, hσ, h, (J.whole_chordSet_right hj hσ).symm⟩

end Junction

end

end Chazelle.Merge
