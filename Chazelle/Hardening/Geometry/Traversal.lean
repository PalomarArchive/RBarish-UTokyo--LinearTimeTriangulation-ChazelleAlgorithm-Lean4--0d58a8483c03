module

public import Chazelle.Jordan.Local
public import Mathlib.Topology.Instances.AddCircle.Real
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# The canonical traversal of a polygon and `Polygon.Simple`

For a polygon `P` with `n` vertices, the **canonical piecewise-linear traversal**
`trav P : ℝ → Point` runs along edge `i` during the parameter interval `[i, i+1]`:

  `trav P (i + t) = (1 - t) • vtx i + t • vtx ((i + 1) % n)`   for `i < n`, `t ∈ [0, 1]`
  (`trav_nat_add_smul`),

and is `n`-periodic (`trav_periodic`).  It is continuous (`continuous_trav`), its image is the
boundary (`range_trav`, `trav_image_Ico`), and it descends to `travCircle P : AddCircle n → Point`.

Main results (no extra hypotheses):

* `simple_iff_injOn` : `P.Simple ↔ 3 ≤ P.n ∧ InjOn (trav P) (Ico 0 n)`;
* `simple_iff_pos_injOn` : the same with `0 < P.n` (an injective traversal with one or two
  vertices is impossible, so `3 ≤ n` is automatic once the list is nonempty);
* `simple_iff_injOn_Icc` : *injective apart from the identified starting and ending point*:
  `P.Simple ↔ 3 ≤ n ∧ ∀ s s' ∈ [0, n], trav s = trav s' → s = s' ∨ {s, s'} = {0, n}`;
* `simple_iff_injective_travCircle` : `P.Simple ↔ 3 ≤ n ∧ Injective (travCircle P)`;
* `simple_homeomorph_boundary` : for a simple polygon `travCircle P` is a homeomorphism
  `AddCircle n ≃ₜ P.boundary`, and `simple_boundary_homeomorph_circle` : `P.boundary` is homeomorphic to
  the unit circle `Circle ⊆ ℂ`.

So the plain equivalence holds: `Polygon.Simple` (pairwise distinct vertices, distinct edges
meeting exactly in common endpoints, `n ≥ 3`) is **exactly** injectivity of the canonical
traversal on one period.  In particular `Simple` imposes no further restriction such as
forbidding straight-angle (collinear) vertices; zero-length edges are excluded by both sides
(a zero-length edge makes `trav` constant on a unit interval).
-/

@[expose] public section

namespace Chazelle

namespace Hardening

open Set Function Geometry Jordan

/-! ### Definition -/

/-- The index `k mod n` of an integer, as a natural number. -/
def travIdx (P : Polygon) (k : ℤ) : ℕ := (k % (P.n : ℤ)).toNat

/-- The canonical piecewise-linear traversal of the boundary of `P`: on `[k, k+1]` (`k : ℤ`) it
runs linearly from vertex `k mod n` to vertex `(k+1) mod n`. -/
noncomputable def trav (P : Polygon) (s : ℝ) : Point :=
  lerp (P.vtx (travIdx P ⌊s⌋)) (P.vtx (travIdx P (⌊s⌋ + 1))) (s - ⌊s⌋)

/-! ### Index arithmetic -/

theorem travIdx_natCast (P : Polygon) (i : ℕ) : travIdx P (i : ℤ) = i % P.n := by
  unfold travIdx
  rw [← Int.natCast_mod]; exact Int.toNat_natCast _

theorem travIdx_add_n (P : Polygon) (k : ℤ) : travIdx P (k + P.n) = travIdx P k := by
  unfold travIdx; rw [Int.add_emod_right]

theorem travIdx_lt (P : Polygon) (hn : 0 < P.n) (k : ℤ) : travIdx P k < P.n := by
  unfold travIdx
  have hn' : (0 : ℤ) < P.n := by exact_mod_cast hn
  have h1 := Int.emod_nonneg k hn'.ne'
  have h2 := Int.emod_lt_of_pos k hn'
  omega

theorem travIdx_succ (P : Polygon) (hn : 0 < P.n) (k : ℤ) :
    travIdx P (k + 1) = (travIdx P k + 1) % P.n := by
  unfold travIdx
  have hn' : (0 : ℤ) < P.n := by exact_mod_cast hn
  have h1 := Int.emod_nonneg k hn'.ne'
  have h3 : (k + 1) % (P.n : ℤ) = ((k % P.n).toNat + 1 : ℕ) % (P.n : ℤ) := by
    rw [Int.natCast_add, Int.toNat_of_nonneg h1, Int.natCast_one, Int.emod_add_emod]
  rw [h3, ← Int.natCast_mod, Int.toNat_natCast]

/-! ### Basic properties -/

/-- On `[k, k+1]` the traversal is the affine parametrisation of the segment from vertex
`k mod n` to vertex `(k+1) mod n`. -/
theorem trav_eq_of_mem_Icc (P : Polygon) (k : ℤ) {s : ℝ} (hs : s ∈ Icc (k : ℝ) (k + 1)) :
    trav P s = lerp (P.vtx (travIdx P k)) (P.vtx (travIdx P (k + 1))) (s - k) := by
  rcases eq_or_lt_of_le hs.2 with h | h
  · have hf : ⌊s⌋ = k + 1 := by rw [h]; exact_mod_cast Int.floor_intCast (k + 1)
    unfold trav
    rw [hf, h]
    push_cast
    rw [sub_self, lerp_zero, add_sub_cancel_left, lerp_one]
  · have hf : ⌊s⌋ = k := Int.floor_eq_iff.2 ⟨hs.1, h⟩
    unfold trav
    rw [hf]

/-- **The defining formula**: for `i : ℕ` and `t ∈ [0, 1]`,
`trav P (i + t)` is the point at parameter `t` on the segment from vertex `i mod n` to vertex
`(i + 1) mod n`. -/
theorem trav_nat_add (P : Polygon) (hn : 0 < P.n) (i : ℕ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    trav P (i + t) = lerp (P.vtx (i % P.n)) (P.vtx ((i + 1) % P.n)) t := by
  have h := trav_eq_of_mem_Icc P (i : ℤ) (s := i + t)
    ⟨by push_cast; linarith [ht.1], by push_cast; linarith [ht.2]⟩
  rw [h, travIdx_succ P hn, travIdx_natCast]
  push_cast
  rw [add_sub_cancel_left, Nat.mod_add_mod]

/-- The defining formula in vector form, for `i < n` and `t ∈ [0, 1]`:
`trav P (i + t) = (1 - t) • vtx i + t • vtx ((i + 1) % n)`. -/
theorem trav_nat_add_smul (P : Polygon) {i : ℕ} (hi : i < P.n) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    trav P (i + t) = (1 - t) • P.vtx i + t • P.vtx ((i + 1) % P.n) := by
  rw [trav_nat_add P (by omega) i ht, Nat.mod_eq_of_lt hi, lerp_eq_smul_add_smul]

/-- The traversal passes through vertex `i` at time `i`. -/
theorem trav_natCast (P : Polygon) {i : ℕ} (hi : i < P.n) : trav P i = P.vtx i := by
  have := trav_nat_add P (by omega) i (t := 0) ⟨le_rfl, zero_le_one⟩
  rw [add_zero, lerp_zero, Nat.mod_eq_of_lt hi] at this
  exact this

/-- The traversal is `n`-periodic. -/
theorem trav_periodic (P : Polygon) : Periodic (trav P) (P.n : ℝ) := by
  intro s
  have hf : ⌊s + (P.n : ℝ)⌋ = ⌊s⌋ + P.n := Int.floor_add_natCast s P.n
  unfold trav
  rw [hf, travIdx_add_n, show ⌊s⌋ + (P.n : ℤ) + 1 = (⌊s⌋ + 1) + P.n by ring, travIdx_add_n]
  congr 1
  push_cast; ring

/-- The traversal is continuous. -/
theorem continuous_trav (P : Polygon) : Continuous (trav P) := by
  have hon : ∀ k : ℤ, ContinuousOn (trav P) (Icc (k : ℝ) (k + 1)) := by
    intro k
    refine ContinuousOn.congr (f := fun s => lerp (P.vtx (travIdx P k)) (P.vtx (travIdx P (k + 1)))
      (s - k)) ?_ (fun s hs => trav_eq_of_mem_Icc P k hs)
    exact ((continuous_lerp _ _).comp (continuous_id.sub continuous_const)).continuousOn
  refine continuous_iff_continuousAt.2 fun x => continuousAt_iff_continuous_left_right.2 ⟨?_, ?_⟩
  · -- from the left: `x ∈ (⌈x⌉ - 1, ⌈x⌉]`
    have h1 : ((⌈x⌉ - 1 : ℤ) : ℝ) < x := by push_cast; linarith [Int.ceil_lt_add_one x]
    have h2 : x ≤ ((⌈x⌉ - 1 : ℤ) : ℝ) + 1 := by push_cast; linarith [Int.le_ceil x]
    exact ((hon (⌈x⌉ - 1)) x ⟨h1.le, h2⟩).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsLE_of_mem ⟨h1, h2⟩)
  · -- from the right: `x ∈ [⌊x⌋, ⌊x⌋ + 1)`
    have h1 : ((⌊x⌋ : ℤ) : ℝ) ≤ x := Int.floor_le x
    have h2 : x < ((⌊x⌋ : ℤ) : ℝ) + 1 := Int.lt_floor_add_one x
    exact ((hon ⌊x⌋) x ⟨h1, h2.le⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ⟨h1, h2⟩)

/-- Every parameter in `[0, n)` is `i + t` with `i < n`, `t ∈ [0, 1)`. -/
theorem exists_nat_add_of_mem_Ico (P : Polygon) {s : ℝ} (hs : s ∈ Ico (0 : ℝ) P.n) :
    ∃ i : ℕ, i < P.n ∧ ∃ t ∈ Ico (0 : ℝ) 1, s = i + t := by
  refine ⟨⌊s⌋₊, ?_, s - ⌊s⌋₊, ⟨?_, ?_⟩, by ring⟩
  · exact (Nat.floor_lt hs.1).2 hs.2
  · linarith [Nat.floor_le hs.1]
  · linarith [Nat.lt_floor_add_one s]

/-- Uniqueness of the decomposition `i + t`. -/
theorem nat_add_inj {i j : ℕ} {t t' : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) (ht' : t' ∈ Ico (0 : ℝ) 1)
    (h : (i : ℝ) + t = j + t') : i = j := by
  have hi : ⌊(i : ℝ) + t⌋₊ = i := by
    rw [Nat.floor_eq_iff (by linarith [ht.1, (Nat.cast_nonneg i : (0 : ℝ) ≤ i)])]
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hj : ⌊(j : ℝ) + t'⌋₊ = j := by
    rw [Nat.floor_eq_iff (by linarith [ht'.1, (Nat.cast_nonneg j : (0 : ℝ) ≤ j)])]
    exact ⟨by linarith [ht'.1], by linarith [ht'.2]⟩
  rw [← hi, ← hj, h]

/-- The image of one period is the boundary. -/
theorem trav_image_Ico (P : Polygon) (hn : 0 < P.n) :
    trav P '' Ico (0 : ℝ) P.n = P.boundary := by
  ext p
  constructor
  · rintro ⟨s, hs, rfl⟩
    obtain ⟨i, hi, t, ht, rfl⟩ := exists_nat_add_of_mem_Ico P hs
    refine ⟨i, hi, ?_⟩
    rw [trav_nat_add P hn i ⟨ht.1, ht.2.le⟩, Nat.mod_eq_of_lt hi]
    exact lerp_mem_segment _ _ ht.1 ht.2.le
  · rintro ⟨i, hi, t, ht0, ht1, rfl⟩
    rcases eq_or_lt_of_le ht1 with rfl | ht1'
    · refine ⟨((i + 1) % P.n : ℕ), ⟨Nat.cast_nonneg _, by exact_mod_cast Nat.mod_lt _ hn⟩, ?_⟩
      rw [trav_natCast P (Nat.mod_lt _ hn)]
      show P.vtx ((i + 1) % P.n) = lerp _ _ 1
      rw [lerp_one]
    · refine ⟨i + t, ⟨by positivity, ?_⟩, ?_⟩
      · have : (i : ℝ) + 1 ≤ P.n := by exact_mod_cast hi
        linarith
      · rw [trav_nat_add P hn i ⟨ht0, ht1⟩, Nat.mod_eq_of_lt hi]; rfl

/-- The range of the traversal is the boundary. -/
theorem range_trav (P : Polygon) (hn : 0 < P.n) : range (trav P) = P.boundary := by
  rw [← trav_image_Ico P hn]
  have hn' : (0 : ℝ) < P.n := by exact_mod_cast hn
  apply Subset.antisymm
  · rintro _ ⟨x, rfl⟩
    obtain ⟨y, hy, hxy⟩ := (trav_periodic P).exists_mem_Ico₀ hn' x
    exact ⟨y, hy, hxy.symm⟩
  · exact image_subset_range _ _

/-! ### `Simple` is injectivity of the traversal -/

/-- `Simple → ` the traversal is injective on one period. -/
theorem injOn_trav_of_simple {P : Polygon} (hP : P.Simple) :
    InjOn (trav P) (Ico (0 : ℝ) P.n) := by
  have hn : 0 < P.n := by have := hP.1; omega
  intro s hs s' hs' heq
  obtain ⟨i, hi, t, ht, rfl⟩ := exists_nat_add_of_mem_Ico P hs
  obtain ⟨j, hj, t', ht', rfl⟩ := exists_nat_add_of_mem_Ico P hs'
  rw [trav_nat_add P hn i ⟨ht.1, ht.2.le⟩, trav_nat_add P hn j ⟨ht'.1, ht'.2.le⟩,
    Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at heq
  by_cases hij : i = j
  · subst hij
    rw [lerp_injective (simple_vtx_succ_ne hP hi) heq]
  · exfalso
    set p := lerp (P.vtx i) (P.vtx ((i + 1) % P.n)) t with hp
    have hpi : p ∈ P.edge i := lerp_mem_segment _ _ ht.1 ht.2.le
    have hpj : p ∈ P.edge j := by rw [heq]; exact lerp_mem_segment _ _ ht'.1 ht'.2.le
    have hpi' : p = P.vtx i := by
      rcases simple_endpoint_of_mem_two hP hi hj hij hpi hpj with h | h
      · exact h
      · exact absurd h (lerp_ne_right (simple_vtx_succ_ne hP hi) ht.2)
    have hpj' : p = P.vtx j := by
      rcases simple_endpoint_of_mem_two hP hj hi (Ne.symm hij) hpj hpi with h | h
      · exact h
      · rw [heq] at h; exact absurd h (lerp_ne_right (simple_vtx_succ_ne hP hj) ht'.2)
    exact hij (simple_vtx_inj hP hi hj (hpi'.symm.trans hpj'))

/-- A point of edge `i` that is not one of its endpoints lies on no other edge, when the
traversal is injective on one period. -/
theorem not_mem_edge_of_injOn {P : Polygon} (hn : 0 < P.n)
    (hinj : InjOn (trav P) (Ico (0 : ℝ) P.n)) {i j : ℕ} (hi : i < P.n) (hj : j < P.n)
    (hij : i ≠ j) {p : Point} (hpi : p ∈ P.edge i) (hp0 : p ≠ P.vtx i)
    (hp1 : p ≠ P.vtx ((i + 1) % P.n)) : p ∉ P.edge j := by
  rintro ⟨t', ht'0, ht'1, hpj⟩
  obtain ⟨t, ht0, ht1, hpi⟩ := hpi
  change p = lerp _ _ t at hpi
  change p = lerp _ _ t' at hpj
  have ht0' : t ≠ 0 := by rintro rfl; rw [lerp_zero] at hpi; exact hp0 hpi
  have ht1' : t ≠ 1 := by rintro rfl; rw [lerp_one] at hpi; exact hp1 hpi
  have ht : t ∈ Ico (0 : ℝ) 1 := ⟨ht0, lt_of_le_of_ne ht1 ht1'⟩
  have hnR : (i : ℝ) + 1 ≤ P.n := by exact_mod_cast hi
  have hs : (i : ℝ) + t ∈ Ico (0 : ℝ) P.n := ⟨by positivity, by linarith [ht.2]⟩
  have htrav : trav P (i + t) = p := by
    rw [trav_nat_add P hn i ⟨ht0, ht1⟩, Nat.mod_eq_of_lt hi, hpi]
  rcases eq_or_lt_of_le ht'1 with rfl | ht'1'
  · -- `p` is the vertex `(j + 1) % n`
    set k := (j + 1) % P.n with hk
    have hkn : k < P.n := Nat.mod_lt _ hn
    have hpk : trav P k = p := by rw [trav_natCast P hkn, hpj, lerp_one]
    have := hinj hs ⟨Nat.cast_nonneg _, by exact_mod_cast hkn⟩ (htrav.trans hpk.symm)
    have h' : (i : ℝ) + t = k + 0 := by rw [add_zero]; exact this
    have := nat_add_inj ht ⟨le_rfl, zero_lt_one⟩ h'
    subst this
    simp at h'
    exact ht0' h'
  · have hnR' : (j : ℝ) + 1 ≤ P.n := by exact_mod_cast hj
    have hs' : (j : ℝ) + t' ∈ Ico (0 : ℝ) P.n := ⟨by positivity, by linarith⟩
    have htrav' : trav P (j + t') = p := by
      rw [trav_nat_add P hn j ⟨ht'0, ht'1'.le⟩, Nat.mod_eq_of_lt hj, hpj]
    exact hij (nat_add_inj ht ⟨ht'0, ht'1'⟩ (hinj hs hs' (htrav.trans htrav'.symm)))

/-- Injectivity on one period (with `n ≥ 3`) implies `Simple`. -/
theorem simple_of_injOn {P : Polygon} (hn : 3 ≤ P.n)
    (hinj : InjOn (trav P) (Ico (0 : ℝ) P.n)) : P.Simple := by
  have hn0 : 0 < P.n := by omega
  refine ⟨hn, ?_, ?_⟩
  · intro i j hi hj h
    have := hinj (x₁ := (i : ℝ)) ⟨Nat.cast_nonneg _, by exact_mod_cast hi⟩
      ⟨Nat.cast_nonneg _, by exact_mod_cast hj⟩ (by rw [trav_natCast P hi, trav_natCast P hj, h])
    exact_mod_cast this
  · intro i j hi hj hij
    apply Subset.antisymm
    · rintro p ⟨hpi, hpj⟩
      have key : ∀ a b, a < P.n → b < P.n → a ≠ b → p ∈ P.edge a → p ∈ P.edge b →
          p = P.vtx a ∨ p = P.vtx ((a + 1) % P.n) := by
        intro a b ha hb hab hpa hpb
        by_contra h
        push Not at h
        exact not_mem_edge_of_injOn hn0 hinj ha hb hab hpa h.1 h.2 hpb
      exact ⟨key i j hi hj hij hpi hpj, key j i hj hi (Ne.symm hij) hpj hpi⟩
    · rintro p ⟨h1, h2⟩
      refine ⟨?_, ?_⟩
      · rcases h1 with rfl | rfl
        · exact Geometry.left_mem_segment _ _
        · exact Geometry.right_mem_segment _ _
      · rcases h2 with rfl | rfl
        · exact Geometry.left_mem_segment _ _
        · exact Geometry.right_mem_segment _ _

/-- **Simplicity as injectivity.** `P.Simple` is exactly: at least three vertices, and the canonical traversal is
injective on one period `[0, n)`. -/
theorem simple_iff_injOn (P : Polygon) :
    P.Simple ↔ 3 ≤ P.n ∧ InjOn (trav P) (Ico (0 : ℝ) P.n) :=
  ⟨fun hP => ⟨hP.1, injOn_trav_of_simple hP⟩, fun h => simple_of_injOn h.1 h.2⟩

/-- With one or two vertices the traversal is never injective on one period. -/
theorem not_injOn_of_n_le_two (P : Polygon) (hn : 0 < P.n) (hn2 : P.n ≤ 2) :
    ¬ InjOn (trav P) (Ico (0 : ℝ) P.n) := by
  intro hinj
  have hhalf : ((0 : ℕ) : ℝ) + 1 / 2 ∈ Ico (0 : ℝ) P.n := by
    refine ⟨by norm_num, ?_⟩
    have : (1 : ℝ) ≤ P.n := by exact_mod_cast hn
    push_cast; linarith
  have h01 : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  rcases (show P.n = 1 ∨ P.n = 2 by omega) with h1 | h2
  · -- `n = 1`: the traversal is constant
    have hz : ((0 : ℕ) : ℝ) + 0 ∈ Ico (0 : ℝ) P.n := ⟨by norm_num, by rw [h1]; norm_num⟩
    have := hinj hhalf hz (by
      rw [trav_nat_add P hn 0 h01, trav_nat_add P hn 0 ⟨le_rfl, zero_le_one⟩, h1]
      simp)
    norm_num at this
  · -- `n = 2`: the two edges are the same segment, traversed in opposite directions
    have h3 : ((1 : ℕ) : ℝ) + 1 / 2 ∈ Ico (0 : ℝ) P.n := ⟨by norm_num, by rw [h2]; norm_num⟩
    have := hinj hhalf h3 (by
      rw [trav_nat_add P hn 0 h01, trav_nat_add P hn 1 h01, h2, lerp_symm]
      norm_num)
    norm_num at this

/-- **Simplicity as injectivity, variant.** `P.Simple` is exactly: a nonempty vertex list whose canonical traversal
is injective on one period (the bound `3 ≤ n` is then automatic). -/
theorem simple_iff_pos_injOn (P : Polygon) :
    P.Simple ↔ 0 < P.n ∧ InjOn (trav P) (Ico (0 : ℝ) P.n) := by
  rw [simple_iff_injOn]
  constructor
  · rintro ⟨h3, h⟩; exact ⟨by omega, h⟩
  · rintro ⟨h0, h⟩
    refine ⟨?_, h⟩
    by_contra h3
    exact not_injOn_of_n_le_two P h0 (by omega) h

/-- **Closed-curve form: injective apart from the identified starting and ending
point.**  `P.Simple` iff `n ≥ 3` and, on the closed parameter interval `[0, n]`, the traversal
identifies two distinct parameters only when they are the endpoints `0` and `n`. -/
theorem simple_iff_injOn_Icc (P : Polygon) :
    P.Simple ↔ 3 ≤ P.n ∧ ∀ s ∈ Icc (0 : ℝ) P.n, ∀ s' ∈ Icc (0 : ℝ) P.n,
      trav P s = trav P s' → s = s' ∨ (s = 0 ∧ s' = P.n) ∨ (s = P.n ∧ s' = 0) := by
  rw [simple_iff_injOn]
  constructor
  · rintro ⟨h3, hinj⟩
    refine ⟨h3, fun s hs s' hs' heq => ?_⟩
    have hn : (0 : ℝ) < P.n := by exact_mod_cast (show 0 < P.n by omega)
    have hper : trav P P.n = trav P 0 := by
      have := trav_periodic P 0; rwa [zero_add] at this
    have h0mem : (0 : ℝ) ∈ Ico (0 : ℝ) P.n := ⟨le_rfl, hn⟩
    rcases eq_or_lt_of_le hs.2 with hsn | hsn <;> rcases eq_or_lt_of_le hs'.2 with hsn' | hsn'
    · exact Or.inl (hsn.trans hsn'.symm)
    · rw [hsn, hper] at heq
      have := hinj h0mem ⟨hs'.1, hsn'⟩ heq
      exact Or.inr (Or.inr ⟨hsn, this.symm⟩)
    · rw [hsn', hper] at heq
      have := hinj ⟨hs.1, hsn⟩ h0mem heq
      exact Or.inr (Or.inl ⟨this, hsn'⟩)
    · exact Or.inl (hinj ⟨hs.1, hsn⟩ ⟨hs'.1, hsn'⟩ heq)
  · rintro ⟨h3, h⟩
    refine ⟨h3, fun s hs s' hs' heq => ?_⟩
    rcases h s ⟨hs.1, hs.2.le⟩ s' ⟨hs'.1, hs'.2.le⟩ heq with h' | ⟨-, h'⟩ | ⟨h', -⟩
    · exact h'
    · exact absurd h' hs'.2.ne
    · exact absurd h' hs.2.ne

/-! ### The traversal on the circle `ℝ / nℤ` -/

/-- The traversal as a map on the circle `AddCircle n = ℝ / nℤ`. -/
noncomputable def travCircle (P : Polygon) : AddCircle (P.n : ℝ) → Point :=
  (trav_periodic P).lift

@[simp] theorem travCircle_coe (P : Polygon) (s : ℝ) : travCircle P (s : AddCircle (P.n : ℝ)) =
    trav P s := rfl

theorem continuous_travCircle (P : Polygon) : Continuous (travCircle P) :=
  (continuous_trav P).quotient_liftOn' _

theorem range_travCircle (P : Polygon) (hn : 0 < P.n) : range (travCircle P) = P.boundary := by
  rw [← range_trav P hn]
  apply Subset.antisymm
  · rintro _ ⟨x, rfl⟩
    induction x using QuotientAddGroup.induction_on with
    | H s => exact ⟨s, rfl⟩
  · rintro _ ⟨s, rfl⟩; exact ⟨s, rfl⟩

/-- Injectivity on the circle is injectivity on one period. -/
theorem injective_travCircle_iff (P : Polygon) (hn : 0 < P.n) :
    Injective (travCircle P) ↔ InjOn (trav P) (Ico (0 : ℝ) P.n) := by
  have hn' : (0 : ℝ) < P.n := by exact_mod_cast hn
  have : Fact ((0 : ℝ) < P.n) := ⟨hn'⟩
  have hIco : Ico (0 : ℝ) (0 + (P.n : ℝ)) = Ico 0 (P.n : ℝ) := by rw [zero_add]
  constructor
  · intro h s hs s' hs' heq
    have := @h s s' heq
    exact (AddCircle.coe_eq_coe_iff_of_mem_Ico (a := 0) (hIco ▸ hs) (hIco ▸ hs')).1 this
  · intro h x y heq
    have hx := (AddCircle.equivIco (P.n : ℝ) 0 x).2
    have hy := (AddCircle.equivIco (P.n : ℝ) 0 y).2
    rw [← AddCircle.coe_equivIco (a := 0) (y := x), ← AddCircle.coe_equivIco (a := 0) (y := y)]
      at heq ⊢
    rw [h (hIco ▸ hx) (hIco ▸ hy) heq]

/-- **Circle form.** `P.Simple` iff `n ≥ 3` and the traversal, viewed as a map on the
circle `ℝ / nℤ`, is injective. -/
theorem simple_iff_injective_travCircle (P : Polygon) :
    P.Simple ↔ 3 ≤ P.n ∧ Injective (travCircle P) := by
  rw [simple_iff_injOn]
  constructor
  · rintro ⟨h3, h⟩; exact ⟨h3, (injective_travCircle_iff P (by omega)).2 h⟩
  · rintro ⟨h3, h⟩; exact ⟨h3, (injective_travCircle_iff P (by omega)).1 h⟩

/-- **Topological form.** For a simple polygon the traversal is a homeomorphism from the
circle `ℝ / nℤ` onto the boundary. -/
theorem simple_homeomorph_boundary {P : Polygon} (hP : P.Simple) :
    ∃ e : AddCircle (P.n : ℝ) ≃ₜ P.boundary, ∀ x, (e x : Point) = travCircle P x := by
  have hn : 0 < P.n := by have := hP.1; omega
  have : Fact ((0 : ℝ) < P.n) := ⟨by exact_mod_cast hn⟩
  have hinj : Injective (travCircle P) := ((simple_iff_injective_travCircle P).1 hP).2
  have hemb := ((continuous_travCircle P).isClosedEmbedding hinj).isEmbedding
  exact ⟨hemb.toHomeomorph.trans (Homeomorph.setCongr (range_travCircle P hn)), fun x => rfl⟩

/-- **Boundary is a circle.** The boundary of a simple polygon is homeomorphic to the unit circle. -/
theorem simple_boundary_homeomorph_circle {P : Polygon} (hP : P.Simple) :
    Nonempty (P.boundary ≃ₜ Circle) := by
  have hn : 0 < P.n := by have := hP.1; omega
  obtain ⟨e, -⟩ := simple_homeomorph_boundary hP
  exact ⟨e.symm.trans (AddCircle.homeomorphCircle (by exact_mod_cast hn.ne'))⟩

end Hardening

end Chazelle
