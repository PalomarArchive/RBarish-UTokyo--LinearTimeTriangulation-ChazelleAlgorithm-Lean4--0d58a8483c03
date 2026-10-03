module

public import Chazelle.Mountain.Orientation

/-!
# Integer winding numbers of closed polygonal walks

For a point `z` and a directed edge from `u` to `v` the **signed crossing** `windInd z u v : ℤ`
refines the crossing bit `crossInd` of `Chazelle.Jordan.Parity`: it is `0` when the edge does not
cross the upward vertical ray from `z` (`crosses`, half-open rule), `-1` when it crosses it from
left to right (`u.1 < v.1`) and `+1` when it crosses it from right to left.  The **winding
number** of a closed walk (any vertex list, not necessarily simple) is
`windSum P z = ∑ i < n, windInd z (vtx i) (vtx (i+1))`.

Sign convention: this is the usual winding number, positive for counterclockwise walks; crossing
an edge from its right side to its left side (`det u v x > 0` is the left side) increases the
winding number by `1`.

Main results (for an arbitrary vertex list `P`):

* `windSum_cast`: `windSum` reduced mod 2 is `crossSum`;
* `windInd_swap`: reversing an edge negates its signed crossing — so a strand traversed once in
  each direction contributes nothing;
* `windInd_eventually`, `windSum_eventually_eq`: off the walk the winding number is locally
  constant (the signed endpoint contributions `windAbove` telescope);
* `continuousOn_windSum`, `windSum_eq_of_isPreconnected`: constancy on preconnected sets off the
  walk;
* `windSum_eq_zero_of_far`, `windSum_eq_zero_of_far_below`: far away the winding number is `0`;
* `windSum_jump`: **jump across edges** — if every edge through `z` is non-vertical with `z` in
  its relative interior, then for small `ε > 0`,
  `windSum (z.1, z.2 + ε) = windSum (z.1, z.2 - ε) + ∑_{edges j ∋ z} windDir j`, where
  `windDir u v = 1` for a left-to-right edge and `-1` otherwise.  In particular crossing a single
  strand from right to left adds `1`, and a doubled strand (traversed once each way) does not
  change the winding number;
* closed-walk calculus: `windPath` (signed crossing sum of an open path), `windPath_glue`,
  `windPath_reverse` (reversal negates), `windSum_eq_windPath`, `windSum_rotate`,
  `windSum_split` (cutting a closed walk along a segment `[a, b]` into two closed walks
  `a, Q, b` and `b, P, a`: the winding numbers add up);
* **simple polygons** (`windSum_eq_orient`, `windSum_eq_zero_of_not_mem_filled`): for a simple
  polygon the winding number is `orient P` (`±1`, `Chazelle.Mountain.orient`) on the interior
  and `0` outside the filled region.
-/

namespace Chazelle.Jordan

@[expose] public section

open Set Filter Topology Metric
open Chazelle.Geometry (lerp lerp_fst lerp_snd det_lerp det_lerp_self lerp_mem_segment point_ext
  point_ext_iff)

/-! ### Definitions -/

/-- The signed crossing of the upward vertical ray from `z` by the directed edge `u → v`:
`-1` if the edge crosses it from left to right, `1` from right to left, `0` if it does not
cross it (`crosses`, half-open rule). -/
noncomputable def windInd (z u v : Point) : ℤ :=
  if crosses z u v then (if u.1 < v.1 then -1 else 1) else 0

/-- The winding number of the closed walk through the vertices of `P` around `z`. -/
noncomputable def windSum (P : Polygon) (z : Point) : ℤ :=
  ∑ i ∈ Finset.range P.n, windInd z (P.vtx i) (P.vtx ((i + 1) % P.n))

/-- Integer indicator that `w` has the abscissa of `z` and lies strictly above `z`. -/
noncomputable def windAbove (z w : Point) : ℤ := if w.1 = z.1 ∧ z.2 < w.2 then 1 else 0

/-- The horizontal direction sign of the edge `u → v`: `1` if `u.1 < v.1`, else `-1`. -/
noncomputable def windDir (u v : Point) : ℤ := if u.1 < v.1 then 1 else -1

/-! ### Basic lemmas -/

theorem windInd_of_not_crosses {z u v : Point} (h : ¬ crosses z u v) : windInd z u v = 0 :=
  ite_eq_right h

theorem windInd_of_crosses {z u v : Point} (h : crosses z u v) :
    windInd z u v = -windDir u v := by
  unfold windInd windDir
  rw [ite_eq_left h]
  split_ifs <;> norm_num

/-- Reversing an edge negates its signed crossing. -/
theorem windInd_swap (z u v : Point) : windInd z v u = -windInd z u v := by
  by_cases h : crosses z u v
  · have h' : crosses z v u := crosses_comm.1 h
    rw [windInd_of_crosses h, windInd_of_crosses h']
    unfold windDir
    rcases lt_trichotomy u.1 v.1 with huv | huv | huv
    · rw [ite_eq_left huv, ite_eq_right (not_lt.2 huv.le)]; try norm_num
    · exact absurd h (not_crosses_of_eq huv)
    · rw [ite_eq_right (not_lt.2 huv.le), ite_eq_left huv]; try norm_num
  · rw [windInd_of_not_crosses h, windInd_of_not_crosses (fun h' => h (crosses_comm.1 h'))]
    simp

theorem windInd_add_swap (z u v : Point) : windInd z u v + windInd z v u = 0 := by
  rw [windInd_swap]; ring

theorem windInd_self (z u : Point) : windInd z u u = 0 :=
  windInd_of_not_crosses (not_crosses_of_eq rfl)

/-- Reduced mod 2, the signed crossing is the crossing bit. -/
theorem windInd_cast (z u v : Point) : ((windInd z u v : ℤ) : ZMod 2) = crossInd z u v := by
  unfold windInd crossInd
  split_ifs <;> rfl

/-- **Reduced mod 2, the winding number is the crossing sum.** -/
theorem windSum_cast (P : Polygon) (z : Point) : ((windSum P z : ℤ) : ZMod 2) = crossSum P z := by
  unfold windSum crossSum
  push_cast
  exact Finset.sum_congr rfl fun i _ => windInd_cast _ _ _

theorem windAbove_cast (z w : Point) : ((windAbove z w : ℤ) : ZMod 2) = aboveInd z w := by
  unfold windAbove aboveInd
  split_ifs <;> rfl

theorem windAbove_of_ne {z w : Point} (h : w.1 ≠ z.1) : windAbove z w = 0 := by
  simp [windAbove, h]

theorem windDir_swap {u v : Point} (h : u.1 ≠ v.1) : windDir v u = -windDir u v := by
  unfold windDir
  rcases lt_or_gt_of_ne h with h | h
  · rw [ite_eq_left h, ite_eq_right (not_lt.2 h.le)]
  · rw [ite_eq_right (not_lt.2 h.le), ite_eq_left h]; norm_num

/-- The parity of the winding number decides the crossing parity. -/
theorem parity_eq_true_iff_odd {P : Polygon} {z : Point} :
    parity P z = true ↔ Odd (windSum P z) := by
  rw [parity_eq_true_iff, ← windSum_cast, ZMod.intCast_eq_one_iff_odd]

/-! ### Local behaviour of one edge -/

theorem windInd_eq_neg_ite_of_lt {u v : Point} (huv : u.1 < v.1) (y : Point) :
    windInd y u v = -(if crosses y u v then 1 else 0) := by
  unfold windInd
  split_ifs <;> simp_all

/-- Local behaviour of the signed crossing of a left-to-right edge near a point off it. -/
theorem windInd_eventually_of_lt {z u v : Point} (huv : u.1 < v.1) (hz : z ∉ segment u v) :
    ∀ᶠ z' in 𝓝 z, windInd z' u v =
      windInd z u v + if z'.1 < z.1 then windAbove z u - windAbove z v else 0 := by
  filter_upwards [crossInd_eventually_of_lt huv hz] with z' hz'
  rw [windInd_eq_neg_ite_of_lt huv, windInd_eq_neg_ite_of_lt huv]
  unfold crossInd at hz'
  by_cases hlt : z'.1 < z.1
  · rw [ite_eq_left hlt] at hz' ⊢
    unfold aboveInd at hz'
    unfold windAbove
    by_cases hAu : u.1 = z.1 ∧ z.2 < u.2
    · have hAv : ¬ (v.1 = z.1 ∧ z.2 < v.2) := fun h => by linarith [h.1, hAu.1]
      have hcz : crosses z u v := by
        rw [crosses_iff_of_lt huv]
        refine ⟨hAu.1.le, by linarith [hAu.1], ?_⟩
        have e : z.1 - u.1 = 0 := by linarith [hAu.1]
        rw [e, mul_zero]
        exact mul_neg_of_neg_of_pos (by linarith [hAu.2]) (by linarith)
      rw [ite_eq_left hAu, ite_eq_right hAv, ite_eq_left hcz] at hz' ⊢
      by_cases hc' : crosses z' u v
      · rw [ite_eq_left hc'] at hz'; exact absurd hz' (by decide)
      · rw [ite_eq_right hc']; norm_num
    · by_cases hAv : v.1 = z.1 ∧ z.2 < v.2
      · have hcz : ¬ crosses z u v := by
          rw [crosses_iff_of_lt huv]
          rintro ⟨-, h2, -⟩
          linarith [hAv.1]
        rw [ite_eq_right hAu, ite_eq_left hAv, ite_eq_right hcz] at hz' ⊢
        by_cases hc' : crosses z' u v
        · rw [ite_eq_left hc']; norm_num
        · rw [ite_eq_right hc'] at hz'; exact absurd hz' (by decide)
      · rw [ite_eq_right hAu, ite_eq_right hAv] at hz' ⊢
        by_cases hc' : crosses z' u v <;> by_cases hcz : crosses z u v
        · rw [ite_eq_left hc', ite_eq_left hcz]; norm_num
        · rw [ite_eq_left hc', ite_eq_right hcz] at hz'; exact absurd hz' (by decide)
        · rw [ite_eq_right hc', ite_eq_left hcz] at hz'; exact absurd hz' (by decide)
        · rw [ite_eq_right hc', ite_eq_right hcz]; norm_num
  · rw [ite_eq_right hlt] at hz' ⊢
    by_cases hc' : crosses z' u v <;> by_cases hcz : crosses z u v
    · rw [ite_eq_left hc', ite_eq_left hcz]; norm_num
    · rw [ite_eq_left hc', ite_eq_right hcz] at hz'; exact absurd hz' (by decide)
    · rw [ite_eq_right hc', ite_eq_left hcz] at hz'; exact absurd hz' (by decide)
    · rw [ite_eq_right hc', ite_eq_right hcz]; norm_num

/-- For a vertical edge and a point off it, the two signed endpoint contributions agree. -/
theorem windAbove_eq_of_eq {z u v : Point} (huv : u.1 = v.1) (hz : z ∉ segment u v) :
    windAbove z u = windAbove z v := by
  have h := aboveInd_add_aboveInd_of_eq huv hz
  unfold aboveInd at h
  unfold windAbove
  split_ifs at h ⊢ <;> first | rfl | exact absurd h (by decide)

/-- **Local behaviour of one edge.**  For `z` off the edge `u → v`, the signed crossing at a
nearby point `z'` is the signed crossing at `z`, plus, when `z'` is strictly to the left of `z`,
`windAbove z u - windAbove z v`. -/
theorem windInd_eventually {z u v : Point} (hz : z ∉ segment u v) :
    ∀ᶠ z' in 𝓝 z, windInd z' u v =
      windInd z u v + if z'.1 < z.1 then windAbove z u - windAbove z v else 0 := by
  rcases lt_trichotomy u.1 v.1 with h | h | h
  · exact windInd_eventually_of_lt h hz
  · filter_upwards with z'
    rw [windInd_of_not_crosses (not_crosses_of_eq h), windInd_of_not_crosses (not_crosses_of_eq h),
      windAbove_eq_of_eq h hz]
    simp
  · have hz' : z ∉ segment v u := segment_comm u v ▸ hz
    filter_upwards [windInd_eventually_of_lt h hz'] with z' hz'
    rw [windInd_swap z' v u, hz', windInd_swap z u v]
    split_ifs <;> ring

/-! ### Local constancy -/

/-- The signed endpoint contributions telescope around the closed walk. -/
theorem sum_windAbove_edges (P : Polygon) (z : Point) :
    ∑ i ∈ Finset.range P.n, (windAbove z (P.vtx i) - windAbove z (P.vtx ((i + 1) % P.n))) = 0 := by
  rw [Finset.sum_sub_distrib, sum_range_succ_mod (fun i => windAbove z (P.vtx i)) P.n, sub_self]

/-- **Local constancy of the winding number** off the walk. -/
theorem windSum_eventually_eq (P : Polygon) {z : Point} (hz : z ∉ P.boundary) :
    ∀ᶠ z' in 𝓝 z, windSum P z' = windSum P z := by
  have h : ∀ i ∈ Finset.range P.n, ∀ᶠ z' in 𝓝 z,
      windInd z' (P.vtx i) (P.vtx ((i + 1) % P.n)) =
        windInd z (P.vtx i) (P.vtx ((i + 1) % P.n)) +
          if z'.1 < z.1 then windAbove z (P.vtx i) - windAbove z (P.vtx ((i + 1) % P.n))
            else 0 :=
    fun i hi => windInd_eventually fun hmem => hz ⟨i, Finset.mem_range.1 hi, hmem⟩
  rw [← Filter.eventually_all_finset] at h
  filter_upwards [h] with z' hz'
  unfold windSum
  rw [Finset.sum_congr rfl hz', Finset.sum_add_distrib]
  by_cases hlt : z'.1 < z.1
  · simp only [ite_eq_left hlt]
    rw [sum_windAbove_edges, add_zero]
  · simp only [ite_eq_right hlt, Finset.sum_const_zero, add_zero]

/-- The winding number is continuous (into the discrete space `ℤ`) off the walk. -/
theorem continuousOn_windSum (P : Polygon) : ContinuousOn (windSum P) P.boundaryᶜ := by
  rw [(isOpen_boundary_compl P).continuousOn_iff]
  intro z hz
  exact continuousAt_const.congr_of_eventuallyEq (windSum_eventually_eq P hz)

/-- **Constancy on connected sets**: the winding number is constant on every preconnected set
avoiding the walk. -/
theorem windSum_eq_of_isPreconnected (P : Polygon) {S : Set Point} (hS : IsPreconnected S)
    (hSb : S ⊆ P.boundaryᶜ) {x y : Point} (hx : x ∈ S) (hy : y ∈ S) :
    windSum P x = windSum P y :=
  hS.constant ((continuousOn_windSum P).mono hSb) hx hy

/-- The winding number is constant on the connected component (off the walk) of a point. -/
theorem windSum_eq_of_mem_connectedComponentIn (P : Polygon) {z w : Point}
    (h : w ∈ connectedComponentIn P.boundaryᶜ z) : windSum P w = windSum P z := by
  have hz : z ∈ P.boundaryᶜ := by
    by_contra hz
    rw [connectedComponentIn_eq_empty hz] at h
    exact h
  exact windSum_eq_of_isPreconnected P isPreconnected_connectedComponentIn
    (connectedComponentIn_subset _ _) h (mem_connectedComponentIn hz)

/-! ### Far away -/

/-- **Far away**: a point to the right of, to the left of, or above every vertex has winding
number `0`. -/
theorem windSum_eq_zero_of_far (P : Polygon) {z : Point}
    (hz : coordBound P < z.1 ∨ z.1 < -coordBound P ∨ coordBound P < z.2) :
    windSum P z = 0 := by
  unfold windSum
  apply Finset.sum_eq_zero
  intro i hi
  have hi' : i < P.n := Finset.mem_range.1 hi
  have hi2 : (i + 1) % P.n < P.n := Nat.mod_lt _ (by omega)
  apply windInd_of_not_crosses
  rcases hz with h | h | h
  · exact not_crosses_of_le ((abs_le.1 (abs_fst_vtx_le_coordBound P hi')).2.trans h.le)
      ((abs_le.1 (abs_fst_vtx_le_coordBound P hi2)).2.trans h.le)
  · exact not_crosses_of_lt (h.trans_le (abs_le.1 (abs_fst_vtx_le_coordBound P hi')).1)
      (h.trans_le (abs_le.1 (abs_fst_vtx_le_coordBound P hi2)).1)
  · exact not_crosses_of_below ((abs_le.1 (abs_snd_vtx_le_coordBound P hi')).2.trans_lt h)
      ((abs_le.1 (abs_snd_vtx_le_coordBound P hi2)).2.trans_lt h)

/-- Integer indicator that `w` has abscissa `≤ z.1`. -/
noncomputable def windLe (z w : Point) : ℤ := if w.1 ≤ z.1 then 1 else 0

/-- Below both endpoints, the signed crossing is the signed straddle `windLe v - windLe u`. -/
theorem windInd_eq_of_below {z u v : Point} (hu : z.2 < u.2) (hv : z.2 < v.2) :
    windInd z u v = windLe z v - windLe z u := by
  have e := crosses_iff_straddles_of_below (z := z) hu hv
  unfold windInd windLe
  by_cases h1 : u.1 ≤ z.1 <;> by_cases h2 : v.1 ≤ z.1
  · have : ¬ crosses z u v := fun h => by rcases e.1 h with ⟨-, h⟩ | ⟨-, h⟩ <;> linarith
    rw [ite_eq_right this, ite_eq_left h1, ite_eq_left h2]; norm_num
  · have hs : crosses z u v := e.2 (Or.inl ⟨h1, not_le.1 h2⟩)
    rw [ite_eq_left hs, ite_eq_left (show u.1 < v.1 by linarith [not_le.1 h2]), ite_eq_left h1, ite_eq_right h2]
    norm_num
  · have hs : crosses z u v := e.2 (Or.inr ⟨h2, not_le.1 h1⟩)
    rw [ite_eq_left hs, ite_eq_right (show ¬ u.1 < v.1 by linarith [not_le.1 h1]), ite_eq_right h1, ite_eq_left h2]
    norm_num
  · have : ¬ crosses z u v := fun h => by
      rcases e.1 h with ⟨h, -⟩ | ⟨h, -⟩
      · exact h1 h
      · exact h2 h
    rw [ite_eq_right this, ite_eq_right h1, ite_eq_right h2]; norm_num

/-- **Far below**: a point below every vertex has winding number `0` (the signed straddles
telescope). -/
theorem windSum_eq_zero_of_far_below (P : Polygon) {z : Point} (hz : z.2 < -coordBound P) :
    windSum P z = 0 := by
  have hb : ∀ i, i < P.n → z.2 < (P.vtx i).2 := fun i hi =>
    hz.trans_le (abs_le.1 (abs_snd_vtx_le_coordBound P hi)).1
  unfold windSum
  have : ∀ i ∈ Finset.range P.n, windInd z (P.vtx i) (P.vtx ((i + 1) % P.n)) =
      windLe z (P.vtx ((i + 1) % P.n)) - windLe z (P.vtx i) := by
    intro i hi
    have hi' := Finset.mem_range.1 hi
    exact windInd_eq_of_below (hb i hi') (hb _ (Nat.mod_lt _ (by omega)))
  rw [Finset.sum_congr rfl this, Finset.sum_sub_distrib,
    sum_range_succ_mod (fun i => windLe z (P.vtx i)) P.n, sub_self]

/-- **Far away in any direction** the winding number is `0`. -/
theorem windSum_eq_zero_of_far_any (P : Polygon) {z : Point}
    (hz : coordBound P < z.1 ∨ z.1 < -coordBound P ∨ coordBound P < z.2 ∨
      z.2 < -coordBound P) : windSum P z = 0 := by
  rcases hz with h | h | h | h
  · exact windSum_eq_zero_of_far P (Or.inl h)
  · exact windSum_eq_zero_of_far P (Or.inr (Or.inl h))
  · exact windSum_eq_zero_of_far P (Or.inr (Or.inr h))
  · exact windSum_eq_zero_of_far_below P h

/-! ### Jump across edges -/

/-- Crossing a non-vertical edge vertically at a point of its relative interior: for every
`ε > 0` the point above is off the edge and does not cross, the point below is off the edge and
crosses. -/
theorem crosses_below_not_above {z u v : Point} (huv : u.1 ≠ v.1) (hz : z ∈ segment u v)
    (hzu : z ≠ u) (hzv : z ≠ v) {ε : ℝ} (hε : 0 < ε) :
    (z.1, z.2 + ε) ∉ segment u v ∧ (z.1, z.2 - ε) ∉ segment u v ∧
      ¬ crosses (z.1, z.2 + ε) u v ∧ crosses (z.1, z.2 - ε) u v := by
  suffices key : ∀ u v : Point, u.1 < v.1 → z ∈ segment u v → z ≠ u → z ≠ v →
      (z.1, z.2 + ε) ∉ segment u v ∧ (z.1, z.2 - ε) ∉ segment u v ∧
        ¬ crosses (z.1, z.2 + ε) u v ∧ crosses (z.1, z.2 - ε) u v by
    rcases lt_or_gt_of_ne huv with h | h
    · exact key u v h hz hzu hzv
    · obtain ⟨h1, h2, h3, h4⟩ := key v u h (segment_comm u v ▸ hz) hzv hzu
      rw [segment_comm] at h1 h2
      exact ⟨h1, h2, fun h' => h3 (crosses_comm.1 h'), crosses_comm.1 h4⟩
  intro u v huv hz hzu hzv
  rw [mem_segment_iff_of_lt huv] at hz
  obtain ⟨h0, h1, hl⟩ := hz
  have hd : 0 < v.1 - u.1 := sub_pos.2 huv
  have h1' : z.1 < v.1 := by
    rcases h1.lt_or_eq with h | h
    · exact h
    · exfalso; apply hzv
      have : z.2 = v.2 := by
        have : (z.2 - v.2) * (v.1 - u.1) = 0 := by
          rw [h] at hl; nlinarith [hl]
        rcases mul_eq_zero.1 this with h' | h'
        · linarith
        · linarith
      exact Prod.ext h this
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [mem_segment_iff_of_lt huv]
    rintro ⟨-, -, h⟩
    simp only at h
    nlinarith [mul_pos hε hd]
  · rw [mem_segment_iff_of_lt huv]
    rintro ⟨-, -, h⟩
    simp only at h
    nlinarith [mul_pos hε hd]
  · rw [crosses_iff_of_lt huv]
    rintro ⟨-, -, h⟩
    simp only at h
    nlinarith [mul_pos hε hd]
  · rw [crosses_iff_of_lt huv]
    refine ⟨h0, h1', ?_⟩
    simp only
    nlinarith [mul_pos hε hd]

/-- **Jump of one edge**: at a point of the relative interior of a non-vertical edge, the signed
crossing just above minus the one just below is the direction sign `windDir u v`. -/
theorem windInd_flip_edge {z u v : Point} (huv : u.1 ≠ v.1) (hz : z ∈ segment u v)
    (hzu : z ≠ u) (hzv : z ≠ v) {ε : ℝ} (hε : 0 < ε) :
    (z.1, z.2 + ε) ∉ segment u v ∧ (z.1, z.2 - ε) ∉ segment u v ∧
      windInd (z.1, z.2 + ε) u v = windInd (z.1, z.2 - ε) u v + windDir u v := by
  obtain ⟨h1, h2, h3, h4⟩ := crosses_below_not_above huv hz hzu hzv hε
  refine ⟨h1, h2, ?_⟩
  rw [windInd_of_not_crosses h3, windInd_of_crosses h4]
  ring

open Classical in
/-- **Jump across edges.**  If every edge of `P` through `z` is non-vertical and has `z` in its
relative interior, then for all small `ε > 0` the points `(z.1, z.2 ± ε)` are off the walk and
the winding number just above is the winding number just below plus the sum of the direction
signs of the edges through `z`.  (A single strand from `u` to `v` contributes `windDir u v`,
i.e. `+1` when the upper side is its left side; a doubled strand contributes `0`.) -/
theorem windSum_jump (P : Polygon) {z : Point}
    (hJ : ∀ j, j < P.n → z ∈ P.edge j →
      (P.vtx j).1 ≠ (P.vtx ((j + 1) % P.n)).1 ∧ z ≠ P.vtx j ∧ z ≠ P.vtx ((j + 1) % P.n)) :
    ∃ ε₀ > (0 : ℝ), ∀ ε, 0 < ε → ε < ε₀ →
      (z.1, z.2 + ε) ∉ P.boundary ∧ (z.1, z.2 - ε) ∉ P.boundary ∧
        windSum P (z.1, z.2 + ε) = windSum P (z.1, z.2 - ε) +
          ∑ j ∈ (Finset.range P.n).filter (fun j => z ∈ P.edge j),
            windDir (P.vtx j) (P.vtx ((j + 1) % P.n)) := by
  have hup : Tendsto (fun ε : ℝ => ((z.1, z.2 + ε) : Point)) (𝓝[>] 0) (𝓝 z) :=
    ((by fun_prop : Continuous fun ε : ℝ => ((z.1, z.2 + ε) : Point)).tendsto' 0 z
      (by simp)).mono_left nhdsWithin_le_nhds
  have hdn : Tendsto (fun ε : ℝ => ((z.1, z.2 - ε) : Point)) (𝓝[>] 0) (𝓝 z) :=
    ((by fun_prop : Continuous fun ε : ℝ => ((z.1, z.2 - ε) : Point)).tendsto' 0 z
      (by simp)).mono_left nhdsWithin_le_nhds
  have hj : ∀ j ∈ (Finset.range P.n).filter (fun j => z ∉ P.edge j), ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ((z.1, z.2 + ε) : Point) ∉ P.edge j ∧ ((z.1, z.2 - ε) : Point) ∉ P.edge j ∧
        windInd (z.1, z.2 + ε) (P.vtx j) (P.vtx ((j + 1) % P.n)) =
          windInd (z.1, z.2 - ε) (P.vtx j) (P.vtx ((j + 1) % P.n)) := by
    intro j hj
    rw [Finset.mem_filter] at hj
    have hzj := hj.2
    have hopen : (P.edge j)ᶜ ∈ 𝓝 z := (isClosed_edge P j).isOpen_compl.mem_nhds hzj
    filter_upwards [hup.eventually hopen, hdn.eventually hopen,
      hup.eventually (windInd_eventually hzj), hdn.eventually (windInd_eventually hzj)]
      with ε h1 h2 h3 h4
    refine ⟨h1, h2, ?_⟩
    rw [h3, h4]
  rw [← Filter.eventually_all_finset] at hj
  have hall : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (z.1, z.2 + ε) ∉ P.boundary ∧ (z.1, z.2 - ε) ∉ P.boundary ∧
        windSum P (z.1, z.2 + ε) = windSum P (z.1, z.2 - ε) +
          ∑ j ∈ (Finset.range P.n).filter (fun j => z ∈ P.edge j),
            windDir (P.vtx j) (P.vtx ((j + 1) % P.n)) := by
    filter_upwards [hj, self_mem_nhdsWithin] with ε hε hε0
    have hε0' : 0 < ε := hε0
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨j, hjn, hjm⟩
      by_cases hzj : z ∈ P.edge j
      · obtain ⟨a1, a2, a3⟩ := hJ j hjn hzj
        exact (windInd_flip_edge a1 hzj a2 a3 hε0').1 hjm
      · exact (hε j (Finset.mem_filter.2 ⟨Finset.mem_range.2 hjn, hzj⟩)).1 hjm
    · rintro ⟨j, hjn, hjm⟩
      by_cases hzj : z ∈ P.edge j
      · obtain ⟨a1, a2, a3⟩ := hJ j hjn hzj
        exact (windInd_flip_edge a1 hzj a2 a3 hε0').2.1 hjm
      · exact (hε j (Finset.mem_filter.2 ⟨Finset.mem_range.2 hjn, hzj⟩)).2.1 hjm
    · unfold windSum
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.range P.n) (fun j => z ∈ P.edge j),
        ← Finset.sum_filter_add_sum_filter_not (Finset.range P.n) (fun j => z ∈ P.edge j)
          (fun j => windInd (z.1, z.2 - ε) (P.vtx j) (P.vtx ((j + 1) % P.n)))]
      have e1 : ∑ j ∈ (Finset.range P.n).filter (fun j => z ∈ P.edge j),
            windInd (z.1, z.2 + ε) (P.vtx j) (P.vtx ((j + 1) % P.n)) =
          ∑ j ∈ (Finset.range P.n).filter (fun j => z ∈ P.edge j),
            (windInd (z.1, z.2 - ε) (P.vtx j) (P.vtx ((j + 1) % P.n)) +
              windDir (P.vtx j) (P.vtx ((j + 1) % P.n))) := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [Finset.mem_filter, Finset.mem_range] at hj
        obtain ⟨a1, a2, a3⟩ := hJ j hj.1 hj.2
        exact (windInd_flip_edge a1 hj.2 a2 a3 hε0').2.2
      have e2 : ∑ j ∈ (Finset.range P.n).filter (fun j => ¬ z ∈ P.edge j),
            windInd (z.1, z.2 + ε) (P.vtx j) (P.vtx ((j + 1) % P.n)) =
          ∑ j ∈ (Finset.range P.n).filter (fun j => ¬ z ∈ P.edge j),
            windInd (z.1, z.2 - ε) (P.vtx j) (P.vtx ((j + 1) % P.n)) :=
        Finset.sum_congr rfl fun j hj => (hε j hj).2.2
      rw [e1, e2, Finset.sum_add_distrib]
      ring
  obtain ⟨ε₀, hε₀, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hall
  exact ⟨ε₀, mem_Ioi.1 hε₀, fun ε h1 h2 => hsub ⟨h1, h2⟩⟩

/-- **Jump across a single strand.**  Let `z` be a point of edge `i` of `P`, not an endpoint of
it, with edge `i` non-vertical and `z` on no other edge.  Then for all small `ε > 0` the points
`(z.1, z.2 ± ε)` are off the walk and
`windSum (z.1, z.2 + ε) = windSum (z.1, z.2 - ε) + windDir (vtx i) (vtx (i+1))`. -/
theorem windSum_jump_single (P : Polygon) {i : ℕ} (hi : i < P.n) {z : Point} (hz : z ∈ P.edge i)
    (hne : (P.vtx i).1 ≠ (P.vtx ((i + 1) % P.n)).1)
    (hzu : z ≠ P.vtx i) (hzv : z ≠ P.vtx ((i + 1) % P.n))
    (hother : ∀ j, j < P.n → j ≠ i → z ∉ P.edge j) :
    ∃ ε₀ > (0 : ℝ), ∀ ε, 0 < ε → ε < ε₀ →
      (z.1, z.2 + ε) ∉ P.boundary ∧ (z.1, z.2 - ε) ∉ P.boundary ∧
        windSum P (z.1, z.2 + ε) =
          windSum P (z.1, z.2 - ε) + windDir (P.vtx i) (P.vtx ((i + 1) % P.n)) := by
  classical
  have hJ : ∀ j, j < P.n → z ∈ P.edge j →
      (P.vtx j).1 ≠ (P.vtx ((j + 1) % P.n)).1 ∧ z ≠ P.vtx j ∧ z ≠ P.vtx ((j + 1) % P.n) := by
    intro j hj hzj
    by_cases hji : j = i
    · subst hji; exact ⟨hne, hzu, hzv⟩
    · exact absurd hzj (hother j hj hji)
  obtain ⟨ε₀, hε₀, h⟩ := windSum_jump P hJ
  have hfilt : (Finset.range P.n).filter (fun j => z ∈ P.edge j) = {i} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
    constructor
    · rintro ⟨hj, hzj⟩
      by_contra hji
      exact hother j hj hji hzj
    · rintro rfl; exact ⟨hi, hz⟩
  refine ⟨ε₀, hε₀, fun ε h1 h2 => ?_⟩
  obtain ⟨a, b, c⟩ := h ε h1 h2
  refine ⟨a, b, ?_⟩
  rw [c]
  congr 1
  convert Finset.sum_singleton (fun j => windDir (P.vtx j) (P.vtx ((j + 1) % P.n))) i

/-! ### Subdividing an edge -/

/-- Subdividing a left-to-right edge at a point of it does not change the signed crossing. -/
theorem windInd_split_of_lt {z u v a : Point} (huv : u.1 < v.1) (ha : a ∈ segment u v) :
    windInd z u a + windInd z a v = windInd z u v := by
  obtain ⟨s, hs0, hs1, rfl⟩ := ha
  rcases hs0.lt_or_eq with hs0 | rfl
  · rcases hs1.lt_or_eq with hs1 | rfl
    · set a : Point := (u.1 + s * (v.1 - u.1), u.2 + s * (v.2 - u.2)) with ha_def
      have hd : 0 < v.1 - u.1 := sub_pos.2 huv
      have hua : u.1 < a.1 := by simp only [ha_def]; nlinarith
      have hav : a.1 < v.1 := by simp only [ha_def]; nlinarith
      have hdet1 : det u a z = s * det u v z := by simp only [det, ha_def]; ring
      have hdet2 : det a v z = (1 - s) * det u v z := by simp only [det, ha_def]; ring
      have e1 := crosses_iff_det_of_lt (z := z) hua
      have e2 := crosses_iff_det_of_lt (z := z) hav
      have e3 := crosses_iff_det_of_lt (z := z) huv
      rw [hdet1] at e1
      rw [hdet2] at e2
      rw [windInd_eq_neg_ite_of_lt hua, windInd_eq_neg_ite_of_lt hav,
        windInd_eq_neg_ite_of_lt huv]
      have hs' : 0 < 1 - s := by linarith
      by_cases hdz : det u v z < 0
      · have hd1 : s * det u v z < 0 := mul_neg_of_pos_of_neg hs0 hdz
        have hd2 : (1 - s) * det u v z < 0 := mul_neg_of_pos_of_neg hs' hdz
        rcases lt_or_ge z.1 u.1 with h1 | h1
        · rw [ite_eq_right (fun h => by rw [e1] at h; linarith [h.1]),
            ite_eq_right (fun h => by rw [e2] at h; linarith [h.1]),
            ite_eq_right (fun h => by rw [e3] at h; linarith [h.1])]
          norm_num
        rcases lt_or_ge z.1 a.1 with h2 | h2
        · rw [ite_eq_left (e1.2 ⟨h1, h2, hd1⟩),
            ite_eq_right (fun h => by rw [e2] at h; linarith [h.1]),
            ite_eq_left (e3.2 ⟨h1, h2.trans hav, hdz⟩)]
          norm_num
        rcases lt_or_ge z.1 v.1 with h3 | h3
        · rw [ite_eq_right (fun h => by rw [e1] at h; linarith [h.2.1]),
            ite_eq_left (e2.2 ⟨h2, h3, hd2⟩),
            ite_eq_left (e3.2 ⟨h1, h3, hdz⟩)]
          norm_num
        · rw [ite_eq_right (fun h => by rw [e1] at h; linarith [h.2.1]),
            ite_eq_right (fun h => by rw [e2] at h; linarith [h.2.1]),
            ite_eq_right (fun h => by rw [e3] at h; linarith [h.2.1])]
          norm_num
      · push Not at hdz
        rw [ite_eq_right (fun h => by rw [e1] at h; nlinarith [h.2.2]),
          ite_eq_right (fun h => by rw [e2] at h; nlinarith [h.2.2]),
          ite_eq_right (fun h => by rw [e3] at h; linarith [h.2.2])]
        norm_num
    · have hv : ((u.1 + 1 * (v.1 - u.1), u.2 + 1 * (v.2 - u.2)) : Point) = v := by
        ext <;> simp
      rw [hv, windInd_self, add_zero]
  · have hu : ((u.1 + 0 * (v.1 - u.1), u.2 + 0 * (v.2 - u.2)) : Point) = u := by
      ext <;> simp
    rw [hu, windInd_self, zero_add]

/-- **Subdividing an edge** at a point `a` of it does not change the signed crossing. -/
theorem windInd_split {z u v a : Point} (ha : a ∈ segment u v) :
    windInd z u a + windInd z a v = windInd z u v := by
  rcases lt_trichotomy u.1 v.1 with h | h | h
  · exact windInd_split_of_lt h ha
  · have ha1 : a.1 = u.1 := fst_eq_of_mem_segment_vertical h ha
    rw [windInd_of_not_crosses (not_crosses_of_eq ha1.symm),
      windInd_of_not_crosses (not_crosses_of_eq (ha1.trans h)),
      windInd_of_not_crosses (not_crosses_of_eq h), add_zero]
  · have := windInd_split_of_lt (z := z) h (segment_comm u v ▸ ha)
    rw [windInd_swap z a v, windInd_swap z u a, windInd_swap z u v] at this
    linarith

/-! ### Open paths and closed walks -/

/-- The signed crossing sum of the open polygonal path through the vertex list `L`. -/
noncomputable def windPath (z : Point) : List Point → ℤ
  | [] => 0
  | [_] => 0
  | a :: b :: l => windInd z a b + windPath z (b :: l)

@[simp] theorem windPath_nil (z : Point) : windPath z [] = 0 := rfl

@[simp] theorem windPath_singleton (z a : Point) : windPath z [a] = 0 := rfl

@[simp] theorem windPath_cons_cons (z a b : Point) (l : List Point) :
    windPath z (a :: b :: l) = windInd z a b + windPath z (b :: l) := rfl

/-- **Gluing** two paths at a common vertex adds their signed crossing sums. -/
theorem windPath_glue (z : Point) {l₁ l₂ : List Point} (h : l₁.getLast? = l₂.head?) :
    windPath z (l₁ ++ l₂.tail) = windPath z l₁ + windPath z l₂ := by
  induction l₁ with
  | nil =>
    cases l₂ with
    | nil => simp
    | cons b l₂ => simp at h
  | cons a l ih =>
    cases l with
    | nil =>
      cases l₂ with
      | nil => simp at h
      | cons b l₂ =>
        simp only [List.getLast?_singleton, List.head?_cons, Option.some.injEq] at h
        subst h
        simp
    | cons b l' =>
      have h' : (b :: l').getLast? = l₂.head? := by
        rw [← h, List.getLast?_cons_cons]
      rw [List.cons_append, List.cons_append, windPath_cons_cons, ← List.cons_append, ih h',
        windPath_cons_cons, add_assoc]

/-- **Reversing** a path negates its signed crossing sum. -/
theorem windPath_reverse (z : Point) (l : List Point) : windPath z l.reverse = -windPath z l := by
  induction l with
  | nil => simp
  | cons a l ih =>
    cases l with
    | nil => simp
    | cons b l' =>
      have hg : ((b :: l').reverse).getLast? = ([b, a] : List Point).head? := by
        simp [List.getLast?_reverse]
      have := windPath_glue z hg
      simp only [List.tail_cons] at this
      rw [List.reverse_cons, this, ih, windPath_cons_cons, windPath_cons_cons, windPath_singleton,
        add_zero, windInd_swap]
      ring

/-- Index form of the signed crossing sum of a path. -/
theorem windPath_eq_sum (z : Point) (L : List Point) :
    windPath z L = ∑ i ∈ Finset.range (L.length - 1),
      windInd z (L.getD i (0, 0)) (L.getD (i + 1) (0, 0)) := by
  induction L with
  | nil => simp
  | cons a l ih =>
    cases l with
    | nil => simp
    | cons b l' =>
      rw [windPath_cons_cons, ih]
      simp only [List.length_cons, Nat.add_sub_cancel]
      rw [Finset.sum_range_succ' _ l'.length]
      simp only [List.getD_cons_succ, List.getD_cons_zero]
      rw [add_comm]

theorem windGetD_append_singleton_of_lt {l : List Point} {a : Point} {i : ℕ}
    (hi : i < l.length) : (l ++ [a]).getD i (0, 0) = l.getD i (0, 0) := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hi, ← List.getD_eq_getElem?_getD]

theorem windGetD_append_singleton_length (l : List Point) (a : Point) :
    (l ++ [a]).getD l.length (0, 0) = a := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right le_rfl]
  simp

/-- The vertices of the polygon `⟨a :: l⟩` are read off the closed list `a :: l ++ [a]`. -/
theorem windVtx_cons_eq_getD (a : Point) (l : List Point) {i : ℕ} (hi : i < l.length + 1) :
    (⟨a :: l⟩ : Polygon).vtx i = ((a :: l) ++ [a]).getD i (0, 0) := by
  rw [windGetD_append_singleton_of_lt (by simpa using hi)]
  rfl

theorem windVtx_cons_succ_eq_getD (a : Point) (l : List Point) {i : ℕ} (hi : i < l.length + 1) :
    (⟨a :: l⟩ : Polygon).vtx ((i + 1) % (⟨a :: l⟩ : Polygon).n) =
      ((a :: l) ++ [a]).getD (i + 1) (0, 0) := by
  have hn : (⟨a :: l⟩ : Polygon).n = l.length + 1 := rfl
  rw [hn]
  rcases Nat.lt_or_ge (i + 1) (l.length + 1) with h | h
  · rw [Nat.mod_eq_of_lt h, windVtx_cons_eq_getD a l h]
  · have hi' : i + 1 = l.length + 1 := by omega
    rw [hi', Nat.mod_self]
    have := windGetD_append_singleton_length (a :: l) a
    simp only [List.length_cons] at this
    rw [this]
    rfl

/-- **The winding number of a polygon is the signed crossing sum of its closed vertex path.** -/
theorem windSum_eq_windPath (z a : Point) (l : List Point) :
    windSum ⟨a :: l⟩ z = windPath z ((a :: l) ++ [a]) := by
  rw [windPath_eq_sum, windSum]
  have hn : (⟨a :: l⟩ : Polygon).n = l.length + 1 := rfl
  have hlen : ((a :: l) ++ [a]).length - 1 = l.length + 1 := by simp
  rw [hlen, ← hn]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mem_range, hn] at hi
  rw [windVtx_cons_eq_getD a l hi, windVtx_cons_succ_eq_getD a l hi]

/-- A path with a new first vertex `a` and a new last vertex `b`. -/
theorem windPath_cons_append_singleton (z a b : Point) {L : List Point} {h t : Point}
    (hh : L.head? = some h) (ht : L.getLast? = some t) :
    windPath z (a :: (L ++ [b])) = windInd z a h + windPath z L + windInd z t b := by
  obtain ⟨w, rfl⟩ := List.head?_eq_some_iff.1 hh
  have hg : (h :: w).getLast? = ([t, b] : List Point).head? := by rw [ht]; rfl
  have := windPath_glue z hg
  simp only [List.tail_cons] at this
  rw [List.cons_append, windPath_cons_cons, ← List.cons_append, this, windPath_cons_cons,
    windPath_singleton, add_zero, add_assoc]

/-- Winding number of the closed walk `P ++ Q` as the sum over its pieces. -/
theorem windSum_append (z : Point) {p₀ q₀ pr qs : Point} {P Q : List Point}
    (hP : P.head? = some p₀) (hP' : P.getLast? = some pr) (hQ : Q.head? = some q₀)
    (hQ' : Q.getLast? = some qs) :
    windSum ⟨P ++ Q⟩ z = windPath z P + windInd z pr q₀ + windPath z Q + windInd z qs p₀ := by
  obtain ⟨P', rfl⟩ := List.head?_eq_some_iff.1 hP
  have e : (p₀ :: P' ++ Q) = p₀ :: (P' ++ Q) := rfl
  rw [e, windSum_eq_windPath]
  have hg : ((p₀ :: P') ++ [q₀]).getLast? = (Q ++ [p₀]).head? := by
    obtain ⟨Q', rfl⟩ := List.head?_eq_some_iff.1 hQ
    rw [List.getLast?_concat]
    rfl
  have e2 : (p₀ :: (P' ++ Q)) ++ [p₀] = ((p₀ :: P') ++ [q₀]) ++ (Q ++ [p₀]).tail := by
    obtain ⟨Q', rfl⟩ := List.head?_eq_some_iff.1 hQ
    simp
  rw [e2, windPath_glue z hg]
  have g1 : (p₀ :: P').getLast? = ([pr, q₀] : List Point).head? := by rw [hP']; rfl
  have g2 : Q.getLast? = ([qs, p₀] : List Point).head? := by rw [hQ']; rfl
  have h1 := windPath_glue z g1
  have h2 := windPath_glue z g2
  simp only [List.tail_cons, windPath_cons_cons, windPath_singleton, add_zero] at h1 h2
  rw [h1, h2]
  ring

/-- **Rotation invariance** of the winding number of a closed walk. -/
theorem windSum_rotate (z : Point) (X Y : List Point) :
    windSum ⟨X ++ Y⟩ z = windSum ⟨Y ++ X⟩ z := by
  by_cases hX : X = []
  · subst hX; rw [List.nil_append, List.append_nil]
  by_cases hY : Y = []
  · subst hY; rw [List.nil_append, List.append_nil]
  rw [windSum_append z (List.head?_eq_some_head hX) (List.getLast?_eq_some_getLast hX)
      (List.head?_eq_some_head hY) (List.getLast?_eq_some_getLast hY),
    windSum_append z (List.head?_eq_some_head hY) (List.getLast?_eq_some_getLast hY)
      (List.head?_eq_some_head hX) (List.getLast?_eq_some_getLast hX)]
  ring

/-- **Splitting a closed walk.**  Cut the closed walk `P ++ Q` at a point `a` of the edge joining
the last vertex `pr` of `P` to the first vertex `q₀` of `Q`, and at a point `b` of the closing
edge joining the last vertex `qs` of `Q` to the first vertex `p₀` of `P`, and close each piece
with the segment `[a, b]`: `Γ₁ = a, Q, b` and `Γ₂ = b, P, a`.  Then the winding numbers add up
(the segment `[a, b]` is traversed once in each direction). -/
theorem windSum_split (z : Point) {p₀ q₀ pr qs a b : Point} {P Q : List Point}
    (hP : P.head? = some p₀) (hP' : P.getLast? = some pr) (hQ : Q.head? = some q₀)
    (hQ' : Q.getLast? = some qs) (ha : a ∈ segment pr q₀) (hb : b ∈ segment qs p₀) :
    windSum ⟨a :: (Q ++ [b])⟩ z + windSum ⟨b :: (P ++ [a])⟩ z = windSum ⟨P ++ Q⟩ z := by
  rw [windSum_append z hP hP' hQ hQ', windSum_eq_windPath, windSum_eq_windPath,
    List.cons_append, List.cons_append]
  have hQb : (Q ++ [b]).head? = some q₀ := by
    obtain ⟨Q', rfl⟩ := List.head?_eq_some_iff.1 hQ; simp
  have hPa : (P ++ [a]).head? = some p₀ := by
    obtain ⟨P', rfl⟩ := List.head?_eq_some_iff.1 hP; simp
  rw [windPath_cons_append_singleton (t := b) z a a hQb List.getLast?_concat,
    windPath_cons_append_singleton (t := a) z b b hPa List.getLast?_concat]
  have g1 : Q.getLast? = ([qs, b] : List Point).head? := by rw [hQ']; rfl
  have g2 : P.getLast? = ([pr, a] : List Point).head? := by rw [hP']; rfl
  have h1 := windPath_glue z g1
  have h2 := windPath_glue z g2
  simp only [List.tail_cons, windPath_cons_cons, windPath_singleton, add_zero] at h1 h2
  rw [h1, h2, ← windInd_split (z := z) ha, ← windInd_split (z := z) hb, windInd_swap z a b]
  ring

/-! ### Simple polygons: the winding number is the orientation inside, `0` outside -/

/-- **Outside the filled region of a simple polygon the winding number is `0`.** -/
theorem windSum_eq_zero_of_not_mem_filled {P : Polygon} (hP : P.Simple) {z : Point}
    (hz : z ∉ P.filled) : windSum P z = 0 := by
  obtain ⟨hw, hwp, -⟩ := far_point_spec P
  have hwf : ((0, -coordBound P - 1) : Point) ∈ P.filledᶜ := by
    rw [filled_compl_eq hP]; exact ⟨hw, hwp⟩
  have hsub : P.filledᶜ ⊆ P.boundaryᶜ := fun x hx hxb => hx (boundary_subset_filled P hxb)
  rw [windSum_eq_of_isPreconnected P (filled_compl_connected hP) hsub hz hwf]
  exact windSum_eq_zero_of_far_below P (by show -coordBound P - 1 < -coordBound P; linarith)

/-- **On the interior of a simple polygon the winding number is its orientation**
(`Chazelle.Mountain.orient P = ±1`): `1` if the interior is on the left of the edges
(counterclockwise), `-1` otherwise. -/
theorem windSum_eq_orient {P : Polygon} (hP : P.Simple) {z : Point}
    (hz : z ∈ P.filled \ P.boundary) : (windSum P z : ℝ) = Mountain.orient P := by
  obtain ⟨i, hi, hne⟩ := exists_nonvertical_edge hP
  set u := P.vtx i with hu
  set v := P.vtx ((i + 1) % P.n) with hv
  have huv : u ≠ v := simple_vtx_succ_ne hP hi
  have hsq := sqLen_pos huv
  have hmid : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  set m := lerp u v (1 / 2) with hm
  obtain ⟨ε₀, hε₀, hjump⟩ := windSum_jump_single P hi (lerp_mem_segment u v hmid.1.le hmid.2.le)
    hne (lerp_ne_left huv hmid.1) (lerp_ne_right huv hmid.2)
    (fun j hj hji => simple_openEdge_not_mem_other hP hi hmid hj hji)
  obtain ⟨r, hr, hstrip⟩ := strip hP hi hmid
  set σ := Mountain.orient P with hσ
  have hσσ : σ * σ = 1 := Mountain.orient_mul_self P
  -- an interior offset point and an exterior offset point in the strip ball
  obtain ⟨δ, ⟨hδ1, hδ2⟩, hδ3, hδ0⟩ :=
    ((eventually_offset_mem σ isOpen_ball (mem_ball_self hr)).and
      (eventually_offset_mem (-σ) isOpen_ball (mem_ball_self hr))).and
      ((Mountain.eventually_offset_orient hP hi hmid).and self_mem_nhdsWithin) |>.exists
  have hδ0' : (0 : ℝ) < δ := hδ0
  obtain ⟨hin, hout⟩ := hδ3
  rw [← hσ] at hin hout
  rw [neg_mul] at hδ2
  set Hin : Set Point := ball m r ∩ {x | 0 < σ * det u v x} with hHin
  set Hout : Set Point := ball m r ∩ {x | 0 < (-σ) * det u v x} with hHout
  have hHinc : IsPreconnected Hin :=
    ((convex_ball m r).inter (convex_det_pos u v σ)).isPreconnected
  have hHoutc : IsPreconnected Hout :=
    ((convex_ball m r).inter (convex_det_pos u v (-σ))).isPreconnected
  have hHinb : Hin ⊆ P.boundaryᶜ := side_subset_compl P hstrip σ
  have hHoutb : Hout ⊆ P.boundaryᶜ := side_subset_compl P hstrip (-σ)
  have hxin : offset u v (1 / 2) (σ * δ) ∈ Hin := by
    refine ⟨hδ1, ?_⟩
    show 0 < σ * det u v (offset u v (1 / 2) (σ * δ))
    rw [det_offset]
    have : σ * (σ * δ * sqLen u v) = (σ * σ) * (δ * sqLen u v) := by ring
    rw [this, hσσ, one_mul]
    exact mul_pos hδ0' hsq
  have hxout : offset u v (1 / 2) (-(σ * δ)) ∈ Hout := by
    refine ⟨hδ2, ?_⟩
    show 0 < -σ * det u v (offset u v (1 / 2) (-(σ * δ)))
    rw [det_offset]
    have : -σ * (-(σ * δ) * sqLen u v) = (σ * σ) * (δ * sqLen u v) := by ring
    rw [this, hσσ, one_mul]
    exact mul_pos hδ0' hsq
  -- values on the two half-balls
  have hvin : ∀ x ∈ Hin, windSum P x = windSum P z := by
    intro x hx
    rw [windSum_eq_of_isPreconnected P hHinc hHinb hx hxin]
    exact windSum_eq_of_isPreconnected P (filled_sdiff_boundary_connected hP)
      (fun y hy => hy.2) hin hz
  have hvout : ∀ x ∈ Hout, windSum P x = 0 := by
    intro x hx
    rw [windSum_eq_of_isPreconnected P hHoutc hHoutb hx hxout]
    exact windSum_eq_zero_of_not_mem_filled hP hout
  -- the vertical points
  set ε := min ε₀ r / 2 with hε
  have hε0 : 0 < ε := by rw [hε]; have := lt_min hε₀ hr; positivity
  have hεε₀ : ε < ε₀ := by rw [hε]; have := min_le_left ε₀ r; linarith
  have hεr : ε < r := by rw [hε]; have := min_le_right ε₀ r; linarith
  obtain ⟨-, -, hj⟩ := hjump ε hε0 hεε₀
  have hpb : ((m.1, m.2 + ε) : Point) ∈ ball m r := by
    rw [mem_ball_iff_abs]; simp only [sub_self, abs_zero, add_sub_cancel_left]
    exact ⟨hr, by rw [abs_of_pos hε0]; exact hεr⟩
  have hmb : ((m.1, m.2 - ε) : Point) ∈ ball m r := by
    rw [mem_ball_iff_abs]; simp only [sub_self, abs_zero, sub_sub_cancel_left, abs_neg]
    exact ⟨hr, by rw [abs_of_pos hε0]; exact hεr⟩
  obtain ⟨hd1, hd2⟩ := det_vertical_shift u v m ε (det_lerp_self u v _)
  rcases Mountain.orient_eq P with ho | ho <;> rw [← hσ] at ho <;>
    rcases lt_or_gt_of_ne hne with hd | hd
  · -- σ = 1, left to right: the upper point is interior
    have hdir : windDir u v = 1 := by unfold windDir; rw [ite_eq_left hd]
    have h1 := hvin _ ⟨hpb, by show 0 < σ * det u v _; rw [hd1, ho]; nlinarith⟩
    have h2 := hvout _ ⟨hmb, by show 0 < -σ * det u v _; rw [hd2, ho]; nlinarith⟩
    rw [hj, h2, hdir] at h1
    rw [← h1, ho]; norm_num
  · have hdir : windDir u v = -1 := by unfold windDir; rw [ite_eq_right (not_lt.2 hd.le)]
    have h1 := hvout _ ⟨hpb, by show 0 < -σ * det u v _; rw [hd1, ho]; nlinarith⟩
    have h2 := hvin _ ⟨hmb, by show 0 < σ * det u v _; rw [hd2, ho]; nlinarith⟩
    rw [hj, hdir] at h1
    rw [← h2, ho]
    have : windSum P (m.1, m.2 - ε) = 1 := by linarith
    rw [this]; norm_num
  · have hdir : windDir u v = 1 := by unfold windDir; rw [ite_eq_left hd]
    have h1 := hvout _ ⟨hpb, by show 0 < -σ * det u v _; rw [hd1, ho]; nlinarith⟩
    have h2 := hvin _ ⟨hmb, by show 0 < σ * det u v _; rw [hd2, ho]; nlinarith⟩
    rw [hj, hdir] at h1
    rw [← h2, ho]
    have : windSum P (m.1, m.2 - ε) = -1 := by linarith
    rw [this]; norm_num
  · have hdir : windDir u v = -1 := by unfold windDir; rw [ite_eq_right (not_lt.2 hd.le)]
    have h1 := hvin _ ⟨hpb, by show 0 < σ * det u v _; rw [hd1, ho]; nlinarith⟩
    have h2 := hvout _ ⟨hmb, by show 0 < -σ * det u v _; rw [hd2, ho]; nlinarith⟩
    rw [hj, h2, hdir] at h1
    rw [← h1, ho]; norm_num

open Classical in
/-- **Winding number of a simple polygon**, off its boundary: `orient P` on the filled region,
`0` outside. -/
theorem windSum_simple {P : Polygon} (hP : P.Simple) {z : Point} (hz : z ∉ P.boundary) :
    (windSum P z : ℝ) = if z ∈ P.filled then Mountain.orient P else 0 := by
  split_ifs with h
  · exact windSum_eq_orient hP ⟨h, hz⟩
  · rw [windSum_eq_zero_of_not_mem_filled hP h]; simp

end

end Chazelle.Jordan
