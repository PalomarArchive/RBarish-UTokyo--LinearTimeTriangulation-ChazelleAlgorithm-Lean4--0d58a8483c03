module

public import Chazelle.Core.DownPhaseTourA

/-!
# WP-M (T, part 1): side `B` of the tour of a chain

The tour of `C.sideWalk β` passes chain edge `k` (between vertices `k` and `k + 1`) a second time
with decreasing vertex index (**side `B`**), at tour position `2m - (k + 1)`.  `tourB β k` is the
tour index of that pass: walk edge `tourB β k + 6` goes from `C.vertex (k + 1)` to `C.vertex k`.
This mirrors `TourA` (the transition uses side `B` when the interior of `Q` lies to the right of
`Q`'s own vertex order).
-/

namespace Chazelle.Core

namespace TourB

@[expose] public section

open Set
open Chazelle.Chain (sidePt sideLeft sideLeftOf sideE)
open Chazelle.Geometry (lerp)
open TourA (sA tourA)

variable (C : Chain) (β : Bool)

/-- **The side-`B` tour index** of chain edge `k`. -/
noncomputable def tourB (k : ℕ) : ℕ := tourA C β (2 * C.m - (k + 1))

variable {C β}

theorem tourB_lt (k : ℕ) : tourB C β k < 2 * C.m := TourA.tourA_lt _

theorem sideIdx_tourB {k : ℕ} (hk : k < C.m) : C.sideIdx β (tourB C β k) = k + 1 := by
  unfold tourB
  rw [Chain.sideIdx_eq, TourA.mod_tourA (by omega)]
  unfold sideE; split_ifs <;> omega

theorem sideIdx_tourB_succ {k : ℕ} (hk : k < C.m) : C.sideIdx β (tourB C β k + 1) = k := by
  unfold tourB
  rw [C.sideIdx_succ, TourA.mod_tourA (by omega)]
  unfold sideE; rw [ite_eq_right (by omega)]; omega

theorem vtx_tourB {k : ℕ} (hk : k < C.m) :
    (C.sideWalk β).vtx (tourB C β k + 6) = C.vertex (k + 1) := by
  rw [C.sideWalk_vtx_tour β (tourB_lt k).le]
  unfold Chain.sideTour; rw [sideIdx_tourB hk]

theorem vtx_tourB_succ {k : ℕ} (hk : k < C.m) :
    (C.sideWalk β).vtx ((tourB C β k + 6 + 1) % (C.sideWalk β).n) = C.vertex k := by
  rw [C.sideWalk_next_tour β (tourB_lt k), C.sideWalk_vtx_tour β (tourB_lt k)]
  unfold Chain.sideTour; rw [sideIdx_tourB_succ hk]

/-- **The points of side `B`.** -/
theorem sidePt_tourB {k : ℕ} (hk : k < C.m) (s : ℝ) :
    sidePt (C.sideWalk β) (tourB C β k + 6) s = lerp (C.vertex (k + 1)) (C.vertex k) s := by
  unfold sidePt; rw [vtx_tourB hk, vtx_tourB_succ hk]

/-- **Contiguity of side `B`**: the pass of edge `k` follows the pass of edge `k + 1`, except at
the tour start. -/
theorem tourB_succ {k : ℕ} (hk : k + 1 < C.m) (hne : 2 * C.m - (k + 1) ≠ sA C β) :
    tourB C β k = tourB C β (k + 1) + 1 := by
  unfold tourB
  have := TourA.tourA_succ (C := C) (β := β) (k := 2 * C.m - (k + 2)) (by omega)
    (by rw [show 2 * C.m - (k + 2) + 1 = 2 * C.m - (k + 1) by omega]; exact hne)
  rw [show 2 * C.m - (k + 2) + 1 = 2 * C.m - (k + 1) by omega] at this
  rw [this, show 2 * C.m - (k + 1 + 1) = 2 * C.m - (k + 2) by omega]

/-- The side-`B` tour index is positive away from the tour start. -/
theorem tourB_pos {k : ℕ} (hk : k < C.m) (hne : 2 * C.m - (k + 1) ≠ sA C β) :
    0 < tourB C β k :=
  TourA.tourA_pos (by omega) hne

/-- **The left sector at a side-`B` vertex** (vertex `k + 1`, between the passes of edges `k + 1`
and `k`) away from the tour start: the reversed corner of the chain. -/
theorem sideLeft_tourB_vtx {k : ℕ} (hk : k + 1 < C.m) (hne : 2 * C.m - (k + 1) ≠ sA C β)
    (x : Point) :
    sideLeft (C.sideWalk β) (tourB C β k + 6) 0 x ↔
      sideLeftOf (C.vertex (k + 2)) (C.vertex (k + 1)) (C.vertex k) x := by
  have hpos := tourB_pos (C := C) (β := β) (by omega : k < C.m) hne
  have hsucc := tourB_succ (C := C) (β := β) hk hne
  rw [C.sideLeft_tour_inner β hpos (tourB_lt k)]
  unfold Chain.sideTour
  rw [hsucc, Nat.add_sub_cancel, sideIdx_tourB hk, ← hsucc, sideIdx_tourB (by omega : k < C.m),
    sideIdx_tourB_succ (by omega : k < C.m)]

/-- **The left sector inside a side-`B` edge**: the left half-plane of the reversed chain edge. -/
theorem sideLeft_tourB_edge (hP : C.P.Simple) {k : ℕ} (hk : k < C.m) {s : ℝ}
    (hs : s ∈ Ioo (0 : ℝ) 1) (x : Point) :
    sideLeft (C.sideWalk β) (tourB C β k + 6) s x ↔
      0 < Chazelle.det (C.vertex (k + 1)) (C.vertex k) x := by
  have hne : (C.sideWalk β).vtx (tourB C β k + 6) ≠
      (C.sideWalk β).vtx ((tourB C β k + 6 + 1) % (C.sideWalk β).n) := by
    rw [vtx_tourB hk, vtx_tourB_succ hk]; exact (C.sideVertex_succ_ne hP k).symm
  rw [Chazelle.Chain.sideLeft_edge hne hs, vtx_tourB hk, vtx_tourB_succ hk]

/-- The side-`B` walk edges are counted. -/
theorem counted_tourB (k : ℕ) : (chainModel C).counted (tourB C β k + 6) :=
  TourA.counted_tourA _

end

end TourB

end Chazelle.Core
