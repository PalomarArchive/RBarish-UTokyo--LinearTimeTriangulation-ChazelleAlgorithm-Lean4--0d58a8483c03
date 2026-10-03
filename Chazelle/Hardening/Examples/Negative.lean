module

public import Chazelle.Hardening.Examples.Cert

/-!
# Proved negative examples

Vertex lists that are *not* simple polygons in the sense of the specification
(`Chazelle.Polygon.Simple`), each failing for a different reason:

* `exBowTie` — a self-crossing quadrilateral: edges `0` and `2` cross at `(1/2, 1/2)`, which is
  not a common endpoint (`exBowTie_not_simple`);
* `exPinched` — a figure-eight hexagon whose boundary passes twice through `(1, 1)` (a repeated
  vertex), although no two edges cross (`exPinched_not_simple`);
* `exSpike` — two consecutive edges that overlap along a segment (the boundary doubles back on
  itself), with pairwise distinct vertices (`exSpike_not_simple`);
* `exTouching` — a vertex lying in the relative interior of a non-incident edge, with no
  overlapping edges and distinct vertices (`exTouching_not_simple`);
* `exDigon` — only two vertices (`exDigon_not_simple`).

All proofs exhibit an explicit witness and use `norm_num` only.
-/

@[expose] public section

namespace Chazelle.Hardening.Examples

open Chazelle

/-- A bow-tie: the quadrilateral `(0,0), (1,1), (1,0), (0,1)`, whose edges `0` and `2` cross. -/
def exBowTie : Polygon := ⟨[(0, 0), (1, 1), (1, 0), (0, 1)]⟩

/-- **The bow-tie is not simple**: `(1/2, 1/2)` lies on edges `0` and `2`, which share no
endpoint. -/
theorem exBowTie_not_simple : ¬ exBowTie.Simple := by
  intro h
  have e := h.2.2 0 2 (by norm_num [exBowTie, Polygon.n]) (by norm_num [exBowTie, Polygon.n])
    (by norm_num)
  have hp : ((1 / 2 : ℝ), (1 / 2 : ℝ)) ∈ exBowTie.edge 0 ∩ exBowTie.edge 2 := by
    refine ⟨⟨1 / 2, by norm_num, by norm_num, ?_⟩, ⟨1 / 2, by norm_num, by norm_num, ?_⟩⟩ <;>
      norm_num [exBowTie, Polygon.vtx, Polygon.n]
  rw [e] at hp
  norm_num [Polygon.commonEndpoints, exBowTie, Polygon.vtx, Polygon.n] at hp

/-- A figure eight: the hexagon `(0,0), (1,1), (2,0), (2,2), (1,1), (0,2)`, passing twice
through `(1, 1)`. -/
def exPinched : Polygon := ⟨[(0, 0), (1, 1), (2, 0), (2, 2), (1, 1), (0, 2)]⟩

/-- **A repeated vertex is not simple.** -/
theorem exPinched_not_simple : ¬ exPinched.Simple := by
  intro h
  have := h.2.1 1 4 (by norm_num [exPinched, Polygon.n]) (by norm_num [exPinched, Polygon.n])
    (by norm_num [exPinched, Polygon.vtx])
  omega

/-- A spike: `(0,0), (2,0), (1,0), (1,1)`; edge `1` runs back along edge `0`. -/
def exSpike : Polygon := ⟨[(0, 0), (2, 0), (1, 0), (1, 1)]⟩

/-- The vertices of the spike are pairwise distinct (so the failure below is due to the
overlap alone). -/
theorem exSpike_vtx_injective :
    ∀ i j, i < exSpike.n → j < exSpike.n → exSpike.vtx i = exSpike.vtx j → i = j := by
  intro i j hi hj h
  norm_num [exSpike, Polygon.n] at hi hj
  interval_cases i <;> interval_cases j <;> first | rfl | norm_num [exSpike, Polygon.vtx] at h

/-- **Overlapping edges are not simple**: `(3/2, 0)` lies on edges `0` and `1`, whose only
common endpoint is `(2, 0)`. -/
theorem exSpike_not_simple : ¬ exSpike.Simple := by
  intro h
  have e := h.2.2 0 1 (by norm_num [exSpike, Polygon.n]) (by norm_num [exSpike, Polygon.n])
    (by norm_num)
  have hp : ((3 / 2 : ℝ), (0 : ℝ)) ∈ exSpike.edge 0 ∩ exSpike.edge 1 := by
    refine ⟨⟨3 / 4, by norm_num, by norm_num, ?_⟩, ⟨1 / 2, by norm_num, by norm_num, ?_⟩⟩ <;>
      norm_num [exSpike, Polygon.vtx, Polygon.n]
  rw [e] at hp
  norm_num [Polygon.commonEndpoints, exSpike, Polygon.vtx, Polygon.n] at hp

/-- A pentagon `(0,0), (4,0), (4,4), (2,0), (0,4)` whose vertex `3` touches edge `0`. -/
def exTouching : Polygon := ⟨[(0, 0), (4, 0), (4, 4), (2, 0), (0, 4)]⟩

/-- The vertices of `exTouching` are pairwise distinct. -/
theorem exTouching_vtx_injective :
    ∀ i j, i < exTouching.n → j < exTouching.n → exTouching.vtx i = exTouching.vtx j → i = j := by
  intro i j hi hj h
  norm_num [exTouching, Polygon.n] at hi hj
  interval_cases i <;> interval_cases j <;> first | rfl | norm_num [exTouching, Polygon.vtx] at h

/-- **A vertex on a non-incident edge is not simple**: vertex `3 = (2, 0)` lies on edge `0`
(from `(0,0)` to `(4,0)`) and on edge `2`, which share no endpoint. -/
theorem exTouching_not_simple : ¬ exTouching.Simple := by
  intro h
  have e := h.2.2 0 2 (by norm_num [exTouching, Polygon.n]) (by norm_num [exTouching, Polygon.n])
    (by norm_num)
  have hp : ((2 : ℝ), (0 : ℝ)) ∈ exTouching.edge 0 ∩ exTouching.edge 2 := by
    refine ⟨⟨1 / 2, by norm_num, by norm_num, ?_⟩, ⟨1, by norm_num, by norm_num, ?_⟩⟩ <;>
      norm_num [exTouching, Polygon.vtx, Polygon.n]
  rw [e] at hp
  norm_num [Polygon.commonEndpoints, exTouching, Polygon.vtx, Polygon.n] at hp

/-- Two vertices do not make a polygon. -/
def exDigon : Polygon := ⟨[(0, 0), (1, 0)]⟩

theorem exDigon_not_simple : ¬ exDigon.Simple := by
  intro h
  have := h.1
  norm_num [exDigon, Polygon.n] at this

end Chazelle.Hardening.Examples
