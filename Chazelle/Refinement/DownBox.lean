module

public import Chazelle.Refinement.Alg.DownPiece
public import Chazelle.Core.DownPhaseWallChain
public import Chazelle.Core.DownPhaseDrvTList

/-!
# Refinement of the down phase: the box transport of the model and of the program

The program transports the normal form `N` of a leaf (chain `C` of `Q`) to the twin host
sub-chain `C'` by dropping the wall-to-wall records (`BoxT.dropWalls`) and reading the remaining
records in the model of `C'`.  `famOf_dropWalls_sub_boxT`: the resulting family is contained in
the model's box transport `Alg.boxT C C' (N.F (chainModel C) Q)` (the chords of the family not
spanning the box, stretched by `BoxT.phi C C'`).

The key fact (`dbx_x_lt`): a point of a walk edge of `C` other than the two side walls, at a
height strictly inside the box, is strictly inside the box horizontally; so a record with an
end off the side walls is not the full-width chord.
-/

namespace Chazelle.Refinement

open Set List Chazelle Chazelle.Chain Chazelle.Visibility Chazelle.Core Chazelle.Core.BoxT
open BuildRegions (famOf)

@[expose] public section

/-- **Off the side walls, a walk point inside the box's height is strictly inside its width.** -/
theorem dbx_x_lt (C : Chain) {e : ℕ} (he : e < (C.sideWalk C.sideBeta).n) (h1 : e ≠ 1)
    (h3 : e ≠ 3) {t : ℝ} (ht : 0 ≤ t ∧ t < 1)
    (hy : |(sidePt (C.sideWalk C.sideBeta) e t).2| < C.radius) :
    |(sidePt (C.sideWalk C.sideBeta) e t).1| < C.radius := by
  have hn : (C.sideWalk C.sideBeta).n = 2 * C.m + 7 := C.sideWalk_n _
  have hcb : C.radius = Chazelle.Jordan.coordBound C.P + 1 := rfl
  have hset : ∀ p ∈ C.set, |p.1| ≤ Chazelle.Jordan.coordBound C.P ∧
      |p.2| ≤ Chazelle.Jordan.coordBound C.P := fun p hp => C.abs_le_coordBound_of_mem_set hp
  have htop := hset _ C.top_mem_set
  have hR := C.radius_pos
  unfold sidePt at hy ⊢
  rw [Geometry.lerp_snd] at hy
  rw [Geometry.lerp_fst]
  rcases Nat.lt_or_ge e 6 with h6 | h6
  · have hmod : (e + 1) % (C.sideWalk C.sideBeta).n = e + 1 := by
      rw [hn]; exact Nat.mod_eq_of_lt (by omega)
    rw [hmod] at hy ⊢
    interval_cases e
    · rw [C.sideWalk_vtx_zero, C.sideWalk_vtx_one] at hy
      simp only [Chain.slitTop] at hy
      exfalso; rw [show C.radius + t * (C.radius - C.radius) = C.radius by ring,
        abs_of_pos hR] at hy
      exact lt_irrefl _ hy
    · exact absurd rfl h1
    · rw [C.sideWalk_vtx_two, C.sideWalk_vtx_three] at hy
      simp only at hy
      exfalso; rw [show -C.radius + t * (-C.radius - -C.radius) = -C.radius by ring,
        abs_neg, abs_of_pos hR] at hy
      exact lt_irrefl _ hy
    · exact absurd rfl h3
    · rw [C.sideWalk_vtx_four, C.sideWalk_vtx_five] at hy
      simp only [Chain.slitTop] at hy
      exfalso; rw [show C.radius + t * (C.radius - C.radius) = C.radius by ring,
        abs_of_pos hR] at hy
      exact lt_irrefl _ hy
    · rw [C.sideWalk_vtx_five, C.sideWalk_vtx_six]
      simp only [Chain.slitTop]
      rw [show C.top.1 + t * (C.top.1 - C.top.1) = C.top.1 by ring]
      linarith [htop.1]
  · rcases Nat.lt_or_ge e (2 * C.m + 6) with h' | h'
    · have hmod : (e + 1) % (C.sideWalk C.sideBeta).n = e + 1 := by
        rw [hn]; exact Nat.mod_eq_of_lt (by omega)
      rw [hmod]
      have hu := hset _ (tour_mem C h6 (by omega))
      have hv := hset _ (tour_mem C (by omega : 6 ≤ e + 1) (by omega))
      have hb := abs_lerp_le hu hv ht.1 ht.2.le
      rw [Geometry.lerp_fst] at hb
      linarith [hb.1]
    · have he' : e = 2 * C.m + 6 := by omega
      subst he'
      rw [C.sideWalk_vtx_wrap, walk_last]
      simp only [Chain.slitTop]
      rw [show C.top.1 + t * (C.top.1 - C.top.1) = C.top.1 by ring]
      linarith [htop.1]

/-- A record of a valid chord list of `C` whose chord spans the box is a wall-to-wall record. -/
theorem dbx_wallRec {C : Chain} {Q : Polygon} {L : List (ℕ × ℕ × ℕ)}
    (hL : ChordTriplesOK (chainModel C) Q L) {x : ℕ × ℕ × ℕ} (hx : x ∈ L)
    (hw : Alg.WallChord C ((recOf x).toSet (chainModel C) Q)) : WallRec x := by
  obtain ⟨y, hy⟩ := hw
  obtain ⟨-, hR, -, -⟩ := rec_facts hL hx
  have hRp := C.radius_pos
  have e' := hy
  unfold CRec.toSet at e'
  obtain ⟨hyy, hu, hv⟩ := hseg_eq e' (by linarith)
  obtain ⟨hl, hr⟩ := hL.2.2.1 x hx
  obtain ⟨hlp, hl0, hl1, hlm, -⟩ := hl
  obtain ⟨hrp, hr0, hr1, hrm, -⟩ := hr
  have hpl : (chainModel C).pos Q (recOf x).lpos =
      sidePt (C.sideWalk C.sideBeta) x.2.1 ((chainModel C).param Q (recOf x).lpos) := rfl
  have hpr : (chainModel C).pos Q (recOf x).rpos =
      sidePt (C.sideWalk C.sideBeta) x.2.2 ((chainModel C).param Q (recOf x).rpos) := rfl
  -- the heights of the two ends
  have hyl : (sidePt (C.sideWalk C.sideBeta) x.2.1 ((chainModel C).param Q (recOf x).lpos)).2 =
      (Q.vtx x.1).2 := hlm.1
  have hyr : (sidePt (C.sideWalk C.sideBeta) x.2.2 ((chainModel C).param Q (recOf x).rpos)).2 =
      (Q.vtx x.1).2 := hrm.1
  rw [hpl] at hu
  rw [hpr] at hv
  refine ⟨?_, ?_⟩
  · by_contra hc
    rw [not_or] at hc
    have := dbx_x_lt C (e := x.2.1) hlp hc.1 hc.2 ⟨hl0, hl1⟩ (by rw [hyl]; exact hR)
    rw [hu, abs_neg, abs_of_pos hRp] at this
    exact lt_irrefl _ this
  · by_contra hc
    rw [not_or] at hc
    have := dbx_x_lt C (e := x.2.2) hrp hc.1 hc.2 ⟨hr0, hr1⟩ (by rw [hyr]; exact hR)
    rw [hv, abs_of_pos hRp] at this
    exact lt_irrefl _ this

/-- **The program's box transport is inside the model's** (`Alg.boxT`). -/
theorem famOf_dropWalls_sub_boxT {Q : Polygon} {C C' : Chain} (h : Twin C C') {N : NF}
    (hN : IsNF (chainModel C) Q N) :
    famOf (chainModel C') Q (dropWalls (DrvT.triplesOf N)) ⊆
      Alg.boxT C C' (N.F (chainModel C) Q) := by
  have hL : ChordTriplesOK (chainModel C) Q (DrvT.triplesOf N) := chordTriplesOK_of_isNF hN
  have hL' := chordTriplesOK_dropWalls hL
  have hband := h.inBand_dropWalls hL
  rintro d ⟨x, hx, rfl⟩
  obtain ⟨hxL, hnw⟩ := mem_dropWalls.1 hx
  refine ⟨(recOf x).toSet (chainModel C) Q, ?_, fun hw => hnw (dbx_wallRec hL hxL hw),
    h.toSet_rec hband hL' hx⟩
  rw [F_eq_famOf (M := chainModel C) (Q := Q) (N := N) (L := DrvT.triplesOf N) rfl]
  exact ⟨x, hxL, rfl⟩

/-- **The program's box transport is the model's** (`Alg.boxT`). -/
theorem famOf_dropWalls_eq_boxT {Q : Polygon} {C C' : Chain} (h : Twin C C') {N : NF}
    (hN : IsNF (chainModel C) Q N) :
    famOf (chainModel C') Q (dropWalls (DrvT.triplesOf N)) =
      Alg.boxT C C' (N.F (chainModel C) Q) := by
  refine (famOf_dropWalls_sub_boxT h hN).antisymm ?_
  have hL : ChordTriplesOK (chainModel C) Q (DrvT.triplesOf N) := chordTriplesOK_of_isNF hN
  have hL' := chordTriplesOK_dropWalls hL
  have hband := h.inBand_dropWalls hL
  rintro d ⟨c, hc, hnw, rfl⟩
  rw [F_eq_famOf (M := chainModel C) (Q := Q) (N := N) (L := DrvT.triplesOf N) rfl] at hc
  obtain ⟨x, hx, rfl⟩ := hc
  have hxd : x ∈ dropWalls (DrvT.triplesOf N) := by
    refine mem_dropWalls.2 ⟨hx, fun hw => hnw ?_⟩
    exact ⟨_, (wall_shape hL hx hw).1⟩
  exact ⟨x, hxd, (h.toSet_rec hband hL' hxd).symm⟩

end

end Chazelle.Refinement
