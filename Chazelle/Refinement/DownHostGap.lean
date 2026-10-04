module

public import Chazelle.Core.DownPhaseMathHR1

/-!
# Refinement of the down phase: the left-out edge of a region host

The chain of the host `R*` of a region leaves out the last edge of the host polygon (from the last
host point back to the first).  `regHost_gap`: for the driver's host `DrvR.regHost li n N r` of
region `r` of `N = buildNF I Q L E`, this edge lies on a chord of the current submap
`S = N.F I Q` (an exit chord of the region: the walk-order points of the host start right after a
**chord gap**, `DownMath.walk_rep`).  This is the condition of `Alg.HostFor` that pins the rotation
of `R*` (review finding R4).
-/

namespace Chazelle.Refinement

open Set Chazelle Chazelle.Core Chazelle.Core.DownMath Chazelle.Core.DownHost
open BuildNF (buildNF)
open DrvR (walkItems regHost)

@[expose] public section

/-- A segment between two points of a horizontal segment lies in it. -/
theorem segment_subset_hseg {y a b : ℝ} {p q : Point} (hp : p ∈ Visibility.hseg y a b)
    (hq : q ∈ Visibility.hseg y a b) : Chazelle.segment p q ⊆ Visibility.hseg y a b := by
  rintro z ⟨t, ht0, ht1, rfl⟩
  obtain ⟨hp2, hpa, hpb⟩ := hp
  obtain ⟨hq2, hqa, hqb⟩ := hq
  refine ⟨?_, ?_, ?_⟩
  · simp only; rw [hp2, hq2]; ring
  · simp only; nlinarith
  · simp only; nlinarith

open Classical in
/-- **The left-out edge of the driver's host lies on a chord of the submap.** -/
theorem regHost_gap (P : Polygon) (L : List (ℕ × ℕ × ℕ)) (E : List ℕ) (reg : ℕ → Set Point)
    (r : ℕ) (hG : GoodEnv P) (hLne : L ≠ [])
    (hL : ChordTriplesOK (interiorModel (Qof P)) (Qof P) L)
    (hperm : E.Perm (List.range (2 * L.length)))
    (hsort : E.Pairwise (BuildNF.codeLe (interiorModel (Qof P)) (Qof P) L))
    (hregs : Restore.NFRegs (interiorModel (Qof P)) (Qof P)
      (buildNF (interiorModel (Qof P)) (Qof P) L E) reg)
    (hr : r < (buildNF (interiorModel (Qof P)) (Qof P) L E).nRegions) :
    ∃ c ∈ (buildNF (interiorModel (Qof P)) (Qof P) L E).F (interiorModel (Qof P)) (Qof P),
      Chazelle.segment
        (((regHost (decide (Mountain.LeftInside (Qof P))) (Qof P).n
          (buildNF (interiorModel (Qof P)) (Qof P) L E) r).poly (Qof P)).vtx
          (((regHost (decide (Mountain.LeftInside (Qof P))) (Qof P).n
            (buildNF (interiorModel (Qof P)) (Qof P) L E) r).poly (Qof P)).n - 1))
        (((regHost (decide (Mountain.LeftInside (Qof P))) (Qof P).n
          (buildNF (interiorModel (Qof P)) (Qof P) L E) r).poly (Qof P)).vtx 0) ⊆ c := by
  classical
  set Q := Qof P with hQdef
  set N := buildNF (interiorModel Q) Q L E with hNdef
  set S := N.F (interiorModel Q) Q with hSdef
  have hQ : Q.Simple := (shearInvariance (epsOf P) P).1 hG.1
  have hdh : DistinctHeights Q := (goodShear_epsOf hG.2).2.1
  have hK : 0 < L.length := List.length_pos_iff_exists_mem.2 (List.exists_mem_of_ne_nil _ hLne)
  have X : RegCtx Q L E reg r := ⟨hQ, hdh, hL, hperm, hsort, hK, hregs, hr⟩
  set li := decide (Mountain.LeftInside Q) with hlidef
  have hli : li = true ↔ Mountain.LeftInside Q := decide_eq_true_iff
  obtain ⟨i0, g, hrep, hlen, hgK, hgc, hgi, -⟩ := walk_rep X hli
  set WP := (walkItems li Q.n N r).flatMap (wpts li Q.n) with hWP
  have hN : IsNF (interiorModel Q) Q N := isNF_build hQ hL hperm hsort
  have hFam : (interiorModel Q).ChordFamily Q S := hN.1
  have hnc : N.nChords = L.length := nChords_build hQ hL hperm hsort
  have hne : S.Nonempty :=
    ⟨_, (chordPos_attach hN (show 0 < N.nChords by rw [hnc]; exact hK) (Or.inl rfl)).1⟩
  have hR : reg r ∈ (interiorModel Q).regions S := hregs.1.1 r hr
  set K := nk (interiorModel Q) S (reg r) with hKdef
  have h3 : 3 ≤ K := three_le_nk hQ hFam hne hR
  have hrep' : ∀ j, j < K → RepPt li Q S (reg r) ((i0 + j) % K) (WP.getD j (.vtx 0)) :=
    fun j hj => hrep j (by rw [hlen]; exact hj)
  have hrot : (⟨WP.map (SymPt.eval Q)⟩ : Polygon) = (hostPoly Q S (reg r)).rotate i0 :=
    poly_of_rep hQ hFam hne hR hli hdh hlen hrep'
  have hpts := regHost_pts li Q.n N r
  -- the two points of the chord gap
  obtain ⟨c, hc, p, p', t, t', ha, ha', hk1, hk2, -⟩ := hgc
  have hg1 : (g + 1) % K < K := Nat.mod_lt _ (by omega)
  have hv1 : (hostPoly Q S (reg r)).vtx g ∈ c := by
    rw [hostPoly_vtx hgK, hk1, hostPt_eq _ ha.2.1 ha.2.2.1]; exact ha.2.2.2.1
  have hv2 : (hostPoly Q S (reg r)).vtx ((g + 1) % K) ∈ c := by
    rw [hostPoly_vtx hg1, hk2, hostPt_eq _ ha'.2.1 ha'.2.2.1]; exact ha'.2.2.2.1
  obtain ⟨h, -, a, b, hcab⟩ := hFam.2.2 c hc
  rw [hcab] at hv1 hv2
  have hKn : (hostPoly Q S (reg r)).n = K := hostPoly_n
  have hlast : (i0 + (K - 1)) % K = g := by
    have h1 : (i0 + (K - 1)) % K = ((i0 % K) + (K - 1)) % K := by rw [Nat.mod_add_mod]
    rw [h1, ← hgi, Nat.mod_add_mod, show g + 1 + (K - 1) = g + K by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt hgK]
  have hfirst : (i0 + 0) % K = (g + 1) % K := by rw [Nat.add_zero, hgi]
  refine ⟨c, hc, ?_⟩
  rw [hcab]
  by_cases hLI : Mountain.LeftInside Q
  · have hl : li = true := hli.2 hLI
    rw [ite_eq_left hl] at hpts
    have hpoly : (regHost li Q.n N r).poly Q = (hostPoly Q S (reg r)).rotate i0 := by
      rw [← hrot]; unfold Host.poly; rw [hpts]
    rw [hpoly, Existence.n_rotate, hKn,
      Existence.vtx_rotate _ _ (by rw [hostPoly_n]; omega), Existence.vtx_rotate _ _ (by rw [hostPoly_n]; omega), hKn,
      hlast, hfirst]
    exact segment_subset_hseg hv1 hv2
  · have hl : li = false := by
      cases h' : li
      · rfl
      · exact absurd (hli.1 h') hLI
    rw [hl] at hpts
    simp only [Bool.false_eq_true, ite_false] at hpts
    rw [← hl] at hpts
    set P' := (regHost li Q.n N r).poly Q with hP'
    have hverts : P'.vertices = (WP.map (SymPt.eval Q)).reverse := by
      rw [hP']
      show ((regHost li Q.n N r).pts Q.n).map (SymPt.eval Q) = _
      rw [hpts, ← hWP, List.map_reverse]
    have hP'n : P'.n = K := by
      show P'.vertices.length = K
      rw [hverts, List.length_reverse, List.length_map, hlen]
    have hrn : ((hostPoly Q S (reg r)).rotate i0).n = K := by
      rw [Existence.n_rotate, hostPoly_n]
    have hP'v : ∀ k, k < K → P'.vtx k = ((hostPoly Q S (reg r)).rotate i0).vtx
        (((hostPoly Q S (reg r)).rotate i0).n - 1 - k) := by
      intro k hk
      rw [hrn, ← hrot]
      show P'.vertices.getD k (0, 0) = (WP.map (SymPt.eval Q)).getD (K - 1 - k) (0, 0)
      rw [hverts, List.getD_eq_getElem _ _ (by simp [hlen]; exact hk), List.getElem_reverse,
        List.getD_eq_getElem _ _ (by simp [hlen]; omega)]
      simp [hlen]
    rw [hP'n, hP'v _ (by omega), hP'v _ (by omega), hrn,
      show K - 1 - (K - 1) = 0 by omega, show K - 1 - 0 = K - 1 by omega,
      Existence.vtx_rotate _ _ (by rw [hostPoly_n]; omega), Existence.vtx_rotate _ _ (by rw [hostPoly_n]; omega), hKn,
      hlast, hfirst]
    exact segment_subset_hseg hv2 hv1

end

end Chazelle.Refinement
