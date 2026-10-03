module

public import Chazelle.Core.DownPhaseFrontier
public import Chazelle.Core.DownPhaseHostSimple

/-!
# Down-phase driver, X-R1 (part 1): which chain chords are kept

For a region `R` of a nonempty interior submap `S` of a simple polygon `Q`, with host polygon
`H = hostPoly Q S R` (simple, H1) and host chain `C = hostChain Q S R g`:

* `region_eq_intHost`: `R` is the interior of `H` (`R ⊆ int H`, the frontier of `R` lies on `∂H`,
  and `int H` is connected);
* `kept_iff_intAdm`: a horizontal chord of `C.dom` meets `R` iff it is a chord of the interior of
  `H` (`kept_chord` for `⇒`);
* `kept_iff_attach`: iff its left end is attached (side-aware) to the boundary walk of the interior
  of `H` (the walk axioms `ends` and `clean` of `interiorModel H`).

The last form is what the driver's RAM decides from the chain walk position of the record's left
end (design `docs/design-downphase-driver.md` §4.2 (f)).
-/

namespace Chazelle.Core

namespace DownDrv

@[expose] public section

open Set Filter Topology Metric
open Chazelle.Chain (SideAttach sidePt sideLeft IsHChordIn)
open Chazelle.Visibility (hseg)
open DownHost

variable {Q : Polygon} {S : Set (Set Point)} {R : Set Point} {g : ℕ}
  {h3 : 3 ≤ nk (interiorModel Q) S R}

/-- **The region is the interior of its host polygon.** -/
theorem region_eq_intHost (hQ : Q.Simple) (hFam : (interiorModel Q).ChordFamily Q S)
    (hne : S.Nonempty) (hR : R ∈ (interiorModel Q).regions S) :
    R = (hostPoly Q S R).filled \ (hostPoly Q S R).boundary := by
  have hH : (hostPoly Q S R).Simple := hostPts_simple hQ hFam hne hR
  have hMH : WalkAx (interiorModel (hostPoly Q S R)) := walkAx_interiorModel hH
  have hM : WalkAx (interiorModel Q) := walkAx_interiorModel hQ
  have hRo : IsOpen R := (hM.sys S hFam.2.1 hFam.1).regionsIn_open subset_rfl hR
  obtain ⟨z, hz⟩ := Chazelle.Chain.regionsIn_nonempty hR
  have hsub := region_sub_intHost hQ hFam hne hR
  refine Subset.antisymm hsub ?_
  have hpre : IsPreconnected ((hostPoly Q S R).filled \ (hostPoly Q S R).boundary) := hMH.preconn
  refine hpre.subset_of_closure_inter_subset hRo ⟨z, hsub hz, hz⟩ ?_
  rintro w ⟨hwc, hwH⟩
  by_contra hwR
  exact hwH.2 (frontier_sub_hostBd hQ hFam hne hR hwc hwR)

/-- **Kept iff a chord of the interior of the host polygon.** -/
theorem kept_iff_intAdm (hQ : Q.Simple) (hFam : (interiorModel Q).ChordFamily Q S)
    (hne : S.Nonempty) (hR : R ∈ (interiorModel Q).regions S)
    (hg : g < nk (interiorModel Q) S R) (hgc : ChordGap (interiorModel Q) S R g)
    {y a b : ℝ} (hc : IsHChordIn (hostChain Q S R g h3).dom y a b) :
    (hseg y a b ∩ R).Nonempty ↔ hseg y a b ∈ (interiorModel (hostPoly Q S R)).Adm := by
  have hReq := region_eq_intHost hQ hFam hne hR
  constructor
  · rintro ⟨z₀, hz₀, hz₀R⟩
    obtain ⟨hin, hla, hlb⟩ := kept_chord hQ hFam hne hR hg hgc hc hz₀ hz₀R
    have hsubQ := intHost_sub hQ hFam hne hR
    refine ⟨y, a, b, ⟨hc.lt, fun h => hla (hsubQ h), fun h => hlb (hsubQ h),
      fun x hxa hxb => ?_⟩, rfl⟩
    rw [← hReq]
    exact hin x hxa hxb
  · rintro ⟨y', a', b', hch, heq⟩
    have hab := hc.lt
    obtain ⟨rfl, rfl, rfl⟩ := Merge.hseg_inj hab.le heq
    refine ⟨((a + b) / 2, y), ⟨rfl, by linarith, by linarith⟩, ?_⟩
    rw [hReq]
    exact hch.open_mem _ (by linarith) (by linarith)

/-- The left endpoint of a horizontal segment written as a segment of two points is one of
them. -/
theorem left_end_of_segment {a' b' : Point} {y a b : ℝ} (hab : a < b) (hy : a'.2 = b'.2)
    (h : hseg y a b = Chazelle.segment a' b') : ((a, y) : Point) = a' ∨ ((a, y) : Point) = b' := by
  rw [Visibility.segment_horizontal_eq_hseg hy] at h
  obtain ⟨h1, h2, -⟩ := Merge.hseg_inj hab.le h
  rcases le_total a'.1 b'.1 with hl | hl
  · left; rw [min_eq_left hl] at h2; exact Prod.ext h2 h1
  · right; rw [min_eq_right hl] at h2; exact Prod.ext h2 (h1.trans hy)

/-- **Kept iff the left end is attached to the boundary walk of the interior of the host
polygon.** -/
theorem kept_iff_attach (hQ : Q.Simple) (hFam : (interiorModel Q).ChordFamily Q S)
    (hne : S.Nonempty) (hR : R ∈ (interiorModel Q).regions S)
    (hg : g < nk (interiorModel Q) S R) (hgc : ChordGap (interiorModel Q) S R g)
    {y a b : ℝ} (hc : IsHChordIn (hostChain Q S R g h3).dom y a b) :
    (hseg y a b ∩ R).Nonempty ↔ ∃ (p : ℕ) (t : ℝ),
      SideAttach (interiorWalk (hostPoly Q S R)) (hseg y a b) p t ∧
        sidePt (interiorWalk (hostPoly Q S R)) p t = ((a, y) : Point) := by
  have hH : (hostPoly Q S R).Simple := hostPts_simple hQ hFam hne hR
  have hMH : WalkAx (interiorModel (hostPoly Q S R)) := walkAx_interiorModel hH
  have hReq := region_eq_intHost hQ hFam hne hR
  have hab := hc.lt
  constructor
  · intro hk
    have hadm := (kept_iff_intAdm hQ hFam hne hR hg hgc hc).1 hk
    obtain ⟨a', b', -, hseg', hy, -, hEa, hEb⟩ := hMH.ends _ hadm
    rcases left_end_of_segment hab hy hseg' with e | e
    · obtain ⟨p, t, hA, hP⟩ := hEa.1
      exact ⟨p, t, hA, hP.trans e.symm⟩
    · obtain ⟨p, t, hA, hP⟩ := hEb.1
      exact ⟨p, t, hA, hP.trans e.symm⟩
  · rintro ⟨p, t, hA, hP⟩
    obtain ⟨hp, ht0, ht1, -, r, hr, hsec⟩ := hA
    obtain ⟨r', hr', hcl⟩ := hMH.clean p hp t ht0 ht1
    set ε := min (min r r') (b - a) / 2 with hε
    have hε0 : 0 < ε := by
      have : 0 < min (min r r') (b - a) := lt_min (lt_min hr hr') (by linarith)
      linarith
    have hε1 : ε < r := by
      have := min_le_left (min r r') (b - a); have := min_le_left r r'; linarith
    have hε2 : ε < r' := by
      have := min_le_left (min r r') (b - a); have := min_le_right r r'; linarith
    have hε3 : ε < b - a := by
      have := min_le_right (min r r') (b - a); linarith
    set x : Point := (a + ε, y) with hx
    have hxc : x ∈ hseg y a b := ⟨rfl, by simp [hx]; linarith, by simp [hx]; linarith⟩
    have hdist : dist x ((a, y) : Point) = ε := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      simp only [hx, add_sub_cancel_left, sub_self, abs_zero]
      rw [abs_of_pos hε0, max_eq_left hε0.le]
    have hxne : x ≠ sidePt (interiorWalk (hostPoly Q S R)) p t := by
      rw [hP]; intro h; have := congrArg Prod.fst h; simp [hx] at this; linarith
    have hleft := hsec x hxc hxne (by rw [hP, hdist]; exact hε1)
    have hxD : x ∈ (interiorModel (hostPoly Q S R)).D := by
      by_contra hxD
      exact hcl x (show dist x (sidePt (interiorWalk (hostPoly Q S R)) p t) < r' by
        rw [hP, hdist]; exact hε2) hxD hleft
    refine ⟨x, hxc, ?_⟩
    rw [hReq]
    exact hxD


/-- The horizontal direction to the right. -/
def eX : Point := (1, 0)

/-- **Kept iff the chord leaves its left end into the left sector of the host walk** (a sector
test of the direction `(1, 0)` at a position of the walk of the interior of `H` at the left end).
-/
theorem kept_iff_right (hQ : Q.Simple) (hFam : (interiorModel Q).ChordFamily Q S)
    (hne : S.Nonempty) (hR : R ∈ (interiorModel Q).regions S)
    (hg : g < nk (interiorModel Q) S R) (hgc : ChordGap (interiorModel Q) S R g)
    {y a b : ℝ} (hc : IsHChordIn (hostChain Q S R g h3).dom y a b) :
    (hseg y a b ∩ R).Nonempty ↔ ∃ (p : ℕ) (t : ℝ),
      p < (interiorWalk (hostPoly Q S R)).n ∧ 0 ≤ t ∧ t < 1 ∧
        sidePt (interiorWalk (hostPoly Q S R)) p t = ((a, y) : Point) ∧
        Chazelle.Chain.sideCcw
          (Chazelle.Chain.sideNext (interiorWalk (hostPoly Q S R)) p - ((a, y) : Point)) eX
          (Chazelle.Chain.sidePrev (interiorWalk (hostPoly Q S R)) p t - ((a, y) : Point)) := by
  rw [kept_iff_attach hQ hFam hne hR hg hgc hc]
  have hab := hc.lt
  set W := interiorWalk (hostPoly Q S R)
  have hdir : ∀ (p : ℕ) (t : ℝ), sidePt W p t = ((a, y) : Point) → ∀ x : Point, x ∈ hseg y a b →
      x ≠ ((a, y) : Point) → (sideLeft W p t x ↔
        Chazelle.Chain.sideCcw (Chazelle.Chain.sideNext W p - ((a, y) : Point)) eX
          (Chazelle.Chain.sidePrev W p t - ((a, y) : Point))) := by
    intro p t hP x hx hxne
    obtain ⟨hxy, hxa, -⟩ := hx
    have hxa' : a < x.1 := lt_of_le_of_ne hxa fun e => hxne (Prod.ext e.symm hxy)
    have hX : x - ((a, y) : Point) = (x.1 - a) • eX := by
      refine Prod.ext ?_ ?_
      · simp [eX]
      · simp [eX, hxy]
    unfold sideLeft Chazelle.Chain.sideLeftOf
    rw [hP, hX, Chazelle.Chain.sideCcw_smul (by linarith)]
  constructor
  · rintro ⟨p, t, hA, hP⟩
    obtain ⟨hp, ht0, ht1, -, r, hr, hsec⟩ := hA
    refine ⟨p, t, hp, ht0, ht1, hP, ?_⟩
    set ε := min r (b - a) / 2 with hε
    have hε0 : 0 < ε := by have : 0 < min r (b - a) := lt_min hr (by linarith); linarith
    have hε1 : ε < r := by have := min_le_left r (b - a); linarith
    have hε2 : ε < b - a := by have := min_le_right r (b - a); linarith
    have hxc : ((a + ε, y) : Point) ∈ hseg y a b := ⟨rfl, by simp; linarith, by simp; linarith⟩
    have hxne : ((a + ε, y) : Point) ≠ ((a, y) : Point) := by
      intro h; have := congrArg Prod.fst h; simp at this; linarith
    have hdist : dist ((a + ε, y) : Point) ((a, y) : Point) = ε := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      simp only [add_sub_cancel_left, sub_self, abs_zero]
      rw [abs_of_pos hε0, max_eq_left hε0.le]
    have := hsec _ hxc (by rw [hP]; exact hxne) (by rw [hP, hdist]; exact hε1)
    exact (hdir p t hP _ hxc hxne).1 this
  · rintro ⟨p, t, hp, ht0, ht1, hP, hccw⟩
    refine ⟨p, t, ⟨hp, ht0, ht1, by rw [hP]; exact ⟨rfl, le_rfl, hab.le⟩, 1, one_pos,
      fun x hx hxne _ => (hdir p t hP x hx (by rw [← hP]; exact hxne)).2 hccw⟩, hP⟩

end

end DownDrv

end Chazelle.Core
