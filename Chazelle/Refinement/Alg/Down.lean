module

public import Chazelle.Refinement.Alg.DownRegion
public import Chazelle.Core.DownPhaseHostChain
public import Chazelle.Core.DownPhaseExtractCorr
public import Chazelle.Core.DownPhaseTransClip

/-!
# The abstract model: the down phase (paper §4.2, Lemma 4.2, pp. 518–520)

*"Now that we have canonical submaps for each chain in each grade … we are ready to refine the
canonical submap of `V(P)`.  This is done incrementally by going down the tree"* (p. 518).
Lemma 4.2's induction on `λ` (pp. 518–520), as implemented (deviations in
`docs/hardening/refinement-design.md` §7):

* **the transition**: the submap `S_top` of the top chain (the output of the up phase) gives the
  interior submap `Trans.pieces Q S_top` of `Q` (the pieces of its chords inside `Q`), at level
  `λ = p = topGrade n`;
* **the levels**: while `16 ≤ λ` and `n₀ ≤ n`, one level (`LevelRun`) at merge grade
  `μ = ⌈βλ⌉ + 11` (`nextGrade`) turns the current interior submap `S` into `S'`, and
  `λ := μ`:
  * for each region `R` of `S` (in some order, each once): the host `R*` (`HostFor`), the merges
    of its pieces along `R*` (`RegionRun`, piece target `γ₀ = 3 · 2^(⌈βμ⌉+10)`), giving a submap
    `S_R` of the host chain;
  * extraction: the chords of `S_R` meeting `R` (`Extract.kept`);
  * the tail (sorted normal forms and restoration rounds, §3.2): `S'` contains `S` and all
    extracted chords, is an interior chord family of degree `≤ 4`, and is
    `2^(⌈βμ⌉+12)`-semigranular (`LevelRestored`);
* **the base case** (`λ < 16` or `n < n₀`): the missing chords are added region by region by
  brute force; the output is the full interior visibility map.  It takes no merge.

`DownRun Step Q T n₀ S_top evs`: the merge sequence `evs` of the down phase (level by level,
region by region, piece by piece) for the table `T` of the up phase and the top submap `S_top`.
-/

namespace Chazelle.Refinement.Alg

open Chazelle Chazelle.Core

@[expose] public section

/-- **The next level** `⌈βλ⌉ + 11` (the merge grade of level `λ`; `= DrvR.nextLvl`). -/
noncomputable def nextGrade (lam : ℕ) : ℕ := Cost.ceilBeta lam + 11

/-- **The target granularity of the pieces** at merge grade `μ`: `3 · 2^(⌈βμ⌉+10)`. -/
noncomputable def lvGamma0 (μ : ℕ) : ℕ := 3 * 2 ^ (Cost.ceilBeta μ + 10)

open Classical in
/-- **A host of the region `R`** of the interior submap `S` (the curve `R*`, p. 519): a
well-formed host description whose polygon is simple, has interior `R` and boundary on
`∂Q ∪ ⋃ S`, has every vertex of the host polygon `DownHost.hostPoly Q S R` among its vertices,
and whose last edge (from the last host point back to the first, the edge left out of the chain
`C_R = ⟨H.poly Q, 0, #pts − 1⟩`) lies on a chord of `S` (an exit chord of `R`; the paper leaves
out a vertex, p. 519). -/
noncomputable def HostFor (Q : Polygon) (S : Set (Set Point)) (R : Set Point) (H : Host) : Prop :=
  HostWF Q.n H ∧ (H.poly Q).Simple ∧ (H.poly Q).filled \ (H.poly Q).boundary = R ∧
    (H.poly Q).boundary ⊆ Q.boundary ∪ ⋃₀ S ∧
    (∀ j, j < (DownHost.hostPoly Q S R).n →
      ∃ j', j' < (H.poly Q).n ∧ (H.poly Q).vtx j' = (DownHost.hostPoly Q S R).vtx j) ∧
    ∃ c ∈ S, Chazelle.segment ((H.poly Q).vtx ((H.poly Q).n - 1)) ((H.poly Q).vtx 0) ⊆ c

/-- The data of one region in a level: the region, its host, the submap of the host chain and
the merges that computed it. -/
structure RegionData where
  /-- The region. -/
  R : Set Point
  /-- Its host. -/
  H : Host
  /-- The submap of the host chain. -/
  S : Set (Set Point)
  /-- The merges of the region. -/
  evs : List MergeEv

/-- **The tail of a level** (restoration of conformality, §3.2): `S'` contains `S`, is an
interior chord family of degree `≤ 4`, and is `2^(⌈βμ⌉+12)`-semigranular; the chords added by the
restoration lie inside regions of `S` with more than `4` exit chords (§3.2 / Lemma 3.3). -/
def LevelRestored (Q : Polygon) (μ : ℕ) (S S' : Set (Set Point)) : Prop :=
  S ⊆ S' ∧ (interiorModel Q).ChordFamily Q S' ∧ (interiorModel Q).DegLe S' 4 ∧
    (interiorModel Q).Semigranular S' (2 ^ (Cost.ceilBeta μ + 12)) ∧
    ∀ c ∈ S', c ∉ S → ∃ R ∈ (interiorModel Q).regions S,
      4 < (interiorModel Q).deg S R ∧ c ∩ (interiorModel Q).D ⊆ R

/-- **One level** (the step of Lemma 4.2, pp. 519–520) at level `λ`, from the interior submap
`S`: the regions of `S` enumerated without repetition (`rs`, in the order of execution), for
each its host and its region run at merge grade `μ = nextGrade λ`, then the restoration of
`S ∪ ⋃_R kept(R, S_R)` to `S'`.  The merges are those of the regions, in order. -/
def LevelRun (Step : MergeEv → Prop) (Q : Polygon) (T : ℕ → ℕ → Set (Set Point)) (lam : ℕ)
    (S : Set (Set Point)) (evs : List MergeEv) (S' : Set (Set Point)) : Prop :=
  ∃ rs : List RegionData,
    (rs.map RegionData.R).Nodup ∧
    (∀ U, U ∈ rs.map RegionData.R ↔ U ∈ (interiorModel Q).regions S) ∧
    (∀ d ∈ rs, HostFor Q S d.R d.H ∧
      RegionRun Step Q T (nextGrade lam) (lvGamma0 (nextGrade lam)) d.H d.evs d.S) ∧
    evs = rs.flatMap RegionData.evs ∧
    LevelRestored Q (nextGrade lam) (S ∪ ⋃₀ ((fun d : RegionData => Extract.kept d.R d.S) '' {d | d ∈ rs}))
      S'

/-- **The levels** from level `λ` and the interior submap `S` (threshold `n₀`): stop when
`λ < 16` or `n < n₀` (then the base case, without merges), else one level and the levels from
`nextGrade λ`. -/
inductive Levels (Step : MergeEv → Prop) (Q : Polygon) (T : ℕ → ℕ → Set (Set Point)) (n₀ : ℕ) :
    ℕ → Set (Set Point) → List MergeEv → Prop
  /-- The base case: no merge. -/
  | stop {lam : ℕ} {S : Set (Set Point)} : ¬ (16 ≤ lam ∧ n₀ ≤ Q.n) → Levels Step Q T n₀ lam S []
  /-- One level, then the next ones. -/
  | step {lam : ℕ} {S S' : Set (Set Point)} {evs evs' : List MergeEv} : 16 ≤ lam → n₀ ≤ Q.n →
      LevelRun Step Q T lam S evs S' → Levels Step Q T n₀ (nextGrade lam) S' evs' →
      Levels Step Q T n₀ lam S (evs ++ evs')

/-- **The down phase** (§4.2) on `Q` with threshold `n₀`, from the table `T` of the up phase and
the submap `S_top` of the top chain: the transition to `Trans.pieces Q S_top` at level
`topGrade n`, then the levels; `evs` is its merge sequence. -/
def DownRun (Step : MergeEv → Prop) (Q : Polygon) (T : ℕ → ℕ → Set (Set Point)) (n₀ : ℕ)
    (Stop : Set (Set Point)) (evs : List MergeEv) : Prop :=
  Levels Step Q T n₀ (topGrade Q.n) (Trans.pieces Q Stop) evs

end

end Chazelle.Refinement.Alg

/-! ## Every merge of a down run is a merge of the model (`Step`) -/

namespace Chazelle.Refinement.Alg

open Chazelle Chazelle.Core

@[expose] public section

variable {Step : MergeEv → Prop} {Q : Polygon} {T : ℕ → ℕ → Set (Set Point)}

theorem LeafSrc.forall_step {a len : ℕ} {evs : List MergeEv} {S₀ : Set (Set Point)}
    (h : LeafSrc Step Q T a len evs S₀) : ∀ e ∈ evs, Step e := by
  unfold LeafSrc at h
  by_cases h65 : len < 65
  · rw [ite_eq_left h65] at h; rw [h.1]; simp
  · rw [ite_eq_right h65] at h; exact h.forall_step

theorem PieceRun.forall_step {H : Host} {γ₀ : ℕ} :
    ∀ {p : Piece} {evs : List MergeEv} {Sp : Set (Set Point)},
      PieceRun Step Q T H γ₀ p evs Sp → ∀ e ∈ evs, Step e
  | .conn _ _, _, _, h => by rw [h.1]; simp
  | .leaf _ _ _, _, _, ⟨_, hs, _⟩ => hs.forall_step

theorem PieceStep.forall_step {H : Host} {γ₀ : ℕ} {a a' : Option (Set (Set Point) × ℕ)}
    {p : Piece} {evs : List MergeEv} (h : PieceStep Step Q T H γ₀ a p evs a') :
    ∀ e ∈ evs, Step e := by
  cases h with
  | first hr => exact hr.forall_step
  | merge e hr _ hs =>
    intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · exact hr.forall_step x hx
    · rw [List.mem_singleton.1 hx]; exact hs

theorem AccSteps.forall_step {H : Host} {γ₀ : ℕ} {a a' : Option (Set (Set Point) × ℕ)}
    {ps : List Piece} {evs : List MergeEv} (h : AccSteps Step Q T H γ₀ a ps evs a') :
    ∀ e ∈ evs, Step e := by
  induction h with
  | nil => simp
  | cons hp _ ih =>
    intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · exact hp.forall_step x hx
    · exact ih x hx

theorem RegionRun.forall_step {μ γ₀ : ℕ} {H : Host} {evs : List MergeEv} {SR : Set (Set Point)}
    (h : RegionRun Step Q T μ γ₀ H evs SR) : ∀ e ∈ evs, Step e := by
  obtain ⟨_, h⟩ := h
  exact h.forall_step

theorem LevelRun.forall_step {lam : ℕ} {S S' : Set (Set Point)} {evs : List MergeEv}
    (h : LevelRun Step Q T lam S evs S') : ∀ e ∈ evs, Step e := by
  obtain ⟨rs, -, -, hrs, rfl, -⟩ := h
  intro x hx
  obtain ⟨d, hd, hx⟩ := List.mem_flatMap.1 hx
  exact (hrs d hd).2.forall_step x hx

theorem Levels.forall_step {n₀ lam : ℕ} {S : Set (Set Point)} {evs : List MergeEv}
    (h : Levels Step Q T n₀ lam S evs) : ∀ e ∈ evs, Step e := by
  induction h with
  | stop => simp
  | step _ _ hl _ ih =>
    intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · exact hl.forall_step x hx
    · exact ih x hx

/-- **Every merge of a down run satisfies `Step`.** -/
theorem DownRun.forall_step {n₀ : ℕ} {Stop : Set (Set Point)} {evs : List MergeEv}
    (h : DownRun Step Q T n₀ Stop evs) : ∀ e ∈ evs, Step e :=
  Levels.forall_step h

end

end Chazelle.Refinement.Alg
