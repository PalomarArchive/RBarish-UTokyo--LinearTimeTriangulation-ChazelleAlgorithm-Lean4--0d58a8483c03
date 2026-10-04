module

public import Chazelle.Refinement.Alg.MergeEv
public import Chazelle.Core.SpecMerge
public import Chazelle.Merge.Granularity
public import Chazelle.Core.RestoreRound

/-!
# The abstract model: one merge (paper Lemma 3.5, p. 501)

**Lemma 3.5.** *Given γ-canonical submaps of `V(C₁)` and `V(C₂)` (`C₁, C₂` two chains with one
common endpoint), a γ'-canonical submap of `V(C₁ ∪ C₂)` can be computed* (for `γ' ≥ γ`), in three
steps (§3.2–§3.3, pp. 501–511):

1. **Fusion** (Lemma 3.1, pp. 501–507): the chords of `C = C₁ ∪ C₂` seen from the endpoints of the
   chords of the two submaps, and the chords at the shared vertex (`Merge.Junction.fusion`).  As
   implemented, the **glue chords** (`glueChords`: the vertex chords of `C` at the tops of `C₁`
   and `C₂`, and the cap chord at the shared vertex) are added, and the fusion of
   γ₀-semigranular submaps is `(γ₀ + fuseLoss)`-semigranular (`fuseLoss = 1`; design §7: the chain
   model has no null-length chords, finding D1).
2. **Conformality restoration** (Lemmas 3.2–3.4, pp. 507–510): chords are **added** until every
   region has at most `D` exit chords; the semigranularity is kept.
3. **Granularity enforcement** (§3.3, pp. 510–511): chords are **removed** until the submap is
   γ-granular (condition (ii) of p. 496), keeping the degree cap.

The degree cap `D ≥ 4` generalizes the paper's conformality (`D = 4`, p. 495) to the host curves of
the down phase, whose full map has degree `≤ D` (design §7).

Everything here is set-level: submaps are chord families `Set (Set Point)` of the chain models
(`chainModel`), with the notions of `Core.SpecBase` (`ChordFamily`, `DegLe`, `Semigranular`,
`Granular`), all transcribed from §2 of the paper.
-/

namespace Chazelle.Refinement.Alg

open Chazelle Chazelle.Core

@[expose] public section

/-- **A canonical submap** (set level; p. 496, "γ-granular" and "conformal", with the degree cap
`D` in place of `4`): a finite family of admissible chords of the model whose regions have at most
`D` exit chords and which is γ-granular (every region has weight `≤ γ`, condition (i), and no tree
edge at a node of degree `< 3` can be contracted without exceeding `γ`, condition (ii)). -/
def Canonical (M : Model) (Q : Polygon) (S : Set (Set Point)) (γ D : ℕ) : Prop :=
  M.ChordFamily Q S ∧ M.DegLe S D ∧ M.Granular S γ

/-- **The fusion with glue chords** of `S₁ ⊆ V(C₁)` and `S₂ ⊆ V(C₂)`, a family of chords of
`V(C₁ ∪ C₂)` (Lemma 3.1, p. 501; glue chords: design §7). -/
def fuse (J : Merge.Junction) (S₁ S₂ : Set (Set Point)) : Set (Set Point) :=
  J.fusion S₁ S₂ ∪ glueChords J

/-- **One round of conformality restoration** (Lemmas 3.2–3.4, pp. 507–510, in the round form of
the implementation, `Core/RestoreRound.lean`): the chords `E` added to the submap `S` are new
admissible chords, one for each region `R` of `S` with more than `D` exit chords and no other, each
splitting its region *well* (`Restore.SplitsWell`, Lemmas 3.2–3.3: the chord lies in `R` and each
of the two parts of `R` keeps at least two exit chords of `R`). -/
def RestoreRound (M : Model) (D : ℕ) (S E : Set (Set Point)) : Prop :=
  Restore.RoundData M S E ∧
    (∀ e ∈ E, ∃ R ∈ Chain.regionsIn M.D S, D < (Merge.exitsIn M.D S R).ncard ∧
      Restore.SplitsWell M S R e) ∧
    (∀ R ∈ Chain.regionsIn M.D S, D < (Merge.exitsIn M.D S R).ncard →
      ∃ e ∈ E, Restore.SplitsWell M S R e)

/-- **Conformality restoration by rounds** (Lemma 3.4, p. 510): `T` is reached from `F` by
successive rounds (`RestoreRound`). -/
inductive RestoreRounds (M : Model) (D : ℕ) (F : Set (Set Point)) : Set (Set Point) → Prop
  /-- No round. -/
  | refl : RestoreRounds M D F F
  /-- One more round. -/
  | step {S E : Set (Set Point)} : RestoreRounds M D F S → RestoreRound M D S E →
      RestoreRounds M D F (S ∪ E)

/-- Restoration only adds chords. -/
theorem RestoreRounds.subset {M : Model} {D : ℕ} {F T : Set (Set Point)}
    (h : RestoreRounds M D F T) : F ⊆ T := by
  induction h with
  | refl => exact subset_rfl
  | step _ _ ih => exact ih.trans Set.subset_union_left

/-- **Conformality restoration** (Lemmas 3.2–3.4, pp. 507–510): `T` is obtained from the fusion
`F` by adding chords (`F ⊆ T`); it is a family of admissible chords of the union whose regions
have at most `D` exit chords and weight at most `γ`; it is reached from `F` by rounds of
splittings of the regions of degree `> D` (`RestoreRounds`).  As implemented, restoration runs
`d₀ + 1` rounds (`d₀` a degree bound of `F`), each splitting every region of degree `> D` by one
chord, so it at most doubles the number of chords per round: `|T| ≤ 2^(d₀+1) (|F| + 1)` (the bound of
`RestoreSpec`, with the driver's `cR d₀ D = 2^(d₀+1)`, `Core/RestoreDrvMain.lean`). -/
def Restored (Q : Polygon) (J : Merge.Junction) (F T : Set (Set Point)) (γ D : ℕ) : Prop :=
  F ⊆ T ∧ (chainModel J.whole).ChordFamily Q T ∧ (chainModel J.whole).DegLe T D ∧
    (chainModel J.whole).Semigranular T γ ∧
    (∃ d₀, (chainModel J.whole).DegLe F d₀ ∧ T.ncard ≤ 2 ^ (d₀ + 1) * (F.ncard + 1)) ∧
    RestoreRounds (chainModel J.whole) D F T

/-- **The contraction rule of granularity enforcement** (§3.3, p. 510; condition (ii) of
p. 496): `S'` is reached from `T` by removing chords one at a time, each removed chord `c` being
*removable* in the current submap `S` (`Merge.Removable`): `c` separates two regions `U ≠ V` of
`S`, one of which has fewer than `3` exit chords (a node of degree `< 3` of the tree of `S`), and
the region of `S \ {c}` obtained by merging them has weight at most `γ` (the contraction keeps
the submap γ-semigranular). -/
inductive Contracts (M : Model) (γ : ℕ) (T : Set (Set Point)) : Set (Set Point) → Prop
  /-- No removal. -/
  | refl : Contracts M γ T T
  /-- Remove one removable chord. -/
  | step {S : Set (Set Point)} {c : Set Point} : Contracts M γ T S →
      Merge.Removable M.D M.weight γ S c → Contracts M γ T (S \ {c})

/-- Contraction only removes chords. -/
theorem Contracts.subset {M : Model} {γ : ℕ} {T S : Set (Set Point)} (h : Contracts M γ T S) :
    S ⊆ T := by
  induction h with
  | refl => exact subset_rfl
  | step _ _ ih => exact Set.sdiff_subset.trans ih

/-- **Granularity enforcement** (§3.3, pp. 510–511): `S'` is obtained from `T` by successive
removals of removable chords (`Contracts`, the paper's contraction rule), and is a γ-canonical
submap of the union with degree cap `D` (no chord is removable any more, and the degrees stay
`≤ D`). -/
def Enforced (Q : Polygon) (J : Merge.Junction) (T S' : Set (Set Point)) (γ D : ℕ) : Prop :=
  S' ⊆ T ∧ Canonical (chainModel J.whole) Q S' γ D ∧ Contracts (chainModel J.whole) γ T S'

/-- **The hypotheses of a merge** (Lemma 3.5): the degree cap is at least `4` and bounds the full
map of the union (so that restoration is possible, Lemma 3.3 and p. 493); the target leaves room
for the loss of the fusion (`γ₀ + fuseLoss ≤ γ`); the inputs are canonical submaps of the left and
right chains with granularities at most `γ₀` and cap `D` (the paper's Lemma 3.5 takes both at the
same `γ`; the bound `γ₀` makes it symmetric, design §7). -/
def MergeIn (Q : Polygon) (J : Merge.Junction) (S₁ S₂ : Set (Set Point)) (γ₀ γ D : ℕ) : Prop :=
  4 ≤ D ∧ (chainModel J.whole).FullDegLe Q D ∧ γ₀ + fuseLoss ≤ γ ∧
    (∃ γ₁, γ₁ ≤ γ₀ ∧ Canonical (chainModel J.left) Q S₁ γ₁ D) ∧
    (∃ γ₂, γ₂ ≤ γ₀ ∧ Canonical (chainModel J.right) Q S₂ γ₂ D)

/-- **One merge** (Lemma 3.5, p. 501, as implemented): under the hypotheses `MergeIn`, the result
`S'` is obtained from the fusion with glue chords `fuse J S₁ S₂` by conformality restoration (to an
intermediate `T`, `(γ₀ + fuseLoss)`-semigranular with cap `D`) and then granularity enforcement
(γ-canonical with cap `D`). -/
def MergeStep (Q : Polygon) (J : Merge.Junction) (S₁ S₂ : Set (Set Point)) (γ₀ γ D : ℕ)
    (S' : Set (Set Point)) : Prop :=
  MergeIn Q J S₁ S₂ γ₀ γ D ∧
    ∃ T, Restored Q J (fuse J S₁ S₂) T (γ₀ + fuseLoss) D ∧ Enforced Q J T S' γ D

/-- **A valid merge event** of the model on the polygon `Q`. -/
def MergeEv.Valid (Q : Polygon) (e : MergeEv) : Prop :=
  MergeStep Q e.J e.S₁ e.S₂ e.γ₀ e.γ e.D e.S'

/-- The result of a merge is a canonical submap of the union. -/
theorem MergeStep.canonical {Q : Polygon} {J : Merge.Junction} {S₁ S₂ : Set (Set Point)}
    {γ₀ γ D : ℕ} {S' : Set (Set Point)} (h : MergeStep Q J S₁ S₂ γ₀ γ D S') :
    Canonical (chainModel J.whole) Q S' γ D := by
  obtain ⟨-, T, -, -, h, -⟩ := h
  exact h

/-- The result of a merge lies between nothing and the restored fusion: every chord of the result
is a chord of some conformal refinement of the fusion. -/
theorem MergeStep.sandwich {Q : Polygon} {J : Merge.Junction} {S₁ S₂ : Set (Set Point)}
    {γ₀ γ D : ℕ} {S' : Set (Set Point)} (h : MergeStep Q J S₁ S₂ γ₀ γ D S') :
    ∃ T, fuse J S₁ S₂ ⊆ T ∧ S' ⊆ T := by
  obtain ⟨-, T, ⟨hF, -⟩, hS, -⟩ := h
  exact ⟨T, hF, hS⟩

end

end Chazelle.Refinement.Alg
