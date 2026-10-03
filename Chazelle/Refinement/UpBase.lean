module

public import Chazelle.Refinement.L41Main
public import Chazelle.Refinement.Alg.Up
public import Chazelle.Core.UpPhaseOf

/-!
# Refinement of the up phase, part 1: tools

* `ChainStep`: `Alg.UpStep` with the submap of the chain given separately (`upStep_iff`), and
  its congruence in the table of the lower grades (`ChainStep.congr`);
* `upMergesUpTo`: the merges of the grades below `g`; `upMergesUpTo_succ`;
* `CellsD`: the submaps of the cells of the current grade (walking the back links);
* `L41LogH`: what the up phase needs of its Lemma 4.1 template (the log lemma of `l41S hook`).
-/

namespace Chazelle.Refinement

open Machine Machine.Stmt Programs Chazelle Chazelle.Core Chazelle.Core.L41 Chazelle.Core.Up

@[expose] public section

/-- **Processing chain `(g, i)`** with result `S` (`Alg.UpStep` with `T g i` replaced by `S`). -/
def ChainStep (Step : Alg.MergeEv → Prop) (Q : Polygon) (T : ℕ → ℕ → Set (Set Point))
    (g i : ℕ) (E : List Alg.MergeEv) (S : Set (Set Point)) : Prop :=
  if g < lemma41Start then
    E = [] ∧ Alg.ChainCanonical Q (gradeStart g i) (gradeLen Q.n g i) S (gradeGran g) 4
  else if 2 ^ (g - 1) < gradeLen Q.n g i then
    Alg.L41Run Step Q T g (gradeStart g i) (gradeLen Q.n g i) E S
  else
    E = [] ∧ S ⊆ T (g - 1) (2 * i) ∧
      Alg.ChainCanonical Q (gradeStart g i) (gradeLen Q.n g i) S (gradeGran g) 4

theorem upStep_iff {Step : Alg.MergeEv → Prop} {Q : Polygon} {T : ℕ → ℕ → Set (Set Point)}
    {g i : ℕ} {E : List Alg.MergeEv} :
    Alg.UpStep Step Q T g i E ↔ ChainStep Step Q T g i E (T g i) := Iff.rfl

theorem leaves_congr {T T' : ℕ → ℕ → Set (Set Point)} {lam a L : ℕ} (hl : 1 ≤ lam)
    (h : ∀ g i, g < lam → T' g i = T g i) : Alg.leaves T' lam a L = Alg.leaves T lam a L := by
  unfold Alg.leaves
  apply List.map_congr_left
  intro q hq
  rw [dyadicCover_eq] at hq
  have := (mem_cover a q hq).1
  rw [h _ _ (by omega)]

/-- `ChainStep` only reads the table below grade `g`. -/
theorem ChainStep.congr {Step : Alg.MergeEv → Prop} {Q : Polygon}
    {T T' : ℕ → ℕ → Set (Set Point)} {g i : ℕ} {E : List Alg.MergeEv} {S : Set (Set Point)}
    (hs : ChainStep Step Q T g i E S) (h : ∀ g' i', g' < g → T' g' i' = T g' i') :
    ChainStep Step Q T' g i E S := by
  unfold ChainStep at hs ⊢
  have h7 : lemma41Start = 7 := rfl
  split_ifs at hs ⊢ with h1 h2
  · exact hs
  · unfold Alg.L41Run at hs ⊢
    rw [leaves_congr (by omega) h]; exact hs
  · rw [h _ _ (by omega)]; exact hs

/-- The merges of the grades below `g` (grade by grade, chain by chain). -/
def upMergesUpTo (n g : ℕ) (E : ℕ → ℕ → List Alg.MergeEv) : List Alg.MergeEv :=
  (List.range g).flatMap fun g' => (List.range (gradeCount n g')).flatMap (E g')

theorem upMerges_eq (n : ℕ) (E : ℕ → ℕ → List Alg.MergeEv) :
    Alg.upMerges n E = upMergesUpTo n (topGrade n + 1) E := rfl

theorem upMergesUpTo_succ (n g : ℕ) (E : ℕ → ℕ → List Alg.MergeEv) (Eg : ℕ → List Alg.MergeEv) :
    upMergesUpTo n (g + 1) (fun g' => if g' = g then Eg else E g') =
      upMergesUpTo n g E ++ (List.range (gradeCount n g)).flatMap Eg := by
  unfold upMergesUpTo
  rw [List.range_succ, List.flatMap_append]
  congr 1
  · apply List.flatMap_congr
    intro x hx
    rw [List.mem_range] at hx
    simp [show x ≠ g by omega]
  · simp

theorem flatMap_range_succ (k : ℕ) (Eg : ℕ → List Alg.MergeEv) :
    (List.range (k + 1)).flatMap Eg = (List.range k).flatMap Eg ++ Eg k := by
  rw [List.range_succ, List.flatMap_append]; simp

/-- **The submaps of the cells** of the chains `< i` of grade `g` (cell `x` of chain `i - 1`,
back links at `x + 3`): the normal form of the cell of chain `i'` decodes to `Tg i'`. -/
def CellsD (P : Polygon) (g : ℕ) (Tg : ℕ → Set (Set Point)) (m : ℕ → ℕ) : ℕ → ℕ → Prop
  | _, 0 => True
  | x, i + 1 => NodeD P m (m (x + 1)) (gradeStart g i) (gradeLen P.n g i) (Tg i) ∧
      CellsD P g Tg m (m (x + 3)) i

end

end Chazelle.Refinement
