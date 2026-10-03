module

public import Chazelle.Refinement.Alg.L41
public import Chazelle.Refinement.Alg.Merge

/-!
# The abstract model: the up phase (paper §4.1, p. 516)

*"For `λ = 0, 1, …, p`, in that order, we process grade `λ`, which means: (i) We compute a
canonical submap of `V(C)` for each chain `C` in that grade. (ii) We preprocess each canonical
submap for ray-shooting … This work can be done naively for the early grades …"* (p. 516).

The model, as implemented (deviations in `docs/hardening/refinement-design.md` §7):

* the curve `v₀ … v_{n-1}` of `Q` is not padded: chain `i` of grade `g` starts at edge
  `i 2^g` (`gradeStart`) and has `min (2^g, n - 1 - i 2^g)` edges (`gradeLen`); there are
  `gradeCount n g` chains of grade `g`, for `g = 0, …, p = ⌈log₂ (n - 1)⌉` (`topGrade`);
* the canonical granularity of grade `g` is `γ'_g = gradeGran g` (degree cap `4`);
* grade `g < 7` (`lemma41Start`): any `γ'_g`-canonical submap ("naively", brute force);
* grade `g ≥ 7`, chain of more than `2^{g-1}` edges: Lemma 4.1 (`L41Run`) from the grades `< g`;
* grade `g ≥ 7`, a short last chain (at most `2^{g-1}` edges, equal to its child `2i` of grade
  `g - 1`): granularity enforcement (§3.3) of the child's submap: a `γ'_g`-canonical subfamily.

The preprocessing for ray-shooting (ii) produces no submap and is not modelled.  The grade table
`T g i` is the family of the results; the merge sequence is the concatenation of the merge
sequences of the chains, grade by grade and chain by chain.
-/

namespace Chazelle.Refinement.Alg

open Chazelle Chazelle.Core

@[expose] public section

/-- **A canonical submap** of the chain `v_s … v_{s+m}` of `Q`: a `γ`-granular conformal
(degree `≤ D`) submap of it (p. 516, "canonical"; `Alg.Canonical`). -/
def ChainCanonical (Q : Polygon) (s m : ℕ) (S : Set (Set Point)) (γ D : ℕ) : Prop :=
  ∃ C : Chain, C.P = Q ∧ C.s = s ∧ C.m = m ∧ Canonical (chainModel C) Q S γ D

/-- **Processing chain `i` of grade `g`** (p. 516): the submap `T g i` and the merges `E` it
takes. -/
def UpStep (Step : MergeEv → Prop) (Q : Polygon) (T : ℕ → ℕ → Set (Set Point)) (g i : ℕ)
    (E : List MergeEv) : Prop :=
  if g < lemma41Start then
    E = [] ∧ ChainCanonical Q (gradeStart g i) (gradeLen Q.n g i) (T g i) (gradeGran g) 4
  else if 2 ^ (g - 1) < gradeLen Q.n g i then
    L41Run Step Q T g (gradeStart g i) (gradeLen Q.n g i) E (T g i)
  else
    E = [] ∧ T g i ⊆ T (g - 1) (2 * i) ∧
      ChainCanonical Q (gradeStart g i) (gradeLen Q.n g i) (T g i) (gradeGran g) 4

/-- **The merge sequence of the up phase** from the merges `E g i` of the chains: grade by
grade (`g = 0 … p`), chain by chain. -/
def upMerges (n : ℕ) (E : ℕ → ℕ → List MergeEv) : List MergeEv :=
  (List.range (topGrade n + 1)).flatMap fun g => (List.range (gradeCount n g)).flatMap (E g)

/-- **The up phase** (§4.1, p. 516) on `Q`: the grade table `T` and the merge sequence `evs`.
Its output is the submap `T p 0` of the top chain (`p = topGrade Q.n`). -/
def UpRun (Step : MergeEv → Prop) (Q : Polygon) (T : ℕ → ℕ → Set (Set Point))
    (evs : List MergeEv) : Prop :=
  ∃ E : ℕ → ℕ → List MergeEv,
    (∀ g i, g ≤ topGrade Q.n → i < gradeCount Q.n g → UpStep Step Q T g i (E g i)) ∧
      evs = upMerges Q.n E

/-- Every merge of a run of the up phase is a merge step. -/
theorem UpRun.forall_step {Step : MergeEv → Prop} {Q : Polygon} {T : ℕ → ℕ → Set (Set Point)}
    {evs : List MergeEv} (h : UpRun Step Q T evs) : ∀ e ∈ evs, Step e := by
  obtain ⟨E, hE, rfl⟩ := h
  intro e he
  simp only [upMerges, List.mem_flatMap, List.mem_range] at he
  obtain ⟨g, hg, i, hi, he⟩ := he
  have hs := hE g i (by omega) hi
  unfold UpStep at hs
  split_ifs at hs
  · rw [hs.1] at he; simp at he
  · exact hs.forall_step e he
  · rw [hs.1] at he; simp at he

end

end Chazelle.Refinement.Alg
