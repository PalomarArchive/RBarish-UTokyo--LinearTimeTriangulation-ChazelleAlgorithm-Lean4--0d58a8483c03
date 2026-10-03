module

public import Chazelle.Refinement.Alg.MergeEv
public import Chazelle.Core.SpecPhases

/-!
# The abstract model: Lemma 4.1 (paper p. 517)

**Lemma 4.1.** *Suppose that all grades less than `λ` have been processed.  Then, given any
portion `D` of `P` of the form `v_a, …, v_b`, where `2^{λ-1} < b - a ≤ 2^λ`, we can compute a
canonical submap of `V(D)` …*  The proof (pp. 517–518): partition `D` into `j ≤ 2λ` chains
`D₁, …, D_j` of grades `< λ`; their canonical submaps `S_i` are in the table of the processed
grades; merge the `S_i` pairwise along a balanced binary tree with Lemma 3.5.

The model, as implemented (deviations in `docs/hardening/refinement-design.md` §7):

* `greedyGrade`, `dyadicCover`: the partition of `v_a … v_b` is the **greedy dyadic cover**: at
  the current position `x`, the largest grade `g < λ` with `2^g ∣ x` and `x + 2^g ≤ b`; the piece
  is the table chain `x / 2^g` of grade `g`.
* `leaves`: the pieces with their table submaps `T g (x / 2^g)`.
* `PairLevel`: one level of the merge tree: nodes `2q` and `2q + 1` are merged (left to right),
  an odd last node is carried to the next level unchanged.
* `levelTarget`: the target granularity of the merges of a level of `j` nodes with input bound
  `γ₀`: the final granularity `γ'_λ` when `j ≤ 2` (the last merge), `γ₀ + 1` otherwise.  The
  degree cap is `4` throughout; the leaves have the bound `γ'_{λ-1}`.  (The paper resets the
  `S_i` to `γ = 2^⌈βλ⌉` first; here the granularity is raised by one per level, absorbed in the
  revised schedule `gradeGran`.)
* `Tree`: levels until one node is left; `L41Run`: the whole of Lemma 4.1 for the portion
  `v_a … v_{a+L}`: its merge sequence (in the order of execution) and its result.

The merges are abstract: `Step : MergeEv → Prop` says what a merge computes (instantiated with
`MergeEv.Valid Q`, Lemma 3.5, in `Alg/Merge.lean`).  Everything else (which chains, in which
order, with which inputs and parameters) is determined by `λ, a, L`, the table and the results
of the earlier merges.
-/

namespace Chazelle.Refinement.Alg

open Chazelle Chazelle.Core

@[expose] public section

/-! ## The greedy dyadic cover -/

/-- **The greedy grade** at position `x` (proof of Lemma 4.1, p. 517): the largest `g ≤ λ - 1`
with `2^g ∣ x` and `x + 2^g ≤ b`. -/
def greedyGrade (lam b x : ℕ) : ℕ := Nat.findGreatest (fun g => 2 ^ g ∣ x ∧ x + 2 ^ g ≤ b) (lam - 1)

/-- **The greedy dyadic cover** of `v_x … v_b` (p. 517: "partition `D` into chains of grades
`< λ`"): the list of its pieces `(grade g, start x)`, from left to right; the piece `(g, x)` is
the chain `x / 2^g` of grade `g`. -/
def dyadicCover (lam b x : ℕ) : List (ℕ × ℕ) :=
  if x < b then (greedyGrade lam b x, x) :: dyadicCover lam b (x + 2 ^ greedyGrade lam b x)
  else []
termination_by b - x
decreasing_by have := Nat.one_le_two_pow (n := greedyGrade lam b x); omega

/-! ## Nodes and levels of the merge tree -/

/-- A node of the merge tree: the chain `v_s … v_{s+m}` of the polygon and its submap. -/
structure Node where
  /-- The first edge of the chain. -/
  s : ℕ
  /-- The number of edges of the chain. -/
  m : ℕ
  /-- The submap (a chord family). -/
  S : Set (Set Point)

/-- **The leaves** of Lemma 4.1 for the portion `v_a … v_{a+L}`: the pieces of the greedy cover
with the table submaps `T g i` (grade `g`, chain `i`) of the processed grades. -/
noncomputable def leaves (T : ℕ → ℕ → Set (Set Point)) (lam a L : ℕ) : List Node :=
  (dyadicCover lam (a + L) a).map fun q => ⟨q.2, 2 ^ q.1, T q.1 (q.2 / 2 ^ q.1)⟩

/-- **The target granularity** of the merges of a level of `j` nodes with input bound `γ₀`: the
final granularity `Gλ` for the last merge (`j ≤ 2`), `γ₀ + 1` otherwise. -/
def levelTarget (Gl j γ₀ : ℕ) : ℕ := if j < 3 then Gl else γ₀ + 1

/-- **The merge of two adjacent nodes** `x`, `y` as an event: the junction of their chains (in
`Q`), their submaps as inputs, the bound `γ₀`, the target `γ` and the degree cap `4`. -/
def IsMergeOf (Q : Polygon) (x y : Node) (γ₀ γ : ℕ) (e : MergeEv) : Prop :=
  e.J.P = Q ∧ e.J.s = x.s ∧ e.J.m₁ = x.m ∧ e.J.m₂ = y.m ∧ e.S₁ = x.S ∧ e.S₂ = y.S ∧
    e.γ₀ = γ₀ ∧ e.γ = γ ∧ e.D = 4

/-- **One level of the merge tree** (input bound `γ₀`, target `γ`): the nodes `2q, 2q + 1` are
merged, from left to right (events `evs`, in this order); an odd last node is carried.  The
next level `ns'` holds the merged nodes (the union chains with the merge results). -/
inductive PairLevel (Step : MergeEv → Prop) (Q : Polygon) (γ₀ γ : ℕ) :
    List Node → List MergeEv → List Node → Prop
  /-- No node left. -/
  | nil : PairLevel Step Q γ₀ γ [] [] []
  /-- An odd last node is carried. -/
  | carry (x : Node) : PairLevel Step Q γ₀ γ [x] [] [x]
  /-- The first two nodes are merged by the event `e`. -/
  | pair {x y : Node} {rest ns' : List Node} {evs : List MergeEv} (e : MergeEv) :
      IsMergeOf Q x y γ₀ γ e → Step e → PairLevel Step Q γ₀ γ rest evs ns' →
      PairLevel Step Q γ₀ γ (x :: y :: rest) (e :: evs) (⟨x.s, x.m + y.m, e.S'⟩ :: ns')

/-- **The merge tree** from a level `ns` with input bound `γ₀` (final granularity `Gl`): levels
until a single node `r` is left; `evs` is the sequence of merges, level by level. -/
inductive Tree (Step : MergeEv → Prop) (Q : Polygon) (Gl : ℕ) :
    ℕ → List Node → List MergeEv → Node → Prop
  /-- One node left: the root. -/
  | root {γ₀ : ℕ} (r : Node) : Tree Step Q Gl γ₀ [r] [] r
  /-- A level, then the tree of the next level. -/
  | level {γ₀ : ℕ} {ns ns' : List Node} {evs evs' : List MergeEv} {r : Node} :
      2 ≤ ns.length →
      PairLevel Step Q γ₀ (levelTarget Gl ns.length γ₀) ns evs ns' →
      Tree Step Q Gl (levelTarget Gl ns.length γ₀) ns' evs' r →
      Tree Step Q Gl γ₀ ns (evs ++ evs') r

/-- **Lemma 4.1** (p. 517) for the portion `v_a … v_{a+L}` of `Q` at grade `λ`, from the table
`T` of the processed grades: the merge sequence `evs` and the result `S` (the submap of the
root).  The leaves have the bound `γ'_{λ-1}` (`gradeGran`), the root the granularity `γ'_λ`. -/
def L41Run (Step : MergeEv → Prop) (Q : Polygon) (T : ℕ → ℕ → Set (Set Point)) (lam a L : ℕ)
    (evs : List MergeEv) (S : Set (Set Point)) : Prop :=
  ∃ r : Node, Tree Step Q (gradeGran lam) (gradeGran (lam - 1)) (leaves T lam a L) evs r ∧
    r.S = S

/-! ## Every merge of a run is a merge step -/

theorem PairLevel.forall_step {Step : MergeEv → Prop} {Q : Polygon} {γ₀ γ : ℕ}
    {ns ns' : List Node} {evs : List MergeEv} (h : PairLevel Step Q γ₀ γ ns evs ns') :
    ∀ e ∈ evs, Step e := by
  induction h with
  | nil => simp
  | carry x => simp
  | pair e _ hs _ ih =>
    intro e' he'
    rcases List.mem_cons.mp he' with rfl | he'
    · exact hs
    · exact ih e' he'

theorem Tree.forall_step {Step : MergeEv → Prop} {Q : Polygon} {Gl γ₀ : ℕ} {ns : List Node}
    {evs : List MergeEv} {r : Node} (h : Tree Step Q Gl γ₀ ns evs r) : ∀ e ∈ evs, Step e := by
  induction h with
  | root r => simp
  | level _ hl _ ih =>
    intro e he
    rcases List.mem_append.mp he with he | he
    · exact hl.forall_step e he
    · exact ih e he

theorem L41Run.forall_step {Step : MergeEv → Prop} {Q : Polygon} {T : ℕ → ℕ → Set (Set Point)}
    {lam a L : ℕ} {evs : List MergeEv} {S : Set (Set Point)} (h : L41Run Step Q T lam a L evs S) :
    ∀ e ∈ evs, Step e := by
  obtain ⟨r, ht, -⟩ := h
  exact ht.forall_step

end

end Chazelle.Refinement.Alg
