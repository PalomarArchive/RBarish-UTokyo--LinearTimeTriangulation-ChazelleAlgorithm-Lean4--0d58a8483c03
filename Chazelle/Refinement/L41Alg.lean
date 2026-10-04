module

public import Chazelle.Refinement.Alg.L41
public import Chazelle.Core.Lemma41Exec

/-!
# Refinement of Lemma 4.1, part 3: the model and the shapes of the program

* `greedyGrade_eq`, `dyadicCover_eq`: the greedy cover of the model is the program's `cover`;
* `Corr nodes ns`: the nodes of a level of the model and the shapes `(start, length, γ)` of the
  program have the same chains;
* `PairLevel.shape`: the next level of the model has the chains of `pairUp`;
* `PairLevel.append`, `PairLevel.one`: building a level pair by pair;
* `corr_leaves`: the leaves of the model have the shapes `leafShp`.
-/

namespace Chazelle.Refinement

open Chazelle Chazelle.Core Chazelle.Core.L41 Alg

@[expose] public section

/-! ## The cover -/

theorem greedyGrade_eq (lam b x : ℕ) : greedyGrade lam b x = nextG lam b x := by
  unfold greedyGrade nextG GradeOK
  congr 1

theorem dyadicCover_eq (lam b : ℕ) : ∀ x, dyadicCover lam b x = cover lam b x := by
  intro x
  induction x using cover_ind (b := b) with
  | h x ih =>
    by_cases hx : x < b
    · rw [dyadicCover, ite_eq_left hx, cover_of_lt hx, greedyGrade_eq,
        ih _ (step_lt hx)]
    · rw [dyadicCover, ite_eq_right hx, cover_of_ge (by omega)]

/-! ## Nodes and shapes -/

/-- The chain of a node. -/
def Node.sm (x : Node) : ℕ × ℕ := (x.s, x.m)

/-- The chain of a shape. -/
def shpSm (x : Shp) : ℕ × ℕ := (x.1, x.2.1)

/-- The node `k` of a level of the model. -/
def ndA (l : List Node) (k : ℕ) : Node := l.getD k ⟨0, 0, ∅⟩

/-- **The model's level and the program's shapes have the same chains.** -/
def Corr (l : List Node) (ns : List Shp) : Prop := l.map Node.sm = ns.map shpSm

theorem Corr.length {l : List Node} {ns : List Shp} (h : Corr l ns) : l.length = ns.length := by
  have := congrArg List.length h; simpa using this

theorem Corr.get {l : List Node} {ns : List Shp} (h : Corr l ns) {k : ℕ} (hk : k < ns.length) :
    (ndA l k).s = (nd ns k).1 ∧ (ndA l k).m = (nd ns k).2.1 := by
  have hk' : k < l.length := by rw [h.length]; exact hk
  have := congrArg (fun x => x[k]?) h
  simp only [List.getElem?_map, List.getElem?_eq_getElem hk, List.getElem?_eq_getElem hk',
    Option.map_some, Option.some.injEq] at this
  unfold ndA nd
  rw [List.getD_eq_getElem _ _ hk', List.getD_eq_getElem _ _ hk]
  simp only [Node.sm, shpSm, Prod.mk.injEq] at this
  exact this

/-- Merging the pairs of a list of chains. -/
def pairSm : List (ℕ × ℕ) → List (ℕ × ℕ)
  | a :: b :: rest => (a.1, a.2 + b.2) :: pairSm rest
  | l => l

theorem pairUp_sm : ∀ (ns : List Shp) (t : ℕ), (pairUp ns t).map shpSm = pairSm (ns.map shpSm)
  | [], _ => rfl
  | [_], _ => rfl
  | a :: b :: rest, t => by
    simp only [pairUp, List.map_cons, pairSm, pairUp_sm rest t]; rfl

theorem Alg.PairLevel.shape {Step : MergeEv → Prop} {Q : Polygon} {γ₀ γ : ℕ} {l evs l' }
    (h : PairLevel Step Q γ₀ γ l evs l') : l'.map Node.sm = pairSm (l.map Node.sm) := by
  induction h with
  | nil => rfl
  | carry x => rfl
  | pair e hm _ _ ih =>
    simp only [List.map_cons, pairSm, ih]; rfl

theorem Alg.PairLevel.corr {Step : MergeEv → Prop} {Q : Polygon} {γ₀ γ : ℕ} {l evs l'}
    {ns : List Shp} (h : PairLevel Step Q γ₀ γ l evs l') (hc : Corr l ns) (t : ℕ) :
    Corr l' (pairUp ns t) := by
  unfold Corr at hc ⊢
  rw [h.shape, hc, pairUp_sm]

theorem Alg.PairLevel.append {Step : MergeEv → Prop} {Q : Polygon} {γ₀ γ : ℕ} {xs evs outs}
    (h : PairLevel Step Q γ₀ γ xs evs outs) (he : xs.length % 2 = 0) {ys evs' outs'}
    (h' : PairLevel Step Q γ₀ γ ys evs' outs') :
    PairLevel Step Q γ₀ γ (xs ++ ys) (evs ++ evs') (outs ++ outs') := by
  induction h with
  | nil => simpa using h'
  | carry x => simp at he
  | pair e hm hs _ ih =>
    simp only [List.length_cons] at he
    exact .pair e hm hs (ih (by omega))

theorem Alg.PairLevel.one {Step : MergeEv → Prop} {Q : Polygon} {γ₀ γ : ℕ} {x y : Node}
    {e : MergeEv} (hm : IsMergeOf Q x y γ₀ γ e) (hs : Step e) :
    PairLevel Step Q γ₀ γ [x, y] [e] [⟨x.s, x.m + y.m, e.S'⟩] :=
  .pair e hm hs .nil

/-- The first `2 (p + 1)` nodes. -/
theorem take_two_succ {α : Type*} (l : List α) (p : ℕ) (d : α) (h : 2 * p + 1 < l.length) :
    l.take (2 * (p + 1)) = l.take (2 * p) ++ [l.getD (2 * p) d, l.getD (2 * p + 1) d] := by
  have hd : l.drop (2 * p) = l[2 * p] :: l[2 * p + 1] :: l.drop (2 * p + 2) := by
    rw [List.drop_eq_getElem_cons (i := 2 * p) (by omega),
      List.drop_eq_getElem_cons (i := 2 * p + 1) h]
  rw [show 2 * (p + 1) = 2 * p + 2 by ring, List.take_add, List.getD_eq_getElem _ _ (by omega),
    List.getD_eq_getElem _ _ h]
  simp only [List.append_cancel_left_eq]
  rw [hd]; rfl

/-! ## The leaves -/

theorem corr_leaves (T : ℕ → ℕ → Set (Set Point)) (lam a L : ℕ) :
    Corr (leaves T lam a L) (leafShp lam (a + L) a) := by
  unfold Corr leaves leafShp
  rw [dyadicCover_eq]
  simp [List.map_map, Function.comp_def, Node.sm, shpSm]

theorem ndA_leaves {T : ℕ → ℕ → Set (Set Point)} {lam a L k : ℕ}
    (hk : k < (cover lam (a + L) a).length) :
    ndA (leaves T lam a L) k =
      ⟨((cover lam (a + L) a).getD k (0, 0)).2, 2 ^ ((cover lam (a + L) a).getD k (0, 0)).1,
        T ((cover lam (a + L) a).getD k (0, 0)).1
          (((cover lam (a + L) a).getD k (0, 0)).2 / 2 ^ ((cover lam (a + L) a).getD k (0, 0)).1)⟩ := by
  unfold ndA leaves
  rw [dyadicCover_eq, List.getD_eq_getElem _ _ (by simpa using hk), List.getElem_map,
    List.getD_eq_getElem _ _ hk]

end

end Chazelle.Refinement
