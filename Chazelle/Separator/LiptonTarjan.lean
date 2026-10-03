module

public import Chazelle.Separator.CycleSeparator
public import Chazelle.Separator.Operations
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Order.Interval.Finset.Nat

/-!
# The Lipton–Tarjan planar separator theorem (planar separators, part 4)

**Theorem** (`planar_separator`).  Let `M` be a planar map with vertex set `V` (`μ = |V|`) and
vertex weights `w : V → ℕ` of total `W`.  Then `V = A ⊔ B ⊔ S` with no edge of `M` between `A` and
`B`, `3·w(A) ≤ 2W`, `3·w(B) ≤ 2W` and `|S|² ≤ 32 μ` (i.e. `|S| ≤ 4√2·√μ`).
`planar_separator_card` is the unweighted form (`|A|, |B| ≤ 2μ/3`), stated for the underlying
simple graph.

Proof (Lipton–Tarjan, organised so that no contraction or deletion is needed):

1. BFS levels `lev = dist + 1` from a root (`exists_bfsTree`); every edge joins levels differing
   by at most one.
2. `exists_levels`: a median level `l₁`, a level `l₀ ≤ l₁` and a level `l₂ > l₁` with
   `|L_{l₀}| + |L_{l₂}| + 3 (l₂ - l₀ - 1) ≤ 4 (t + t')`, `t² + t'² ≤ μ` (pigeonhole in windows of
   `√k` levels below and `√(μ-k)` levels above `l₁`); the parts below `l₀` and above `l₂` have
   weight `≤ W/2`.
3. Triangulate the whole map (`exists_triangulation`, same vertices, faces of degree `≤ 3`); the
   BFS tree of `M` is still a spanning tree of the triangulation.
4. Apply the face separator (`exists_face_separator`) to the triangulation with the weights
   restricted to the middle levels `l₀ < lev < l₂`; its separator meets the middle levels in at
   most `3 (l₂ - l₀ - 1)` vertices (three root paths).
5. `S = L_{l₀} ∪ L_{l₂} ∪ (sepSet f ∩ middle)`; the groups (below `l₀`, above `l₂`, and the middle
   label classes) have weight `≤ W/2` and no edges between them; pack them into `A`, `B`
   (`exists_partition_of_labeling`).

`planar_separator_graph`: the same for any simple graph `G ≤ M.graph` on the vertices of `M`.

The recursive decomposition into clusters (Chazelle's `D*`, `|D*| = O(μ^{2/3})`) is in
`Clusters.lean`.  Not formalized: the linear-time algorithm.
-/

namespace Chazelle.Separator

@[expose] public section

open Equiv Finset

/-! ### Choosing the levels -/

section Levels

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
/-- Pigeonhole: among `t + 1` levels holding fewer than `(t+1)²` vertices, one holds at most `t`. -/
theorem exists_level_small (lev : V → ℕ) (I : Finset ℕ) (t : ℕ) (hI : I.card = t + 1)
    (hcount : (Finset.univ.filter (fun v => lev v ∈ I)).card < (t + 1) ^ 2) :
    ∃ l ∈ I, (Finset.univ.filter (fun v => lev v = l)).card ≤ t := by
  by_contra h
  push Not at h
  have hsum : (Finset.univ.filter (fun v => lev v ∈ I)).card =
      ∑ l ∈ I, (Finset.univ.filter (fun v => lev v = l)).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := lev) (t := I)
      (s := Finset.univ.filter (fun v => lev v ∈ I))
      (by intro v hv; simp only [Finset.coe_filter, Finset.mem_univ, true_and,
        Set.mem_ofPred_eq] at hv; exact hv)]
    refine Finset.sum_congr rfl (fun l hl => ?_)
    congr 1
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨_, h⟩; exact h
    · intro h; exact ⟨h ▸ hl, h⟩
  have : (t + 1) * (t + 1) ≤ ∑ l ∈ I, (Finset.univ.filter (fun v => lev v = l)).card := by
    calc (t + 1) * (t + 1) = ∑ _l ∈ I, (t + 1) := by rw [Finset.sum_const, hI, smul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum (fun l hl => h l hl)
  rw [← hsum] at this
  rw [pow_two] at hcount
  omega

omit [DecidableEq V] in
/-- **Choice of the levels** `l₀ < l₂` around the median level. -/
theorem exists_levels (lev : V → ℕ) (hlev : ∀ v, 1 ≤ lev v) (w : V → ℕ) :
    ∃ l0 l2 t t' : ℕ, l0 < l2 ∧
      2 * ∑ v ∈ Finset.univ.filter (fun v => lev v < l0), w v ≤ ∑ v, w v ∧
      2 * ∑ v ∈ Finset.univ.filter (fun v => l2 < lev v), w v ≤ ∑ v, w v ∧
      (Finset.univ.filter (fun v => lev v = l0)).card +
        (Finset.univ.filter (fun v => lev v = l2)).card + 3 * (l2 - l0 - 1) ≤ 4 * t + 4 * t' ∧
      t ^ 2 + t' ^ 2 ≤ Fintype.card V := by
  classical
  set W := ∑ v, w v
  set cum : ℕ → ℕ := fun l => ∑ v ∈ Finset.univ.filter (fun v => lev v ≤ l), w v
  have hex : ∃ l, W ≤ 2 * cum l := by
    refine ⟨Finset.univ.sup lev, ?_⟩
    have : cum (Finset.univ.sup lev) = W := by
      simp only [cum, W]
      rw [Finset.filter_true_of_mem (fun v _ => Finset.le_sup (Finset.mem_univ v))]
    omega
  set l1 := Nat.find hex
  have hl1 : W ≤ 2 * cum l1 := Nat.find_spec hex
  -- weight strictly below `l₁` and above `l₁`
  have hlow : 2 * ∑ v ∈ Finset.univ.filter (fun v => lev v < l1), w v ≤ W := by
    rcases Nat.eq_zero_or_pos l1 with h0 | hpos
    · rw [h0]; simp
    · have hmin := Nat.find_min hex (show l1 - 1 < l1 by omega)
      have : Finset.univ.filter (fun v => lev v < l1) =
          Finset.univ.filter (fun v => lev v ≤ l1 - 1) := by
        ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
      rw [this]
      simp only [cum, not_le] at hmin
      omega
  have hhigh : 2 * ∑ v ∈ Finset.univ.filter (fun v => l1 < lev v), w v ≤ W := by
    have := Finset.sum_filter_add_sum_filter_not Finset.univ (fun v => lev v ≤ l1) w
    have h2 : Finset.univ.filter (fun v => ¬ lev v ≤ l1) =
        Finset.univ.filter (fun v => l1 < lev v) := by
      ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le]
    rw [h2] at this
    simp only [cum] at hl1
    omega
  set k := (Finset.univ.filter (fun v => lev v ≤ l1)).card
  set k' := (Finset.univ.filter (fun v => l1 < lev v)).card
  have hkk : k + k' = Fintype.card V := by
    have := Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (fun v => lev v ≤ l1)
    simp only [Finset.card_univ, not_le] at this
    exact this
  set t := Nat.sqrt k
  set t' := Nat.sqrt k'
  have ht : k < (t + 1) ^ 2 := Nat.lt_succ_sqrt' k
  have ht' : k' < (t' + 1) ^ 2 := Nat.lt_succ_sqrt' k'
  -- the level `l₀`
  have hl0 : ∃ l0 ≤ l1,
      (Finset.univ.filter (fun v => lev v = l0)).card + 3 * (l1 - l0) ≤ 4 * t := by
    by_cases hsmall : l1 < t
    · refine ⟨0, Nat.zero_le _, ?_⟩
      have : Finset.univ.filter (fun v => lev v = 0) = ∅ := by
        ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false]; have := hlev v; omega
      rw [this, Finset.card_empty]; omega
    · push Not at hsmall
      obtain ⟨l0, hl0I, hl0c⟩ := exists_level_small lev (Finset.Icc (l1 - t) l1) t
        (by rw [Nat.card_Icc]; omega)
        (by
          refine lt_of_le_of_lt (Finset.card_le_card ?_) ht
          intro v hv
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Icc] at hv ⊢
          exact hv.2)
      rw [Finset.mem_Icc] at hl0I
      exact ⟨l0, hl0I.2, by omega⟩
  obtain ⟨l0, hl0le, hl0c⟩ := hl0
  -- the level `l₂`
  obtain ⟨l2, hl2I, hl2c⟩ := exists_level_small lev (Finset.Icc (l1 + 1) (l1 + 1 + t')) t'
    (by rw [Nat.card_Icc]; omega)
    (by
      refine lt_of_le_of_lt (Finset.card_le_card ?_) ht'
      intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Icc] at hv ⊢
      omega)
  rw [Finset.mem_Icc] at hl2I
  refine ⟨l0, l2, t, t', by omega, ?_, ?_, by omega, ?_⟩
  · refine le_trans (Nat.mul_le_mul_left 2 (Finset.sum_le_sum_of_subset_of_nonneg ?_
      (fun _ _ _ => Nat.zero_le _))) hlow
    intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    omega
  · refine le_trans (Nat.mul_le_mul_left 2 (Finset.sum_le_sum_of_subset_of_nonneg ?_
      (fun _ _ _ => Nat.zero_le _))) hhigh
    intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    omega
  · exact le_trans (Nat.add_le_add (Nat.sqrt_le' k) (Nat.sqrt_le' k')) hkk.le

end Levels

/-! ### The separator theorem -/

namespace CombMap

variable {V F D : Type*} [Fintype V] [DecidableEq V] [Fintype F] [DecidableEq F] [Fintype D]
  [DecidableEq D]

/-- Transport of a spanning tree along an embedding of darts preserving vertices and opposites. -/
def SpanTree.transport {M : CombMap V F D} {F' D' : Type*} {M' : CombMap V F' D'} (T : SpanTree M)
    (ι : D → D') (hι : ∀ d, M'.vert (ι d) = M.vert d ∧ M'.opp (ι d) = ι (M.opp d)) :
    SpanTree M' where
  root := T.root
  level := T.level
  par v := ι (T.par v)
  level_root := T.level_root
  vert_par v hv := by rw [(hι _).1]; exact T.vert_par v hv
  level_head_par v hv := by
    have : M'.head (ι (T.par v)) = M.head (T.par v) := by
      simp only [head, (hι _).2, (hι _).1]
    rw [this]; exact T.level_head_par v hv

/-- **The Lipton–Tarjan planar separator theorem** (weighted form).  In a planar map with vertex
weights `w` of total `W` the vertices split into `A`, `B`, `S` with no edge between `A` and `B`,
`w(A), w(B) ≤ 2W/3` and `|S|² ≤ 32·|V|`. -/
theorem planar_separator (M : CombMap V F D) (hM : M.Planar) (w : V → ℕ) :
    ∃ A B S : Finset V, Disjoint A B ∧ Disjoint A S ∧ Disjoint B S ∧
      A ∪ B ∪ S = Finset.univ ∧ (∀ e, M.vert e ∈ A → M.head e ∉ B) ∧
      3 * ∑ v ∈ A, w v ≤ 2 * ∑ v, w v ∧ 3 * ∑ v ∈ B, w v ≤ 2 * ∑ v, w v ∧
      S.card ^ 2 ≤ 32 * Fintype.card V := by
  classical
  -- BFS tree
  obtain ⟨r⟩ : Nonempty V := Fintype.card_pos_iff.mp (SpanTree.card_vert_pos hM)
  obtain ⟨T0, -, hT0⟩ := M.exists_bfsTree hM.1 r
  have hbfs1 : ∀ e, T0.level (M.head e) ≤ T0.level (M.vert e) + 1 := by
    intro e; rw [hT0, hT0]; exact M.dist_head_le hM.1 r e
  have hbfs2 : ∀ e, T0.level (M.vert e) ≤ T0.level (M.head e) + 1 := by
    intro e
    have := hbfs1 (M.opp e)
    rwa [M.head_opp] at this
  -- levels
  set lev : V → ℕ := fun v => T0.level v + 1
  obtain ⟨l0, l2, t, t', hl02, hlow, hhigh, hsize, htt⟩ :=
    exists_levels lev (fun v => by simp [lev]) w
  -- triangulation
  obtain ⟨F', D', _, _, _, _, M', ι, hM', hdeg, hι⟩ :=
    exists_triangulation (M.excess) M hM le_rfl
  set T : SpanTree M' := T0.transport ι hι
  -- middle weights
  set mid : V → Prop := fun v => l0 < lev v ∧ lev v < l2
  set w' : V → ℕ := fun v => if mid v then w v else 0
  obtain ⟨f, lab, -, hadj, hgroup⟩ := T.exists_face_separator hM' w'
  -- the separator
  set S : Finset V := Finset.univ.filter (fun v => lev v = l0) ∪
    Finset.univ.filter (fun v => lev v = l2) ∪ (T.sepSet f).filter mid
  have hmemS : ∀ v, v ∉ S ↔ lev v ≠ l0 ∧ lev v ≠ l2 ∧ (mid v → v ∉ T.sepSet f) := by
    intro v
    simp only [S, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, not_or,
      not_and]
    tauto
  -- labels: `inl 0` below `l₀`, `inl 1` above `l₂`, `inr (lab v)` in the middle
  set labLT : V → ℕ ⊕ D' := fun v =>
    if lev v < l0 then Sum.inl 0 else if l2 < lev v then Sum.inl 1 else Sum.inr (lab v)
  have hadjLT : ∀ u v, (∃ e, M.vert e = u ∧ M.head e = v) → u ∉ S → v ∉ S →
      labLT u = labLT v := by
    rintro u v ⟨e, rfl, rfl⟩ hu hv
    rw [hmemS] at hu hv
    have b1 := hbfs1 e
    have b2 := hbfs2 e
    simp only [labLT, lev] at hu hv ⊢
    by_cases h1 : T0.level (M.vert e) + 1 < l0
    · rw [ite_eq_left h1, ite_eq_left (by omega)]
    · by_cases h2 : l2 < T0.level (M.vert e) + 1
      · rw [ite_eq_right h1, ite_eq_left h2, ite_eq_right (by omega), ite_eq_left (by omega)]
      · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right (by omega), ite_eq_right (by omega)]
        congr 1
        have hmu : mid (M.vert e) := by simp only [mid, lev]; omega
        have hmv : mid (M.head e) := by simp only [mid, lev]; omega
        have := hadj (ι e) (by rw [(hι e).1]; exact hu.2.2 hmu)
          (by
            show M'.vert (M'.opp (ι e)) ∉ T.sepSet f
            rw [(hι e).2, (hι _).1]; exact hv.2.2 hmv)
        rwa [(hι e).1, show M'.head (ι e) = M.head e by
          show M'.vert (M'.opp (ι e)) = M.vert (M.opp e)
          rw [(hι e).2, (hι _).1]] at this
  -- weights of the label classes
  have hgroupLT : ∀ i, 3 * ∑ v ∈ Finset.univ.filter (fun v => v ∉ S ∧ labLT v = i), w v ≤
      2 * ∑ v, w v := by
    intro i
    rcases i with n | d
    · -- below or above
      have hsub : Finset.univ.filter (fun v => v ∉ S ∧ labLT v = Sum.inl n) ⊆
          Finset.univ.filter (fun v => lev v < l0) ∪ Finset.univ.filter (fun v => l2 < lev v) := by
        intro v hv
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, labLT] at hv ⊢
        by_cases h1 : lev v < l0
        · exact Or.inl h1
        · by_cases h2 : l2 < lev v
          · exact Or.inr h2
          · rw [ite_eq_right h1, ite_eq_right h2] at hv; simp at hv
      rcases Nat.lt_or_ge n 2 with hn | hn
      · rcases (show n = 0 ∨ n = 1 by omega) with rfl | rfl
        · have hsub0 : Finset.univ.filter (fun v => v ∉ S ∧ labLT v = Sum.inl 0) ⊆
              Finset.univ.filter (fun v => lev v < l0) := by
            intro v hv
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, labLT] at hv ⊢
            by_contra h1
            rw [ite_eq_right h1] at hv
            split_ifs at hv <;> simp at hv
          have := Finset.sum_le_sum_of_subset_of_nonneg hsub0 (f := w)
            (fun _ _ _ => Nat.zero_le _)
          omega
        · have hsub1 : Finset.univ.filter (fun v => v ∉ S ∧ labLT v = Sum.inl 1) ⊆
              Finset.univ.filter (fun v => l2 < lev v) := by
            intro v hv
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, labLT] at hv ⊢
            by_contra h2
            split_ifs at hv <;> simp_all
          have := Finset.sum_le_sum_of_subset_of_nonneg hsub1 (f := w)
            (fun _ _ _ => Nat.zero_le _)
          omega
      · rw [Finset.sum_eq_zero]
        · omega
        · intro v hv
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, labLT] at hv
          exfalso
          split_ifs at hv <;> simp at hv <;> omega
    · -- a middle class
      have hle : ∑ v ∈ Finset.univ.filter (fun v => v ∉ S ∧ labLT v = Sum.inr d), w v ≤
          ∑ v ∈ Finset.univ.filter (fun v => v ∉ T.sepSet f ∧ lab v = d), w' v := by
        calc ∑ v ∈ Finset.univ.filter (fun v => v ∉ S ∧ labLT v = Sum.inr d), w v
            = ∑ v ∈ Finset.univ.filter (fun v => v ∉ S ∧ labLT v = Sum.inr d), w' v := by
              refine Finset.sum_congr rfl (fun v hv => ?_)
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, labLT] at hv
              have hm : mid v := by
                rw [hmemS] at hv
                simp only [mid]
                split_ifs at hv with h1 h2 <;> simp at hv; omega
              simp only [w', ite_eq_left hm]
          _ ≤ _ := by
              refine Finset.sum_le_sum_of_subset_of_nonneg (fun v hv => ?_)
                (fun _ _ _ => Nat.zero_le _)
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, labLT] at hv ⊢
              rw [hmemS] at hv
              have hm : mid v := by
                simp only [mid]
                split_ifs at hv with h1 h2 <;> simp at hv; omega
              have h1 : ¬ lev v < l0 := by simp only [mid] at hm; omega
              have h2 : ¬ l2 < lev v := by simp only [mid] at hm; omega
              rw [ite_eq_right h1, ite_eq_right h2] at hv
              exact ⟨hv.1.2.2 hm, Sum.inr.inj hv.2⟩
      have hw' : ∑ v, w' v ≤ ∑ v, w v :=
        Finset.sum_le_sum (fun v _ => by simp only [w']; split_ifs <;> omega)
      have := hgroup d
      omega
  -- assemble
  obtain ⟨A, B, h1, h2, h3, h4, h5, h6, h7⟩ :=
    exists_partition_of_labeling S labLT _ hadjLT w hgroupLT
  refine ⟨A, B, S, h1, h2, h3, h4, fun e he => h5 _ _ ⟨e, rfl, rfl⟩ he, h6, h7, ?_⟩
  -- the size of the separator
  have hTl : ∀ v, T.level v = T0.level v := fun v => rfl
  have hmid : ((T.sepSet f).filter mid).card ≤ 3 * (l2 - l0 - 1) := by
    have hfilt : (T.sepSet f).filter mid =
        (T.sepSet f).filter (fun v => T.level v ∈ Finset.Ico l0 (l2 - 1)) := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_Ico, mid, lev, hTl]
      constructor
      · rintro ⟨h, h1, h2⟩; exact ⟨h, by omega, by omega⟩
      · rintro ⟨h, h1, h2⟩; exact ⟨h, by omega, by omega⟩
    rw [hfilt]
    refine (T.card_sepSet_filter_le f _).trans ?_
    rw [Nat.card_Ico]
    exact Nat.mul_le_mul (hdeg f) (by omega)
  have hS : S.card ≤ 4 * t + 4 * t' := by
    refine (Finset.card_union_le _ _).trans ?_
    refine (Nat.add_le_add_right (Finset.card_union_le _ _) _).trans ?_
    omega
  have h1 : S.card ^ 2 ≤ (4 * t + 4 * t') ^ 2 := Nat.pow_le_pow_left hS 2
  have key : (4 * t + 4 * t') ^ 2 ≤ 32 * (t ^ 2 + t' ^ 2) := by
    have h := sq_nonneg ((t : ℤ) - (t' : ℤ))
    have : ((4 * t + 4 * t') ^ 2 : ℤ) ≤ 32 * (t ^ 2 + t' ^ 2) := by nlinarith
    exact_mod_cast this
  calc S.card ^ 2 ≤ (4 * t + 4 * t') ^ 2 := h1
    _ ≤ 32 * (t ^ 2 + t' ^ 2) := key
    _ ≤ 32 * Fintype.card V := Nat.mul_le_mul_left 32 htt

/-- **The planar separator theorem, unweighted, for the underlying simple graph.**  A planar map
on `μ` vertices has a partition `A, B, S` of its vertices with no edge between `A` and `B`,
`|A|, |B| ≤ 2μ/3` and `|S|² ≤ 32 μ`. -/
theorem planar_separator_card (M : CombMap V F D) (hM : M.Planar) :
    ∃ A B S : Finset V, Disjoint A B ∧ Disjoint A S ∧ Disjoint B S ∧
      A ∪ B ∪ S = Finset.univ ∧ (∀ u v, M.graph.Adj u v → u ∈ A → v ∉ B) ∧
      3 * A.card ≤ 2 * Fintype.card V ∧ 3 * B.card ≤ 2 * Fintype.card V ∧
      S.card ^ 2 ≤ 32 * Fintype.card V := by
  obtain ⟨A, B, S, h1, h2, h3, h4, h5, h6, h7, h8⟩ := M.planar_separator hM (fun _ => 1)
  refine ⟨A, B, S, h1, h2, h3, h4, ?_, ?_, ?_, h8⟩
  · rintro u v ⟨-, e, rfl, rfl⟩ hu
    exact h5 e hu
  · simpa using h6
  · simpa using h7

/-- **The planar separator theorem for a subgraph of a planar map** (weighted form): the
separation holds for every simple graph `G ≤ M.graph` on the same vertices. -/
theorem planar_separator_graph (M : CombMap V F D) (hM : M.Planar) (G : SimpleGraph V)
    (hG : G ≤ M.graph) (w : V → ℕ) :
    ∃ A B S : Finset V, Disjoint A B ∧ Disjoint A S ∧ Disjoint B S ∧
      A ∪ B ∪ S = Finset.univ ∧ (∀ u v, G.Adj u v → u ∈ A → v ∉ B) ∧
      3 * ∑ v ∈ A, w v ≤ 2 * ∑ v, w v ∧ 3 * ∑ v ∈ B, w v ≤ 2 * ∑ v, w v ∧
      S.card ^ 2 ≤ 32 * Fintype.card V := by
  obtain ⟨A, B, S, h1, h2, h3, h4, h5, h6, h7, h8⟩ := M.planar_separator hM w
  refine ⟨A, B, S, h1, h2, h3, h4, ?_, h6, h7, h8⟩
  intro u v huv hu
  obtain ⟨-, e, rfl, rfl⟩ := hG huv
  exact h5 e hu

end CombMap

end

end Chazelle.Separator
