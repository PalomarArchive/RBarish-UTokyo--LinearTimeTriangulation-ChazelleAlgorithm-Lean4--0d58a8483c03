module

public import Chazelle.Separator.LiptonTarjan

/-!
# Recursive separation into clusters (planar separators, part 5)

The form of the separator theorem used by Chazelle's Lemma 3.6 (p. 514): the vertices of a
planar graph on `μ` nodes can be split into a set `D*` of `O(μ^{2/3})` nodes and clusters of at
most `μ^{2/3}` nodes such that no path joins two clusters without passing through `D*`.

**Theorem** (`planar_clusters`).  For every planar map on `n` vertices and every `k ≥ 1` there are
`D* ⊆ V` with `k·|D*| ≤ 7n` and a cluster labelling `cl : V → V` of the vertices off `D*`, constant
along every edge off `D*`, all of whose clusters have at most `k²` vertices.
(`planar_clusters_cube`: if `n ≤ k³` then `|D*| ≤ 7k²`; with `k = ⌈n^{1/3}⌉` this is
`|D*| = O(n^{2/3})`, clusters `≤ k² = O(n^{2/3})`.)

Proof (Frederickson-style, but without separating subgraphs: every split is done in the one
triangulated map, with the weights restricted to the piece being split):

1. BFS levels; a residue class `ρ` of levels modulo `k` holds at most `n/k` vertices (`H`); the
   other vertices fall into *slabs* of at most `k` consecutive levels, and no edge joins two
   slabs off `H`.
2. Inside a slab, a piece `P` with more than `s = k²` vertices is split by the face separator of
   the triangulation with weights `1_P` (`exists_face_separator`): the separator meets the slab
   in at most `3k` vertices (three root paths), the label classes have at most `|P|/2` vertices
   and are not adjacent off the separator.  Recursing (`exists_split`) with the potential
   `s·|D_P| ≤ 3k (2|P| − s)` (`sum_split_bound`) gives `k·|D_slab| ≤ 6 |slab|`.
-/

namespace Chazelle.Separator

@[expose] public section

open Finset

/-- The numerical heart of the recursion: pieces of size at most `M/2` with total at most `M`,
`M > s`, satisfy `s + Σ (2 m_d − s) ≤ 2M − s` (truncated subtraction). -/
theorem sum_split_bound {ι : Type*} [DecidableEq ι] (L : Finset ι) (m : ι → ℕ) (M s : ℕ)
    (hsum : ∑ d ∈ L, m d ≤ M) (hhalf : ∀ d ∈ L, 2 * m d ≤ M) (hMs : s < M) :
    s + ∑ d ∈ L, (2 * m d - s) ≤ 2 * M - s := by
  set J := L.filter (fun d => s < 2 * m d)
  have hJ : ∑ d ∈ L, (2 * m d - s) = ∑ d ∈ J, (2 * m d - s) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl (fun d _ => ?_)
    split_ifs with h
    · rfl
    · omega
  have hkey : ∑ d ∈ J, (2 * m d - s) + J.card * s = 2 * ∑ d ∈ J, m d := by
    rw [Finset.mul_sum, ← smul_eq_mul, ← Finset.sum_const, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun d hd => ?_)
    have := (Finset.mem_filter.mp hd).2
    omega
  have hJsum : ∑ d ∈ J, m d ≤ M :=
    le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun _ _ _ => Nat.zero_le _)) hsum
  rw [hJ]
  rcases Nat.lt_or_ge J.card 2 with h | h
  · rcases (show J.card = 0 ∨ J.card = 1 by omega) with h0 | h1
    · rw [Finset.card_eq_zero.mp h0, Finset.sum_empty]; omega
    · obtain ⟨d, hd⟩ := Finset.card_eq_one.mp h1
      have hdL : d ∈ L := (Finset.mem_filter.mp (hd ▸ Finset.mem_singleton_self d)).1
      rw [hd, Finset.card_singleton, Finset.sum_singleton, Finset.sum_singleton] at hkey
      rw [hd, Finset.sum_singleton]
      have := hhalf d hdL
      omega
  · have : 2 * s ≤ J.card * s := Nat.mul_le_mul_right s h
    omega

namespace CombMap

variable {V F D : Type*} [Fintype V] [DecidableEq V] [Fintype F] [DecidableEq F] [Fintype D]
  [DecidableEq D]

namespace SpanTree

variable {M : CombMap V F D} (T : SpanTree M)

/-- **Recursive splitting of a piece.**  Let `W` be a vertex set meeting every face separator in
at most `3k` vertices.  Every piece `P ⊆ W` has a set `D_P ⊆ P` with
`s·|D_P| ≤ 3k (2|P| − s)` and a labelling of `P \ D_P` into clusters of at most `s` vertices,
constant along the edges of `P \ D_P`. -/
theorem exists_split (hM : M.Planar) (k s : ℕ) (W : Finset V)
    (hW : ∀ f : F, ((T.sepSet f).filter (· ∈ W)).card ≤ 3 * k) :
    ∀ (n : ℕ) (P : Finset V), P ⊆ W → P.card ≤ n →
      ∃ (DP : Finset V) (cl : V → V), DP ⊆ P ∧ (∀ v ∈ P, v ∉ DP → cl v ∈ P) ∧
        (∀ e, M.vert e ∈ P → M.vert e ∉ DP → M.head e ∈ P → M.head e ∉ DP →
          cl (M.vert e) = cl (M.head e)) ∧
        (∀ c, (P.filter (fun v => v ∉ DP ∧ cl v = c)).card ≤ s) ∧
        s * DP.card ≤ 3 * k * (2 * P.card - s) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro P hPW hPn
  by_cases hsmall : P.card ≤ s
  · -- a small piece is one cluster
    by_cases hP : P.Nonempty
    · obtain ⟨c0, hc0⟩ := hP
      refine ⟨∅, fun _ => c0, Finset.empty_subset _, fun _ _ _ => hc0, fun _ _ _ _ _ => rfl,
        fun c => le_trans (Finset.card_filter_le _ _) hsmall, by simp⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hP
      subst hP
      refine ⟨∅, id, Finset.empty_subset _, by simp, by simp, fun c => by simp, by simp⟩
  push Not at hsmall
  classical
  -- split with the face separator, weights `1_P`
  set w : V → ℕ := fun v => if v ∈ P then 1 else 0
  obtain ⟨f, lab, -, hadj, hgroup⟩ := T.exists_face_separator hM w
  have hwsum : ∑ v, w v = P.card := by
    simp only [w]; rw [Finset.sum_boole, Nat.cast_id]; congr 1; ext v; simp
  set Pd : D → Finset V := fun d => P.filter (fun v => v ∉ T.sepSet f ∧ lab v = d)
  have hPd_card : ∀ d, 2 * (Pd d).card ≤ P.card := by
    intro d
    have h := hgroup d
    rw [hwsum] at h
    have : ∑ v ∈ Finset.univ.filter (fun v => v ∉ T.sepSet f ∧ lab v = d), w v = (Pd d).card := by
      simp only [w, Pd]
      rw [Finset.sum_boole, Nat.cast_id]; congr 1; ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]; tauto
    omega
  have hPd_sub : ∀ d, Pd d ⊆ P := fun d => Finset.filter_subset _ _
  -- recursive calls
  have hrec : ∀ d, ∃ (DP : Finset V) (cl : V → V), DP ⊆ Pd d ∧
      (∀ v ∈ Pd d, v ∉ DP → cl v ∈ Pd d) ∧
      (∀ e, M.vert e ∈ Pd d → M.vert e ∉ DP → M.head e ∈ Pd d → M.head e ∉ DP →
        cl (M.vert e) = cl (M.head e)) ∧
      (∀ c, ((Pd d).filter (fun v => v ∉ DP ∧ cl v = c)).card ≤ s) ∧
      s * DP.card ≤ 3 * k * (2 * (Pd d).card - s) := by
    intro d
    have := hPd_card d
    exact ih (Pd d).card (by omega) (Pd d) ((hPd_sub d).trans hPW) le_rfl
  choose DPf clf hsub hcl hadjf hsize hbound using hrec
  set L := (P.filter (fun v => v ∉ T.sepSet f)).image lab
  set DP := P.filter (fun v => v ∈ T.sepSet f) ∪ L.biUnion DPf
  have hmemPd : ∀ v, v ∈ Pd (lab v) ↔ v ∈ P ∧ v ∉ T.sepSet f := by
    intro v; simp [Pd]
  have hnotDP : ∀ v ∈ P, v ∉ DP → v ∉ T.sepSet f ∧ v ∉ DPf (lab v) := by
    intro v hv hvD
    have h1 : v ∉ T.sepSet f := fun h => hvD (Finset.mem_union_left _
      (Finset.mem_filter.mpr ⟨hv, h⟩))
    refine ⟨h1, fun h => hvD (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨lab v, ?_, h⟩))⟩
    exact Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨hv, h1⟩, rfl⟩
  set cl : V → V := fun v => if v ∈ P ∧ v ∉ T.sepSet f then clf (lab v) v else v
  refine ⟨DP, cl, ?_, ?_, ?_, ?_, ?_⟩
  · -- `DP ⊆ P`
    intro v hv
    rcases Finset.mem_union.mp hv with h | h
    · exact (Finset.mem_filter.mp h).1
    · obtain ⟨d, -, hd⟩ := Finset.mem_biUnion.mp h
      exact hPd_sub d (hsub d hd)
  · -- labels stay in `P`
    intro v hv hvD
    obtain ⟨h1, h2⟩ := hnotDP v hv hvD
    simp only [cl, ite_eq_left (And.intro hv h1)]
    exact hPd_sub _ (hcl (lab v) v ((hmemPd v).mpr ⟨hv, h1⟩) h2)
  · -- edges
    intro e h1 h2 h3 h4
    obtain ⟨a1, a2⟩ := hnotDP _ h1 h2
    obtain ⟨b1, b2⟩ := hnotDP _ h3 h4
    have hl : lab (M.vert e) = lab (M.head e) := hadj e a1 b1
    simp only [cl, ite_eq_left (And.intro h1 a1), ite_eq_left (And.intro h3 b1)]
    rw [← hl] at b2 ⊢
    refine hadjf (lab (M.vert e)) e ((hmemPd _).mpr ⟨h1, a1⟩) a2 ?_ b2
    rw [hl]; exact (hmemPd _).mpr ⟨h3, b1⟩
  · -- cluster sizes
    intro c
    refine le_trans (Finset.card_le_card ?_) (hsize (lab c) c)
    intro v hv
    obtain ⟨hvP, hvD, hvc⟩ := Finset.mem_filter.mp hv
    obtain ⟨h1, h2⟩ := hnotDP v hvP hvD
    simp only [cl, ite_eq_left (And.intro hvP h1)] at hvc
    have hvPd : v ∈ Pd (lab v) := (hmemPd v).mpr ⟨hvP, h1⟩
    have hcPd : c ∈ Pd (lab v) := hvc ▸ hcl (lab v) v hvPd h2
    have hlc : lab c = lab v := (Finset.mem_filter.mp hcPd).2.2
    rw [hlc]
    exact Finset.mem_filter.mpr ⟨hvPd, h2, hvc⟩
  · -- the size bound
    have hsep : (P.filter (fun v => v ∈ T.sepSet f)).card ≤ 3 * k := by
      refine le_trans (Finset.card_le_card ?_) (hW f)
      intro v hv
      obtain ⟨hvP, hvS⟩ := Finset.mem_filter.mp hv
      exact Finset.mem_filter.mpr ⟨hvS, hPW hvP⟩
    have hDP : DP.card ≤ 3 * k + ∑ d ∈ L, (DPf d).card :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add hsep Finset.card_biUnion_le)
    have hLsum : ∑ d ∈ L, (Pd d).card ≤ P.card := by
      rw [← Finset.card_biUnion]
      · refine Finset.card_le_card (Finset.biUnion_subset.mpr (fun d _ => hPd_sub d))
      · intro d _ d' _ hdd'
        simp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro v hv hv'
        exact hdd' ((Finset.mem_filter.mp hv).2.2.symm.trans (Finset.mem_filter.mp hv').2.2)
    have hsplit := sum_split_bound L (fun d => (Pd d).card) P.card s hLsum
      (fun d _ => hPd_card d) hsmall
    have hrecsum : s * ∑ d ∈ L, (DPf d).card ≤ 3 * k * ∑ d ∈ L, (2 * (Pd d).card - s) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_le_sum (fun d _ => hbound d)
    calc s * DP.card ≤ s * (3 * k + ∑ d ∈ L, (DPf d).card) := Nat.mul_le_mul_left s hDP
      _ = 3 * k * s + s * ∑ d ∈ L, (DPf d).card := by ring
      _ ≤ 3 * k * s + 3 * k * ∑ d ∈ L, (2 * (Pd d).card - s) := Nat.add_le_add_left hrecsum _
      _ = 3 * k * (s + ∑ d ∈ L, (2 * (Pd d).card - s)) := by ring
      _ ≤ 3 * k * (2 * P.card - s) := Nat.mul_le_mul_left _ hsplit

end SpanTree

/-! ### Slabs of levels -/

section Slabs

omit [Fintype V] [DecidableEq V] [Fintype F] [DecidableEq F] [Fintype D] [DecidableEq D] in
/-- Levels in the same block `⌊(x + c)/k⌋`: a step `x ↦ x + 1` stays in the block unless
`(x + c) % k = k - 1`. -/
theorem div_succ_eq {x k : ℕ} (h : x % k + 1 < k) : (x + 1) / k = x / k := by
  have hk : 0 < k := by omega
  exact ((Nat.div_mod_unique hk).mpr ⟨by have := Nat.mod_add_div x k; omega, h⟩).1

omit [Fintype V] [DecidableEq V] [Fintype F] [DecidableEq F] [Fintype D] [DecidableEq D] in
/-- The residue class `ρ` becomes the last residue `k - 1` after the shift `c = k - 1 - ρ`. -/
theorem mod_shift_eq_iff {x k ρ : ℕ} (hρ : ρ < k) :
    (x + (k - 1 - ρ)) % k = k - 1 ↔ x % k = ρ := by
  have hk : 0 < k := by omega
  have hdm := Nat.mod_add_div x k
  have hlt := Nat.mod_lt x hk
  constructor
  · intro h
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt' | hgt
    · have : (x + (k - 1 - ρ)) % k = x % k + (k - 1 - ρ) :=
        ((Nat.div_mod_unique hk (d := x / k)).mpr ⟨by omega, by omega⟩).2
      omega
    · have : (x + (k - 1 - ρ)) % k = x % k + (k - 1 - ρ) - k :=
        ((Nat.div_mod_unique hk (d := x / k + 1)).mpr ⟨by rw [Nat.mul_add]; omega, by omega⟩).2
      omega
  · intro h
    exact ((Nat.div_mod_unique hk (d := x / k)).mpr ⟨by omega, by omega⟩).2

end Slabs

/-- **Clusters (recursive separation).**  For a planar map on `n` vertices and `k ≥ 1` there are a
set `D*` with `k·|D*| ≤ 7n` and a labelling `cl` of the vertices, constant along every edge
whose endpoints are off `D*`, whose clusters off `D*` have at most `k²` vertices.  Hence no path
avoiding `D*` joins two clusters. -/
theorem planar_clusters (M : CombMap V F D) (hM : M.Planar) (k : ℕ) (hk : 1 ≤ k) :
    ∃ (Dstar : Finset V) (cl : V → V), k * Dstar.card ≤ 7 * Fintype.card V ∧
      (∀ e, M.vert e ∉ Dstar → M.head e ∉ Dstar → cl (M.vert e) = cl (M.head e)) ∧
      (∀ c, (Finset.univ.filter (fun v => v ∉ Dstar ∧ cl v = c)).card ≤ k ^ 2) := by
  classical
  -- BFS tree and triangulation
  obtain ⟨r⟩ : Nonempty V := Fintype.card_pos_iff.mp (SpanTree.card_vert_pos hM)
  obtain ⟨T0, -, hT0⟩ := M.exists_bfsTree hM.1 r
  have hbfs1 : ∀ e, T0.level (M.head e) ≤ T0.level (M.vert e) + 1 := by
    intro e; rw [hT0, hT0]; exact M.dist_head_le hM.1 r e
  have hbfs2 : ∀ e, T0.level (M.vert e) ≤ T0.level (M.head e) + 1 := by
    intro e
    have := hbfs1 (M.opp e)
    rwa [M.head_opp] at this
  obtain ⟨F', D', _, _, _, _, M', ι, hM', hdeg, hι⟩ :=
    exists_triangulation (M.excess) M hM le_rfl
  set T : SpanTree M' := T0.transport ι hι
  have hTl : ∀ v, T.level v = T0.level v := fun v => rfl
  have hhead : ∀ e, M'.head (ι e) = M.head e := by
    intro e
    show M'.vert (M'.opp (ι e)) = M.vert (M.opp e)
    rw [(hι e).2, (hι _).1]
  -- a light residue class
  have hres : ∃ ρ < k, k * (Finset.univ.filter (fun v => T0.level v % k = ρ)).card ≤
      Fintype.card V := by
    by_contra h
    push Not at h
    have hsum : Fintype.card V =
        ∑ ρ ∈ Finset.range k, (Finset.univ.filter (fun v => T0.level v % k = ρ)).card := by
      rw [← Finset.card_univ]
      rw [Finset.card_eq_sum_card_fiberwise (f := fun v => T0.level v % k) (t := Finset.range k)
        (by intro v _; simp only [Finset.coe_range, Set.mem_Iio]; exact Nat.mod_lt _ (by omega))]
    have : k * Fintype.card V < ∑ ρ ∈ Finset.range k,
        k * (Finset.univ.filter (fun v => T0.level v % k = ρ)).card := by
      calc k * Fintype.card V = ∑ _ρ ∈ Finset.range k, Fintype.card V := by
            rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
        _ < _ := Finset.sum_lt_sum_of_nonempty (by simp; omega)
            (fun ρ hρ => h ρ (Finset.mem_range.mp hρ))
    rw [← Finset.mul_sum, ← hsum] at this
    omega
  obtain ⟨ρ, hρ, hH⟩ := hres
  set c := k - 1 - ρ
  set lev' : V → ℕ := fun v => T0.level v + c
  set H := Finset.univ.filter (fun v => lev' v % k = k - 1)
  have hHeq : H = Finset.univ.filter (fun v => T0.level v % k = ρ) := by
    ext v; simp only [H, lev', Finset.mem_filter, Finset.mem_univ, true_and]
    exact mod_shift_eq_iff hρ
  have hHcard : k * H.card ≤ Fintype.card V := by rw [hHeq]; exact hH
  set blk : V → ℕ := fun v => lev' v / k
  -- no edge joins two slabs off `H`
  have hblk : ∀ e, M.vert e ∉ H → M.head e ∉ H → blk (M.vert e) = blk (M.head e) := by
    intro e hu hv
    simp only [H, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
    have b1 := hbfs1 e
    have b2 := hbfs2 e
    have hk0 : 0 < k := by omega
    have hmu := Nat.mod_lt (lev' (M.vert e)) hk0
    have hmv := Nat.mod_lt (lev' (M.head e)) hk0
    simp only [blk]
    rcases (show lev' (M.head e) = lev' (M.vert e) ∨ lev' (M.head e) = lev' (M.vert e) + 1 ∨
        lev' (M.vert e) = lev' (M.head e) + 1 by simp only [lev']; omega) with h | h | h
    · rw [h]
    · rw [h, div_succ_eq (by omega)]
    · rw [h, div_succ_eq (by omega)]
  -- slabs
  set Wj : ℕ → Finset V := fun j => Finset.univ.filter (fun v => v ∉ H ∧ blk v = j)
  have hWj : ∀ j (f : F'), ((T.sepSet f).filter (· ∈ Wj j)).card ≤ 3 * k := by
    intro j f
    refine le_trans (Finset.card_le_card ?_)
      ((T.card_sepSet_filter_shift_le f c (Finset.Ico (j * k) (j * k + k))).trans ?_)
    · intro v hv
      obtain ⟨hvS, hvW⟩ := Finset.mem_filter.mp hv
      simp only [Wj, Finset.mem_filter, Finset.mem_univ, true_and] at hvW
      refine Finset.mem_filter.mpr ⟨hvS, ?_⟩
      rw [Finset.mem_Ico, hTl]
      have h1 := Nat.div_mul_le_self (lev' v) k
      have h2 := Nat.lt_div_mul_add (a := lev' v) (show 0 < k by omega)
      simp only [blk] at hvW
      rw [hvW.2] at h1 h2
      simp only [lev'] at h1 h2
      constructor <;> omega
    · rw [Nat.card_Ico]
      exact Nat.mul_le_mul (hdeg f) (by omega)
  have hsplit : ∀ j, ∃ (DP : Finset V) (cl : V → V), DP ⊆ Wj j ∧
      (∀ v ∈ Wj j, v ∉ DP → cl v ∈ Wj j) ∧
      (∀ e, M'.vert e ∈ Wj j → M'.vert e ∉ DP → M'.head e ∈ Wj j → M'.head e ∉ DP →
        cl (M'.vert e) = cl (M'.head e)) ∧
      (∀ c', ((Wj j).filter (fun v => v ∉ DP ∧ cl v = c')).card ≤ k ^ 2) ∧
      k ^ 2 * DP.card ≤ 3 * k * (2 * (Wj j).card - k ^ 2) := fun j =>
    T.exists_split hM' k (k ^ 2) (Wj j) (hWj j) _ (Wj j) le_rfl le_rfl
  choose Df clf hDsub hcl hadjf hsize hbound using hsplit
  set Jset := (Finset.univ.filter (fun v => v ∉ H)).image blk
  set Dstar := H ∪ Jset.biUnion Df
  have hmemW : ∀ v, v ∉ H → v ∈ Wj (blk v) := by
    intro v hv; simp [Wj, hv]
  have hnotD : ∀ v, v ∉ Dstar → v ∉ H ∧ v ∉ Df (blk v) := by
    intro v hv
    have h1 : v ∉ H := fun h => hv (Finset.mem_union_left _ h)
    refine ⟨h1, fun h => hv (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨blk v, ?_, h⟩))⟩
    exact Finset.mem_image.mpr ⟨v, by simp [h1], rfl⟩
  set cl : V → V := fun v => if v ∉ H then clf (blk v) v else v
  refine ⟨Dstar, cl, ?_, ?_, ?_⟩
  · -- the size bound
    have hDj : ∀ j, k * (Df j).card ≤ 6 * (Wj j).card := by
      intro j
      have h := hbound j
      have h' : k * (k * (Df j).card) ≤ k * (6 * (Wj j).card) := by
        calc k * (k * (Df j).card) = k ^ 2 * (Df j).card := by ring
          _ ≤ 3 * k * (2 * (Wj j).card - k ^ 2) := h
          _ ≤ 3 * k * (2 * (Wj j).card) := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
          _ = k * (6 * (Wj j).card) := by ring
      exact Nat.le_of_mul_le_mul_left h' (by omega)
    have hWsum : ∑ j ∈ Jset, (Wj j).card ≤ Fintype.card V := by
      rw [← Finset.card_biUnion]
      · exact Finset.card_le_univ _
      · intro j _ j' _ hjj'
        simp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro v hv hv'
        simp only [Wj, Finset.mem_filter, Finset.mem_univ, true_and] at hv hv'
        exact hjj' (hv.2.symm.trans hv'.2)
    have hD : Dstar.card ≤ H.card + ∑ j ∈ Jset, (Df j).card :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_biUnion_le _)
    calc k * Dstar.card ≤ k * (H.card + ∑ j ∈ Jset, (Df j).card) := Nat.mul_le_mul_left k hD
      _ = k * H.card + ∑ j ∈ Jset, k * (Df j).card := by rw [Nat.mul_add, Finset.mul_sum]
      _ ≤ Fintype.card V + ∑ j ∈ Jset, 6 * (Wj j).card :=
          Nat.add_le_add hHcard (Finset.sum_le_sum (fun j _ => hDj j))
      _ = Fintype.card V + 6 * ∑ j ∈ Jset, (Wj j).card := by rw [Finset.mul_sum]
      _ ≤ 7 * Fintype.card V := by omega
  · -- edges
    intro e hu hv
    obtain ⟨a1, a2⟩ := hnotD _ hu
    obtain ⟨b1, b2⟩ := hnotD _ hv
    have hb := hblk e a1 b1
    simp only [cl, ite_eq_left a1, ite_eq_left b1]
    rw [← hb] at b2 ⊢
    have := hadjf (blk (M.vert e)) (ι e) (by rw [(hι e).1]; exact hmemW _ a1)
      (by rw [(hι e).1]; exact a2) (by rw [hhead, hb]; exact hmemW _ b1) (by rw [hhead]; exact b2)
    rwa [(hι e).1, hhead] at this
  · -- cluster sizes
    intro c'
    refine le_trans (Finset.card_le_card ?_) (hsize (blk c') c')
    intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
    obtain ⟨hvD, hvc⟩ := hv
    obtain ⟨h1, h2⟩ := hnotD v hvD
    simp only [cl, ite_eq_left h1] at hvc
    have hvW := hmemW v h1
    have hcW : c' ∈ Wj (blk v) := hvc ▸ hcl (blk v) v hvW h2
    have hbc : blk c' = blk v := by
      simp only [Wj, Finset.mem_filter, Finset.mem_univ, true_and] at hcW
      exact hcW.2
    rw [hbc]
    exact Finset.mem_filter.mpr ⟨hvW, h2, hvc⟩

/-- **Clusters, `μ^{2/3}` form** (Chazelle, Lemma 3.6 with `δ = 2/3`).  If the planar map has
`n ≤ k³` vertices (e.g. `k = ⌈n^{1/3}⌉`), there are a set `D*` of at most `7k²` vertices and
clusters of at most `k²` vertices such that every edge off `D*` stays inside a cluster. -/
theorem planar_clusters_cube (M : CombMap V F D) (hM : M.Planar) (k : ℕ) (hk : 1 ≤ k)
    (hn : Fintype.card V ≤ k ^ 3) :
    ∃ (Dstar : Finset V) (cl : V → V), Dstar.card ≤ 7 * k ^ 2 ∧
      (∀ e, M.vert e ∉ Dstar → M.head e ∉ Dstar → cl (M.vert e) = cl (M.head e)) ∧
      (∀ c, (Finset.univ.filter (fun v => v ∉ Dstar ∧ cl v = c)).card ≤ k ^ 2) := by
  obtain ⟨Dstar, cl, h1, h2, h3⟩ := M.planar_clusters hM k hk
  refine ⟨Dstar, cl, ?_, h2, h3⟩
  have : k * Dstar.card ≤ k * (7 * k ^ 2) := by
    calc k * Dstar.card ≤ 7 * Fintype.card V := h1
      _ ≤ 7 * k ^ 3 := Nat.mul_le_mul_left 7 hn
      _ = k * (7 * k ^ 2) := by ring
  exact Nat.le_of_mul_le_mul_left this (by omega)

/-- **Clusters for a subgraph of a planar map.**  For every simple graph `G ≤ M.graph` on the
vertices of a planar map with `n` vertices and every `k ≥ 1`: a set `D*` with `k·|D*| ≤ 7n` and
clusters of at most `k²` vertices such that every walk of `G` avoiding `D*` stays in one
cluster ("no path joins two clusters without passing through `D*`"). -/
theorem planar_clusters_graph (M : CombMap V F D) (hM : M.Planar) (G : SimpleGraph V)
    (hG : G ≤ M.graph) (k : ℕ) (hk : 1 ≤ k) :
    ∃ (Dstar : Finset V) (cl : V → V), k * Dstar.card ≤ 7 * Fintype.card V ∧
      (∀ u v (p : G.Walk u v), (∀ x ∈ p.support, x ∉ Dstar) → cl u = cl v) ∧
      (∀ c, (Finset.univ.filter (fun v => v ∉ Dstar ∧ cl v = c)).card ≤ k ^ 2) := by
  obtain ⟨Dstar, cl, h1, h2, h3⟩ := M.planar_clusters hM k hk
  refine ⟨Dstar, cl, h1, ?_, h3⟩
  intro u v p hp
  induction p with
  | nil => rfl
  | cons hadj p ih =>
    rename_i a b c
    obtain ⟨-, e, he1, he2⟩ := hG hadj
    have ha : a ∉ Dstar := hp a (by simp)
    have hb : b ∉ Dstar := hp b (by simp)
    have := h2 e (he1 ▸ ha) (he2 ▸ hb)
    rw [he1, he2] at this
    exact this.trans (ih (fun x hx => hp x (by simp [hx])))

end CombMap

end

end Chazelle.Separator
