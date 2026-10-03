module

public import Chazelle.Separator.Clusters
public import Chazelle.Separator.Simple

/-!
# Planar graphs: the interface for Chazelle's Lemma 3.6 (planar separators, part 6)

`PlanarGraph G` (for `G : SimpleGraph V`): `G` is a subgraph of the underlying simple graph of a
planar combinatorial map with vertex set `V` (darts and faces in `Type`).  This is closed under
subgraphs (`PlanarGraph.mono`) and graph isomorphisms (`PlanarGraph.of_iso`, via `relabel`), and
the dual graph of a planar map is planar (`planarGraph_dual_graph`, Chazelle p. 514: "It is a
classical result of graph theory that G is planar"; here the dual graph is by construction the
graph of the dual map).

For planar graphs on `μ` vertices:

* `PlanarGraph.exists_separator`: the Lipton–Tarjan separator (`A`, `B`, `S`; no `A`–`B` edge;
  `w(A), w(B) ≤ 2W/3`; `|S|² ≤ 32 μ`); `exists_separator_card` (`|A|, |B| ≤ 2μ/3`);
* `PlanarGraph.exists_clusters`: for `k ≥ 1`, a set `D*` with `k·|D*| ≤ 7μ` and clusters of at most
  `k²` vertices joined only through `D*` (every walk avoiding `D*` stays in one cluster);
  `PlanarGraph.exists_clusters_cube`: `|D*| ≤ 7k²` when `μ ≤ k³` (Chazelle's `δ = 2/3`);
* `PlanarGraph.ncard_edgeSet_le`: at most `3μ − 6` edges (`μ ≥ 3`).
-/

namespace Chazelle.Separator

@[expose] public section

open Finset

namespace CombMap

variable {V V' F F' D : Type*} (M : CombMap V F D)

/-- Relabel the vertices and faces of a map along equivalences. -/
def relabel (eV : V ≃ V') (eF : F ≃ F') : CombMap V' F' D where
  rot := M.rot
  opp := M.opp
  vert d := eV (M.vert d)
  face d := eF (M.face d)
  opp_opp := M.opp_opp
  opp_ne := M.opp_ne
  vert_rot d := by rw [M.vert_rot]
  sameCycle_of_vert d e h := M.sameCycle_of_vert d e (eV.injective h)
  face_fperm d := by rw [M.face_fperm]
  sameCycle_of_face d e h := M.sameCycle_of_face d e (eF.injective h)
  vert_surj v := by obtain ⟨d, hd⟩ := M.vert_surj (eV.symm v); exact ⟨d, by simp [hd]⟩
  face_surj g := by obtain ⟨d, hd⟩ := M.face_surj (eF.symm g); exact ⟨d, by simp [hd]⟩

/-- Adjacency in the relabelled graph. -/
theorem relabel_graph_adj (eV : V ≃ V') (eF : F ≃ F') {u w : V} :
    (M.relabel eV eF).graph.Adj (eV u) (eV w) ↔ M.graph.Adj u w := by
  simp only [graph_adj, relabel, head, ne_eq, EmbeddingLike.apply_eq_iff_eq]

/-- Relabelling preserves planarity. -/
theorem Planar.relabel [Fintype V] [Fintype V'] [Fintype F] [Fintype F'] [Fintype D]
    {M : CombMap V F D} (hM : M.Planar) (eV : V ≃ V') (eF : F ≃ F') :
    (M.relabel eV eF).Planar := by
  refine ⟨fun S hrot hopp d hd e => hM.1 S hrot hopp d hd e, ?_⟩
  have := hM.2
  unfold euler numE at this ⊢
  rw [Fintype.card_congr eV.symm, Fintype.card_congr eF.symm]
  exact this

end CombMap

/-! ### Planar graphs -/

variable {V : Type*}

/-- A simple graph is *planar* if it is a subgraph of the underlying graph of a planar
combinatorial map on the same vertices. -/
def PlanarGraph [Fintype V] (G : SimpleGraph V) : Prop :=
  ∃ (F D : Type) (_ : Fintype F) (_ : DecidableEq F) (_ : Fintype D) (_ : DecidableEq D)
    (M : CombMap V F D), M.Planar ∧ G ≤ M.graph

/-- The graph of a planar map is planar. -/
theorem CombMap.planarGraph_graph {F D : Type} [Fintype V] [Fintype F] [DecidableEq F]
    [Fintype D] [DecidableEq D] (M : CombMap V F D) (hM : M.Planar) : PlanarGraph M.graph :=
  ⟨F, D, inferInstance, inferInstance, inferInstance, inferInstance, M, hM, le_rfl⟩

/-- **The dual graph of a planar map is planar** (faces sharing an edge). -/
theorem CombMap.planarGraph_dual_graph {W F D : Type} [Fintype W] [Fintype F] [DecidableEq F]
    [Fintype D] [DecidableEq D] [DecidableEq W] (M : CombMap W F D) (hM : M.Planar) :
    PlanarGraph M.dual.graph :=
  M.dual.planarGraph_graph hM.dual

/-- Subgraphs of planar graphs are planar. -/
theorem PlanarGraph.mono [Fintype V] {G H : SimpleGraph V} (hGH : G ≤ H) (hH : PlanarGraph H) :
    PlanarGraph G := by
  obtain ⟨F, D, i1, i2, i3, i4, M, hM, hle⟩ := hH
  exact ⟨F, D, i1, i2, i3, i4, M, hM, hGH.trans hle⟩

/-- Planarity is invariant under graph isomorphism. -/
theorem PlanarGraph.of_iso [Fintype V] {V' : Type*} [Fintype V'] {G : SimpleGraph V}
    {G' : SimpleGraph V'} (e : G ≃g G') (hG : PlanarGraph G) : PlanarGraph G' := by
  obtain ⟨F, D, i1, i2, i3, i4, M, hM, hle⟩ := hG
  refine ⟨F, D, i1, i2, i3, i4, M.relabel e.toEquiv (Equiv.refl F), hM.relabel _ _, ?_⟩
  intro u w huw
  have h1 : G.Adj (e.symm u) (e.symm w) := e.symm.map_adj_iff.mpr huw
  have h3 := (M.relabel_graph_adj e.toEquiv (Equiv.refl F)).mpr (hle h1)
  simpa using h3

namespace PlanarGraph

variable [Fintype V] [DecidableEq V] {G : SimpleGraph V}

/-- **Lipton–Tarjan separator for planar graphs** (weighted): `V = A ⊔ B ⊔ S`, no edge between
`A` and `B`, `w(A), w(B) ≤ 2W/3`, `|S|² ≤ 32 |V|`. -/
theorem exists_separator (hG : PlanarGraph G) (w : V → ℕ) :
    ∃ A B S : Finset V, Disjoint A B ∧ Disjoint A S ∧ Disjoint B S ∧
      A ∪ B ∪ S = Finset.univ ∧ (∀ u v, G.Adj u v → u ∈ A → v ∉ B) ∧
      3 * ∑ v ∈ A, w v ≤ 2 * ∑ v, w v ∧ 3 * ∑ v ∈ B, w v ≤ 2 * ∑ v, w v ∧
      S.card ^ 2 ≤ 32 * Fintype.card V := by
  obtain ⟨F, D, _, _, _, _, M, hM, hle⟩ := hG
  exact M.planar_separator_graph hM G hle w

/-- **Lipton–Tarjan separator for planar graphs** (unweighted): `|A|, |B| ≤ 2μ/3`, `|S|² ≤ 32 μ`. -/
theorem exists_separator_card (hG : PlanarGraph G) :
    ∃ A B S : Finset V, Disjoint A B ∧ Disjoint A S ∧ Disjoint B S ∧
      A ∪ B ∪ S = Finset.univ ∧ (∀ u v, G.Adj u v → u ∈ A → v ∉ B) ∧
      3 * A.card ≤ 2 * Fintype.card V ∧ 3 * B.card ≤ 2 * Fintype.card V ∧
      S.card ^ 2 ≤ 32 * Fintype.card V := by
  obtain ⟨A, B, S, h1, h2, h3, h4, h5, h6, h7, h8⟩ := hG.exists_separator (fun _ => 1)
  exact ⟨A, B, S, h1, h2, h3, h4, h5, by simpa using h6, by simpa using h7, h8⟩

/-- **Clusters for planar graphs.**  For `k ≥ 1`: a set `D*` with `k·|D*| ≤ 7|V|` and clusters of
at most `k²` vertices such that every walk of `G` avoiding `D*` stays in one cluster. -/
theorem exists_clusters (hG : PlanarGraph G) (k : ℕ) (hk : 1 ≤ k) :
    ∃ (Dstar : Finset V) (cl : V → V), k * Dstar.card ≤ 7 * Fintype.card V ∧
      (∀ u v (p : G.Walk u v), (∀ x ∈ p.support, x ∉ Dstar) → cl u = cl v) ∧
      (∀ c, (Finset.univ.filter (fun v => v ∉ Dstar ∧ cl v = c)).card ≤ k ^ 2) := by
  obtain ⟨F, D, _, _, _, _, M, hM, hle⟩ := hG
  exact M.planar_clusters_graph hM G hle k hk

/-- **Clusters, `μ^{2/3}` form** (Chazelle's Lemma 3.6 with `δ = 2/3`): if `|V| ≤ k³`, a set `D*`
of at most `7k²` vertices and clusters of at most `k²` vertices joined only through `D*`. -/
theorem exists_clusters_cube (hG : PlanarGraph G) (k : ℕ) (hk : 1 ≤ k)
    (hn : Fintype.card V ≤ k ^ 3) :
    ∃ (Dstar : Finset V) (cl : V → V), Dstar.card ≤ 7 * k ^ 2 ∧
      (∀ u v (p : G.Walk u v), (∀ x ∈ p.support, x ∉ Dstar) → cl u = cl v) ∧
      (∀ c, (Finset.univ.filter (fun v => v ∉ Dstar ∧ cl v = c)).card ≤ k ^ 2) := by
  obtain ⟨Dstar, cl, h1, h2, h3⟩ := hG.exists_clusters k hk
  refine ⟨Dstar, cl, ?_, h2, h3⟩
  have : k * Dstar.card ≤ k * (7 * k ^ 2) := by
    calc k * Dstar.card ≤ 7 * Fintype.card V := h1
      _ ≤ 7 * k ^ 3 := Nat.mul_le_mul_left 7 hn
      _ = k * (7 * k ^ 2) := by ring
  exact Nat.le_of_mul_le_mul_left this (by omega)

/-- **A planar graph on `μ ≥ 3` vertices has at most `3μ − 6` edges.** -/
theorem ncard_edgeSet_le (hG : PlanarGraph G) (hV : 3 ≤ Fintype.card V) :
    (G.edgeSet.ncard : ℤ) ≤ 3 * Fintype.card V - 6 := by
  obtain ⟨F, D, _, _, _, _, M, hM, hle⟩ := hG
  have h1 : G.edgeSet.ncard ≤ M.graph.edgeSet.ncard :=
    Set.ncard_le_ncard (SimpleGraph.edgeSet_mono hle) (Set.toFinite _)
  have h2 := M.graph_ncard_edgeSet_le hM hV
  omega

end PlanarGraph

end

end Chazelle.Separator
