module

public import Chazelle.Separator.Delete
public import Mathlib.Data.Set.Card

/-!
# The underlying simple graph of a planar map has at most `3V − 6` edges

Chazelle (p. 514): "the number of edges is at most `3μ − 6`".  A planar map may have loops and
parallel edges; they are removed one at a time (`exists_simple`):

* a loop, or one of two parallel edges, is a non-tree edge of a suitable spanning tree
  (`face_ne_of_loop`, `face_ne_of_parallel`), hence (acyclicity of the cotree,
  `face_ne_of_coDart`) its two sides are distinct faces and deleting it preserves planarity
  (`deleteEdge_planar`) and the underlying simple graph.

For a simple map the edges of the underlying graph correspond to the edges of the map
(`two_mul_ncard_edgeSet_of_simple`), so `numE_le_of_simple` gives `graph_ncard_edgeSet_le`:
`|E(M.graph)| ≤ 3|V| − 6` for every planar map on at least three vertices.
-/

namespace Chazelle.Separator

universe uV uF uD

@[expose] public section

open Equiv Finset Relation

namespace CombMap

variable {V : Type uV} {F : Type uF} {D : Type uD}

section Faces

variable [Fintype V] [DecidableEq V] [Fintype F] [Fintype D] [DecidableEq D]
variable {M : CombMap V F D}

/-- **The two sides of a non-tree edge are distinct faces** (planar maps). -/
theorem SpanTree.face_ne_of_coDart (T : SpanTree M) (hM : M.Planar) {d : D}
    (hd : d ∈ T.coDarts) : M.face d ≠ M.face (M.opp d) := by
  intro h
  apply T.not_eqvGen_faceRel hM (S := ∅) (fun _ h => by simp at h) (Finset.empty_subset _) hd
    (Finset.notMem_empty d)
  rw [h]; exact EqvGen.refl _

omit [Fintype V] [DecidableEq V] [Fintype F] [Fintype D] [DecidableEq D] in
/-- A tree dart joins two different levels, so it is not a loop. -/
theorem SpanTree.head_ne_vert_of_isTreeDart (T : SpanTree M) {d : D} (hd : T.IsTreeDart d) :
    M.head d ≠ M.vert d := by
  obtain ⟨v, hv, rfl | rfl⟩ := hd
  · intro h
    have := T.level_head_par v hv
    rw [h, T.vert_par v hv] at this
    omega
  · intro h
    have := T.level_head_par v hv
    rw [M.head_opp, T.vert_par v hv] at h
    have h' : M.vert (M.opp (T.par v)) = M.head (T.par v) := rfl
    rw [h'] at h
    rw [← h] at this
    omega

/-- **The two sides of a loop are distinct faces** (planar maps). -/
theorem face_ne_of_loop (hM : M.Planar) {d : D} (hd : M.head d = M.vert d) :
    M.face d ≠ M.face (M.opp d) := by
  obtain ⟨T, -, -⟩ := M.exists_bfsTree hM.1 (M.vert d)
  exact T.face_ne_of_coDart hM ((T.mem_coDarts).mpr
    (fun h => T.head_ne_vert_of_isTreeDart h hd))

/-- Replacing the parallel dart `d` by `d'` in a spanning tree. -/
def SpanTree.swapPar (T : SpanTree M) (d d' : D) (h1 : M.vert d = M.vert d')
    (h2 : M.head d = M.head d') : SpanTree M where
  root := T.root
  level := T.level
  par v := if T.par v = d then d' else if T.par v = M.opp d then M.opp d' else T.par v
  level_root := T.level_root
  vert_par v hv := by
    split_ifs with ha hb
    · rw [← h1, ← ha]; exact T.vert_par v hv
    · show M.head d' = v
      rw [← h2]
      show M.vert (M.opp d) = v
      rw [← hb]; exact T.vert_par v hv
    · exact T.vert_par v hv
  level_head_par v hv := by
    split_ifs with ha hb
    · rw [← h2, ← ha]; exact T.level_head_par v hv
    · have : M.head (M.opp d') = M.head (T.par v) := by
        rw [M.head_opp, hb, M.head_opp, h1]
      rw [this]; exact T.level_head_par v hv
    · exact T.level_head_par v hv

/-- **The two sides of one of two parallel edges are distinct faces** (planar maps). -/
theorem face_ne_of_parallel (hM : M.Planar) {d d' : D} (hne : d ≠ d')
    (h1 : M.vert d = M.vert d') (h2 : M.head d = M.head d') :
    M.face d ≠ M.face (M.opp d) := by
  obtain ⟨T0, -, -⟩ := M.exists_bfsTree hM.1 (M.vert d)
  set T := T0.swapPar d d' h1 h2
  have hloopfree : ∀ v, v ≠ T0.root → M.head (T0.par v) ≠ M.vert (T0.par v) := fun v hv =>
    T0.head_ne_vert_of_isTreeDart ⟨v, hv, Or.inl rfl⟩
  have hTpar : ∀ v, T.par v = if T0.par v = d then d' else
      if T0.par v = M.opp d then M.opp d' else T0.par v := fun v => rfl
  refine T.face_ne_of_coDart hM ((T.mem_coDarts).mpr ?_)
  rintro ⟨v, hv, h | h⟩
  · -- `d = par v`
    rw [hTpar] at h
    split_ifs at h with ha hb
    · exact hne h
    · -- `d = opp d'` makes `d`, hence `T0.par v = opp d`, a loop
      apply hloopfree v hv
      rw [hb, M.head_opp]
      show M.vert d = M.head d
      calc M.vert d = M.vert d' := h1
        _ = M.head (M.opp d') := (M.head_opp d').symm
        _ = M.head d := by rw [← h]
    · exact ha h.symm
  · -- `d = opp (par v)`
    have h' : T.par v = M.opp d := by rw [h, M.opp_opp]
    rw [hTpar] at h'
    split_ifs at h' with ha hb
    · -- `d' = opp d` makes `T0.par v = d` a loop
      apply hloopfree v hv
      rw [ha]
      have : M.vert d = M.vert (M.opp d) := by rw [h1, h']
      exact this.symm
    · exact hne (M.opp_injective h').symm
    · exact hb h'

end Faces

/-! ### Removing loops and parallel edges -/

section Simplify

variable [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
/-- A lone loop (a vertex whose only darts are those of one loop) forces a single vertex. -/
theorem card_vert_eq_one_of_lone_loop [Fintype D] {F : Type uF} (M : CombMap V F D)
    (hM : M.Connected) {d : D} (hr : M.rot d = M.opp d ∧ M.rot (M.opp d) = d) :
    Fintype.card V ≤ 1 := by
  have hall : ∀ x, x = d ∨ x = M.opp d := by
    intro x
    refine hM {y | y = d ∨ y = M.opp d} ?_ ?_ d (Or.inl rfl) x
    · rintro y (rfl | rfl)
      · exact Or.inr hr.1
      · exact Or.inl hr.2
    · rintro y (rfl | rfl)
      · exact Or.inr rfl
      · exact Or.inl (M.opp_opp _)
  have hv : M.vert (M.opp d) = M.vert d := by
    rw [← hr.1, M.vert_rot]
  rw [Fintype.card_le_one_iff]
  intro a b
  obtain ⟨x, rfl⟩ := M.vert_surj a
  obtain ⟨y, rfl⟩ := M.vert_surj b
  rcases hall x with rfl | rfl <;> rcases hall y with rfl | rfl <;> simp [hv]

/-- **Simplification.**  A planar map on at least two vertices has a loopless planar map without
multiple edges on the same vertices with the same underlying simple graph. -/
theorem exists_simple :
    ∀ (n : ℕ) {F : Type uF} {D : Type uD} [Fintype F] [DecidableEq F] [Fintype D]
      [DecidableEq D] (M : CombMap V F D), M.Planar → Fintype.card D ≤ n →
      2 ≤ Fintype.card V →
      ∃ (F' : Type uF) (D' : Type uD) (_ : Fintype F') (_ : DecidableEq F') (_ : Fintype D')
        (_ : DecidableEq D') (M' : CombMap V F' D'),
        M'.Planar ∧ M'.Loopless ∧ M'.NoMultiEdge ∧ M'.graph = M.graph := by
  intro n
  induction n with
  | zero =>
    intro F D _ _ _ _ M hM hn hV
    have hD : IsEmpty D := Fintype.card_eq_zero_iff.mp (by omega)
    obtain ⟨v⟩ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨d, _⟩ := M.vert_surj v
    exact hD.elim d
  | succ n ih =>
    intro F D _ _ _ _ M hM hn hV
    by_cases hsimple : M.Loopless ∧ M.NoMultiEdge
    · exact ⟨F, D, inferInstance, inferInstance, inferInstance, inferInstance, M, hM,
        hsimple.1, hsimple.2, rfl⟩
    -- find a dart to delete
    have hbad : ∃ d, M.face d ≠ M.face (M.opp d) ∧
        ¬ (M.rot d = M.opp d ∧ M.rot (M.opp d) = d) ∧
        ∀ u w, M.graph.Adj u w → ∃ e, e ≠ d ∧ e ≠ M.opp d ∧ M.vert e = u ∧ M.head e = w := by
      have hlone : ∀ d, ¬ (M.rot d = M.opp d ∧ M.rot (M.opp d) = d) := fun d h => by
        have := M.card_vert_eq_one_of_lone_loop hM.1 h; omega
      simp only [Loopless, NoMultiEdge, not_and_or, not_forall] at hsimple
      rcases hsimple with ⟨d, hd⟩ | ⟨d, d', h1, h2, hne⟩
      · have hd' : M.head d = M.vert d := not_not.mp hd
        refine ⟨d, face_ne_of_loop hM hd', hlone d, ?_⟩
        rintro u w ⟨huw, e, rfl, rfl⟩
        refine ⟨e, fun h => huw ?_, fun h => huw ?_, rfl, rfl⟩
        · subst h; exact hd'.symm
        · subst h; rw [M.head_opp]; exact hd'
      · refine ⟨d, face_ne_of_parallel hM hne h1 h2, hlone d, ?_⟩
        have hnl : M.vert d ≠ M.head d → d' ≠ M.opp d := by
          intro hnl h
          apply hnl
          show M.vert d = M.vert (M.opp d)
          rw [h1, h]
        rintro u w ⟨huw, e, rfl, rfl⟩
        by_cases he : e = d
        · subst he
          exact ⟨d', Ne.symm hne, hnl huw, h1.symm, h2.symm⟩
        · by_cases he' : e = M.opp d
          · subst he'
            have huw' : M.vert d ≠ M.head d := by
              intro h; apply huw; rw [M.head_opp]; exact h.symm
            refine ⟨M.opp d', fun h => hnl huw' (by rw [← h, M.opp_opp]),
              fun h => hne (M.opp_injective h).symm, ?_, ?_⟩
            · show M.head d' = M.head d
              exact h2.symm
            · rw [M.head_opp, M.head_opp]; exact h1.symm
          · exact ⟨e, he, he', rfl, rfl⟩
    obtain ⟨d, hn', hloop, hadj⟩ := hbad
    set M₀ := M.deleteEdge hn' hloop
    have hM₀ : M₀.Planar := M.deleteEdge_planar hn' hloop hM
    have hcard : Fintype.card {x // M.Keep d x} + 2 = Fintype.card D :=
      M.deleteEdge_card_darts (n := d)
    obtain ⟨F', D', i1, i2, i3, i4, M', h1, h2, h3, h4⟩ := ih M₀ hM₀ (by omega) hV
    refine ⟨F', D', i1, i2, i3, i4, M', h1, h2, h3, h4.trans ?_⟩
    ext u w
    constructor
    · rintro ⟨huw, x, rfl, rfl⟩
      exact ⟨huw, x.1, rfl, rfl⟩
    · intro h
      obtain ⟨e, he1, he2, rfl, rfl⟩ := hadj u w h
      exact ⟨h.1, ⟨e, he1, he2⟩, rfl, rfl⟩

end Simplify

/-! ### Counting the edges of the underlying graph -/

section Count

variable [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D] (M : CombMap V F D)

omit [Fintype V] in
/-- In a simple map, the edges of the underlying graph are the edges of the map. -/
theorem two_mul_ncard_edgeSet_of_simple (hl : M.Loopless) (hm : M.NoMultiEdge) :
    2 * M.graph.edgeSet.ncard = Fintype.card D := by
  classical
  set f : D → Sym2 V := fun d => s(M.vert d, M.head d)
  have hrange : M.graph.edgeSet = ((Finset.univ.image f : Finset (Sym2 V)) : Set (Sym2 V)) := by
    ext z
    induction z using Sym2.ind with
    | _ u w =>
    rw [SimpleGraph.mem_edgeSet, Finset.coe_image, Finset.coe_univ, Set.image_univ]
    constructor
    · rintro ⟨-, d, rfl, rfl⟩
      exact ⟨d, rfl⟩
    · rintro ⟨d, hd⟩
      rcases Sym2.eq_iff.mp hd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨fun h => hl d h.symm, d, rfl, rfl⟩
      · exact ⟨fun h => hl d h, M.opp d, rfl, M.head_opp d⟩
  have hfib : ∀ d, Finset.univ.filter (fun e => f e = f d) = {d, M.opp d} := by
    intro d
    ext e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, f]
    constructor
    · intro h
      rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl (hm e d h1 h2)
      · right
        have := hm (M.opp e) d (by rw [← h2]; rfl) (by rw [M.head_opp, h1])
        rw [← this, M.opp_opp]
    · rintro (rfl | rfl)
      · rfl
      · rw [M.head_opp]; exact Sym2.eq_swap
  rw [hrange, Set.ncard_coe_finset]
  have hcard := Finset.card_eq_sum_card_image f Finset.univ
  rw [Finset.card_univ] at hcard
  rw [hcard, Finset.sum_congr rfl (g := fun _ => 2), Finset.sum_const, smul_eq_mul, mul_comm]
  intro b hb
  obtain ⟨d, -, rfl⟩ := Finset.mem_image.mp hb
  rw [hfib d, Finset.card_pair (M.opp_ne d).symm]

end Count

/-- **The underlying simple graph of a planar map on `V ≥ 3` vertices has at most `3V − 6`
edges.** -/
theorem graph_ncard_edgeSet_le [Fintype V] [DecidableEq V] [Fintype F] [DecidableEq F]
    [Fintype D] [DecidableEq D] (M : CombMap V F D) (hM : M.Planar) (hV : 3 ≤ Fintype.card V) :
    (M.graph.edgeSet.ncard : ℤ) ≤ 3 * Fintype.card V - 6 := by
  obtain ⟨F', D', _, _, _, _, M', h1, h2, h3, h4⟩ :=
    exists_simple (Fintype.card D) M hM le_rfl (by omega)
  have hE := M'.two_mul_ncard_edgeSet_of_simple h2 h3
  have hN := M'.two_mul_numE
  have hB := M'.numE_le_of_simple h1 h2 h3 hV
  rw [h4] at hE
  have : M.graph.edgeSet.ncard = M'.numE := by omega
  rw [this]; exact hB

end CombMap

end

end Chazelle.Separator
