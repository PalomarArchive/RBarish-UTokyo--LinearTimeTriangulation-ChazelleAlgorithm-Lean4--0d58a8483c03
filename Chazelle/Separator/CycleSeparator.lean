module

public import Chazelle.Separator.Cotree

/-!
# The fundamental-cycle separator (planar separators, part 3c)

Let `M` be a planar map with a rooted spanning tree `T` and vertex weights `w`.  Every vertex
`v` sends its weight to one face `fv v` around it.  For a non-tree dart `d`, `cross d` is the side
of the fundamental cycle of `d` entered through `d` (`Cotree.lean`), of weight `crossWeight w d`;
the two sides of an edge carry the whole weight (`crossWeight_add_opp`).

* **Centroid face** (`exists_centroid`): some face `f` has every side `cross d` entered through a
  non-tree dart `d` of `f` of weight at most half the total.  (Take a heavy side `cross d` with
  as few faces as possible; the face entered through `d` is a centroid, by the nesting of
  sides `cross_subset`.)
* **Separator of a face** (`sepSet f`): the vertices on the tree paths from the corners of `f`
  to the root.  Every vertex `v` off `sepSet f` lies on the far side of exactly one non-tree
  dart of `f` (`exists_label`, `label_unique`), and the two endpoints of an edge off
  `sepSet f` get the same dart (`label_adj`, the Jordan property of `Cotree.lean`).
* `exists_face_separator`: the resulting labelling, each class of weight `≤ W/2`.
* `card_sepSet_filter_le`: `sepSet f` has at most `deg f` vertices on each level.
* The packing lemma `exists_packing` and `exists_partition_of_labeling` turn a labelling
  with classes of weight `≤ 2W/3` into a partition `A, B, S` with no `A`–`B` edge.
* `cycle_separator`: **Lipton–Tarjan's Lemma 2, three-path form.**  A planar map whose faces have
  degree at most `3`, with a spanning tree of depth `≤ r`, has a separator `S` with
  `|S| ≤ 3 (r + 1)` whose removal leaves two parts of weight `≤ 2W/3` with no edge between them.
-/

namespace Chazelle.Separator

@[expose] public section

open Equiv Finset Relation

/-! ### Packing groups into two parts -/

section Packing

variable {ι : Type*}

/-- Items of weight `≤ W/3` with total `≥ W/3` contain a sub-collection of weight in
`[W/3, 2W/3)`. -/
theorem exists_sub_between [DecidableEq ι] (c : ι → ℕ) (W : ℕ) (hW : 0 < W)
    (s : Finset ι) (hc : ∀ i ∈ s, 3 * c i < W) (hs : W ≤ 3 * ∑ i ∈ s, c i) :
    ∃ J ⊆ s, W ≤ 3 * ∑ i ∈ J, c i ∧ 3 * ∑ i ∈ J, c i < 2 * W := by
  induction s using Finset.induction_on with
  | empty => simp at hs; omega
  | insert a s ha ih =>
    by_cases h : W ≤ 3 * ∑ i ∈ s, c i
    · obtain ⟨J, hJ, h1, h2⟩ := ih (fun i hi => hc i (Finset.mem_insert_of_mem hi)) h
      exact ⟨J, hJ.trans (Finset.subset_insert _ _), h1, h2⟩
    · refine ⟨insert a s, le_rfl, hs, ?_⟩
      rw [Finset.sum_insert ha]
      have := hc a (Finset.mem_insert_self _ _)
      omega

/-- **Packing.**  Items of weights `c i` with `3 c i ≤ 2W` and total `≤ W` split into two
collections each of weight `≤ 2W/3`. -/
theorem exists_packing [DecidableEq ι] (c : ι → ℕ) (W : ℕ) (s : Finset ι)
    (hsum : ∑ i ∈ s, c i ≤ W) (hc : ∀ i ∈ s, 3 * c i ≤ 2 * W) :
    ∃ J ⊆ s, 3 * ∑ i ∈ J, c i ≤ 2 * W ∧ 3 * ∑ i ∈ s \ J, c i ≤ 2 * W := by
  by_cases hbig : ∃ i ∈ s, W ≤ 3 * c i
  · obtain ⟨i, hi, hci⟩ := hbig
    refine ⟨{i}, Finset.singleton_subset_iff.mpr hi, by simpa using hc i hi, ?_⟩
    have := Finset.sum_sdiff (f := c) (Finset.singleton_subset_iff.mpr hi)
    rw [Finset.sum_singleton] at this
    omega
  · push Not at hbig
    by_cases hsmall : 3 * ∑ i ∈ s, c i ≤ 2 * W
    · exact ⟨∅, Finset.empty_subset _, by simp, by simpa using hsmall⟩
    · have hW : 0 < W := by
        rcases Nat.eq_zero_or_pos W with h | h
        · subst h; omega
        · exact h
      obtain ⟨J, hJ, h1, h2⟩ := exists_sub_between c W hW s hbig (by omega)
      refine ⟨J, hJ, by omega, ?_⟩
      have := Finset.sum_sdiff (f := c) hJ
      omega

/-- **From a labelling to a two-part separator.**  If the vertices off `S` are labelled so that
adjacent vertices off `S` get equal labels and every label class has weight `≤ 2W/3`, then
`V \ S` splits into `A`, `B` of weight `≤ 2W/3` each with no adjacency between them. -/
theorem exists_partition_of_labeling {V : Type*} [Fintype V] [DecidableEq V] [DecidableEq ι]
    (S : Finset V) (lab : V → ι) (adj : V → V → Prop)
    (hadj : ∀ u v, adj u v → u ∉ S → v ∉ S → lab u = lab v) (w : V → ℕ)
    (hgroup : ∀ i, 3 * ∑ v ∈ Finset.univ.filter (fun v => v ∉ S ∧ lab v = i), w v ≤
      2 * ∑ v, w v) :
    ∃ A B : Finset V, Disjoint A B ∧ Disjoint A S ∧ Disjoint B S ∧ A ∪ B ∪ S = Finset.univ ∧
      (∀ u v, adj u v → u ∈ A → v ∉ B) ∧
      3 * ∑ v ∈ A, w v ≤ 2 * ∑ v, w v ∧ 3 * ∑ v ∈ B, w v ≤ 2 * ∑ v, w v := by
  set W := ∑ v, w v
  set out := Finset.univ.filter (fun v => v ∉ S)
  set s := out.image lab
  set c : ι → ℕ := fun i => ∑ v ∈ Finset.univ.filter (fun v => v ∉ S ∧ lab v = i), w v
  have hfib : ∀ J ⊆ s, ∑ v ∈ out.filter (fun v => lab v ∈ J), w v = ∑ i ∈ J, c i := by
    intro J _
    rw [← Finset.sum_fiberwise_of_maps_to (s := out.filter (fun v => lab v ∈ J)) (t := J)
      (g := lab) (fun v hv => (Finset.mem_filter.mp hv).2)]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext v
    simp only [out, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2 ▸ hi⟩, h2⟩
  have hsum : ∑ i ∈ s, c i ≤ W := by
    rw [← hfib s le_rfl]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)
  obtain ⟨J, hJ, h1, h2⟩ := exists_packing c W s hsum (fun i _ => hgroup i)
  refine ⟨out.filter (fun v => lab v ∈ J), out.filter (fun v => lab v ∉ J), ?_, ?_, ?_, ?_, ?_,
    ?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro v h1 h2
    exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  · rw [Finset.disjoint_left]
    intro v h1 h2
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2 h2
  · rw [Finset.disjoint_left]
    intro v h1 h2
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2 h2
  · ext v
    simp only [out, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    by_cases hv : v ∈ S
    · exact Or.inr hv
    · by_cases hl : lab v ∈ J
      · exact Or.inl (Or.inl ⟨hv, hl⟩)
      · exact Or.inl (Or.inr ⟨hv, hl⟩)
  · intro u v huv hu hv
    simp only [out, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
    exact hv.2 (hadj u v huv hu.1 hv.1 ▸ hu.2)
  · rw [hfib J hJ]; exact h1
  · have hsd : out.filter (fun v => lab v ∉ J) = out.filter (fun v => lab v ∈ s \ J) := by
      ext v
      simp only [s, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_image]
      constructor
      · rintro ⟨hv, h⟩; exact ⟨hv, ⟨v, hv, rfl⟩, h⟩
      · rintro ⟨hv, -, h⟩; exact ⟨hv, h⟩
    rw [hsd, hfib (s \ J) Finset.sdiff_subset]
    exact h2

end Packing

namespace CombMap

variable {V F D : Type*} (M : CombMap V F D)

/-- A chosen dart at each vertex. -/
noncomputable def vdart (v : V) : D := Classical.choose (M.vert_surj v)

/-- The chosen dart of a vertex is at that vertex. -/
theorem vert_vdart (v : V) : M.vert (M.vdart v) = v := Classical.choose_spec (M.vert_surj v)

/-- The face receiving the weight of a vertex. -/
noncomputable def fv (v : V) : F := M.face (M.vdart v)

namespace SpanTree

variable [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D] [Fintype F] [DecidableEq F]
variable {M} (T : SpanTree M)

/-! ### Weights of sides and the centroid face -/

/-- The weight of the vertices whose chosen face is on the side `cross d`. -/
noncomputable def crossWeight (w : V → ℕ) (d : D) : ℕ :=
  ∑ v ∈ Finset.univ.filter (fun v => M.fv v ∈ T.cross d), w v

/-- The two sides of a non-tree edge carry the total weight. -/
theorem crossWeight_add_opp (hM : M.Planar) (w : V → ℕ) {d : D} (hd : d ∈ T.coDarts) :
    T.crossWeight w d + T.crossWeight w (M.opp d) = ∑ v, w v := by
  unfold crossWeight
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun v => M.fv v ∈ T.cross d)]
  congr 1
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext v
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h h'; exact T.notMem_cross_opp hM hd h' h
  · intro h; exact (T.mem_cross_or hM hd _).resolve_left h

/-- **Centroid face.**  Some face `f` has every side entered through one of its non-tree darts
of weight at most half the total. -/
theorem exists_centroid (hM : M.Planar) (w : V → ℕ) :
    ∃ f : F, ∀ d ∈ T.coDarts, M.face d = f → 2 * T.crossWeight w d ≤ ∑ v, w v := by
  classical
  set P := T.coDarts.filter (fun d => ∑ v, w v < 2 * T.crossWeight w d)
  by_cases hP : P.Nonempty
  · obtain ⟨d, hdP, hmin⟩ := P.exists_min_image (fun d => (T.cross d).card) hP
    have hd : d ∈ T.coDarts := (Finset.mem_filter.mp hdP).1
    have hdw := (Finset.mem_filter.mp hdP).2
    refine ⟨M.face (M.opp d), fun d' hd' hf => ?_⟩
    by_contra hlt
    push Not at hlt
    have hd'P : d' ∈ P := Finset.mem_filter.mpr ⟨hd', hlt⟩
    by_cases hdd : d' = M.opp d
    · subst hdd
      have := T.crossWeight_add_opp hM w hd
      omega
    · have hsub := T.cross_subset hM hd hd' hf hdd
      have hssub : T.cross d' ⊂ T.cross d := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq => ?_⟩
        have h1 : M.face (M.opp d) ∈ T.cross d := T.face_opp_mem_cross d
        rw [← heq, ← hf] at h1
        exact T.face_notMem_cross hM hd' h1
      have := hmin d' hd'P
      have := Finset.card_lt_card hssub
      omega
  · have hV := card_vert_pos hM
    obtain ⟨v⟩ : Nonempty V := Fintype.card_pos_iff.mp hV
    refine ⟨M.fv v, fun d hd _ => ?_⟩
    by_contra hlt
    push Not at hlt
    exact hP ⟨d, Finset.mem_filter.mpr ⟨hd, hlt⟩⟩

/-! ### The separator of a face and the labelling -/

/-- The vertices on the tree paths from the corners of the face `f` to the root. -/
noncomputable def sepSet (f : F) : Finset V :=
  haveI := Classical.decPred (fun v : V => ∃ e, M.face e = f ∧ T.IsAnc v (M.vert e))
  Finset.univ.filter (fun v => ∃ e, M.face e = f ∧ T.IsAnc v (M.vert e))

omit [Fintype D] [DecidableEq D] [Fintype F] [DecidableEq F] in
/-- Membership in the separator of a face: an ancestor of a corner of the face. -/
theorem mem_sepSet {f : F} {v : V} : v ∈ T.sepSet f ↔ ∃ e, M.face e = f ∧ T.IsAnc v (M.vert e) := by
  simp [sepSet]

omit [Fintype D] [DecidableEq D] [Fintype F] [DecidableEq F] in
/-- A vertex off `sepSet f` is not on the root path of any corner of `f`. -/
theorem not_isAnc_of_notMem_sepSet {f : F} {v : V} (hv : v ∉ T.sepSet f) {e : D}
    (he : M.face e = f) : ¬ T.IsAnc v (M.vert e) := fun h => hv (T.mem_sepSet.mpr ⟨e, he, h⟩)

omit [Fintype D] [DecidableEq D] [Fintype F] [DecidableEq F] in
/-- A vertex off `sepSet f` is not on the root path of the head of a dart of `f`. -/
theorem not_isAnc_head_of_notMem_sepSet {f : F} {v : V} (hv : v ∉ T.sepSet f) {e : D}
    (he : M.face e = f) : ¬ T.IsAnc v (M.head e) := by
  rw [← M.vert_fperm]
  exact T.not_isAnc_of_notMem_sepSet hv (by rw [M.face_fperm_apply]; exact he)

omit [DecidableEq F] in
/-- Every vertex off `sepSet f` has its chosen face on the far side of some non-tree dart of
`f`. -/
theorem exists_label (hM : M.Planar) {f : F} {v : V} (hv : v ∉ T.sepSet f) :
    ∃ d ∈ T.coDarts, M.face d = f ∧ M.fv v ∈ T.cross d := by
  have hfv : M.fv v ≠ f := by
    intro h
    exact T.not_isAnc_of_notMem_sepSet hv h (by rw [M.vert_vdart]; exact T.isAnc_refl v)
  set U : Set F := {g | g = f ∨ ∃ d ∈ T.coDarts, M.face d = f ∧ g ∈ T.cross d}
  have hstep : ∀ x y, M.faceRel T.coDarts x y → x ∈ U → y ∈ U := by
    rintro x y ⟨e, he, rfl, rfl⟩ hx
    rcases hx with hx | ⟨d, hd, hdf, hxd⟩
    · exact Or.inr ⟨e, he, hx, T.face_opp_mem_cross e⟩
    · by_cases h1 : e = d
      · subst h1; exact absurd hxd (T.face_notMem_cross hM hd)
      · by_cases h2 : e = M.opp d
        · subst h2; left; rw [M.opp_opp]; exact hdf
        · exact Or.inr ⟨d, hd, hdf, T.cross_closed (T.mem_Sd.mpr ⟨he, h1, h2⟩) hxd⟩
  have hmem : M.fv v ∈ U :=
    mem_of_eqvGen (M.faceRel T.coDarts) U hstep
      (fun x y hxy hy => hstep y x (faceRel_opp T.coDarts_oppClosed hxy) hy)
      (T.eqvGen_faceRel_coDarts hM.1 f (M.fv v)) (Or.inl rfl)
  rcases hmem with h | h
  · exact absurd h hfv
  · exact h

omit [DecidableEq F] in
/-- The far sides of distinct non-tree darts of one face are disjoint. -/
theorem label_unique (hM : M.Planar) {d d' : D} (hd : d ∈ T.coDarts) (hd' : d' ∈ T.coDarts)
    (hf : M.face d' = M.face d) {g : F} (hg : g ∈ T.cross d) (hg' : g ∈ T.cross d') :
    d = d' := by
  by_contra hne
  have hsub := T.cross_subset hM (T.opp_mem_coDarts hd) hd' (by rw [M.opp_opp]; exact hf)
    (by rw [M.opp_opp]; exact Ne.symm hne)
  exact T.notMem_cross_opp hM hd hg (hsub hg')

omit [DecidableEq F] in
/-- The two endpoints of an edge off `sepSet f` have their chosen faces on the same side of every
non-tree dart of `f`. -/
theorem label_adj {f : F} (e : D) (h1 : M.vert e ∉ T.sepSet f)
    (h2 : M.head e ∉ T.sepSet f) {d : D} (hd : d ∈ T.coDarts) (hdf : M.face d = f) :
    M.fv (M.vert e) ∈ T.cross d ↔ M.fv (M.head e) ∈ T.cross d := by
  have key := T.eqvGen_face_of_dart hd e
    (T.not_isAnc_of_notMem_sepSet h1 hdf) (T.not_isAnc_head_of_notMem_sepSet h1 hdf)
    (T.not_isAnc_of_notMem_sepSet h2 hdf) (T.not_isAnc_head_of_notMem_sepSet h2 hdf)
    (M.vert_vdart _) (M.vert_vdart _)
  rw [T.mem_cross, T.mem_cross]
  exact ⟨fun h => EqvGen.trans _ _ _ h key, fun h => EqvGen.trans _ _ _ h (EqvGen.symm _ _ key)⟩

omit [DecidableEq F] in
/-- **Jordan property of fundamental cycles** (planar maps).  Let `d` be a non-tree dart.  The
chosen face of every vertex lies on exactly one side of the fundamental cycle of `d`
(`cross d` or `cross (opp d)`), and the two endpoints of an edge off the tree paths from the
endpoints of `d` to the root (which contain the fundamental cycle) lie on the same side. -/
theorem fundamental_cycle_jordan (hM : M.Planar) {d : D} (hd : d ∈ T.coDarts) :
    (∀ v, M.fv v ∈ T.cross d ↔ M.fv v ∉ T.cross (M.opp d)) ∧
    ∀ e, ¬ T.IsAnc (M.vert e) (M.vert d) → ¬ T.IsAnc (M.vert e) (M.head d) →
      ¬ T.IsAnc (M.head e) (M.vert d) → ¬ T.IsAnc (M.head e) (M.head d) →
      (M.fv (M.vert e) ∈ T.cross d ↔ M.fv (M.head e) ∈ T.cross d) := by
  refine ⟨fun v => ⟨fun h => T.notMem_cross_opp hM hd h,
    fun h => (T.mem_cross_or hM hd _).resolve_right h⟩, fun e h1 h2 h3 h4 => ?_⟩
  have key := T.eqvGen_face_of_dart hd e h1 h2 h3 h4 (M.vert_vdart _) (M.vert_vdart _)
  rw [T.mem_cross, T.mem_cross]
  exact ⟨fun h => EqvGen.trans _ _ _ h key, fun h => EqvGen.trans _ _ _ h (EqvGen.symm _ _ key)⟩

/-- **The face separator.**  In a planar map with a spanning tree `T` and vertex weights `w`,
there are a face `f` and a labelling of the vertices off `sepSet f` (the tree paths from the
corners of `f` to the root) by non-tree darts of `f` such that the endpoints of every edge off
`sepSet f` have the same label and every label class has at most half the total weight. -/
theorem exists_face_separator (hM : M.Planar) (w : V → ℕ) :
    ∃ (f : F) (lab : V → D),
      (∀ v, v ∉ T.sepSet f → lab v ∈ T.coDarts ∧ M.face (lab v) = f) ∧
      (∀ e, M.vert e ∉ T.sepSet f → M.head e ∉ T.sepSet f → lab (M.vert e) = lab (M.head e)) ∧
      (∀ d, 2 * ∑ v ∈ Finset.univ.filter (fun v => v ∉ T.sepSet f ∧ lab v = d), w v ≤
        ∑ v, w v) := by
  classical
  obtain ⟨f, hf⟩ := T.exists_centroid hM w
  let lab : V → D := fun v =>
    if hv : v ∈ T.sepSet f then M.vdart v else Classical.choose (T.exists_label hM hv)
  have hlab : ∀ v (hv : v ∉ T.sepSet f),
      lab v ∈ T.coDarts ∧ M.face (lab v) = f ∧ M.fv v ∈ T.cross (lab v) := by
    intro v hv
    simp only [lab, dite_eq_right hv]
    obtain ⟨h1, h2, h3⟩ := Classical.choose_spec (T.exists_label hM hv)
    exact ⟨h1, h2, h3⟩
  refine ⟨f, lab, fun v hv => ⟨(hlab v hv).1, (hlab v hv).2.1⟩, ?_, ?_⟩
  · intro e h1 h2
    obtain ⟨a1, a2, a3⟩ := hlab _ h1
    obtain ⟨b1, b2, b3⟩ := hlab _ h2
    have : M.fv (M.head e) ∈ T.cross (lab (M.vert e)) := (T.label_adj e h1 h2 a1 a2).mp a3
    exact T.label_unique hM a1 b1 (b2.trans a2.symm) this b3
  · intro d
    by_cases hex : ∃ v, v ∉ T.sepSet f ∧ lab v = d
    · obtain ⟨v0, hv0, rfl⟩ := hex
      obtain ⟨a1, a2, _⟩ := hlab v0 hv0
      refine le_trans ?_ (hf _ a1 a2)
      unfold crossWeight
      refine Nat.mul_le_mul_left 2 (Finset.sum_le_sum_of_subset_of_nonneg ?_
        (fun _ _ _ => Nat.zero_le _))
      intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      rw [← hv.2]
      exact (hlab v hv.1).2.2
    · push Not at hex
      rw [Finset.sum_eq_zero]
      · omega
      · intro v hv
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
        exact absurd hv.2 (hex v hv.1)

omit [DecidableEq D] [Fintype F] in
/-- The separator of a face has at most `deg f` vertices on each level (levels shifted by
`c`). -/
theorem card_sepSet_filter_shift_le (f : F) (c : ℕ) (I : Finset ℕ) :
    ((T.sepSet f).filter (fun v => T.level v + c ∈ I)).card ≤ M.faceDeg f * I.card := by
  classical
  set E := Finset.univ.filter (fun e => M.face e = f)
  have hsub : (T.sepSet f).filter (fun v => T.level v + c ∈ I) ⊆
      E.biUnion (fun e => Finset.univ.filter
        (fun v => T.IsAnc v (M.vert e) ∧ T.level v + c ∈ I)) := by
    intro v hv
    simp only [Finset.mem_filter, mem_sepSet] at hv
    obtain ⟨⟨e, he, hanc⟩, hl⟩ := hv
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, E]
    exact ⟨e, he, hanc, hl⟩
  refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
  rw [faceDeg, ← smul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum (fun e _ => ?_)
  refine Finset.card_le_card_of_injOn (fun v => T.level v + c) ?_ ?_
  · intro v hv
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hv
    exact hv.2
  · intro v hv v' hv' hl
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hv hv'
    exact T.eq_of_isAnc_of_level_eq hv.1 hv'.1 (by simpa using hl)

omit [DecidableEq D] [Fintype F] in
/-- The separator of a face has at most `deg f` vertices on each level. -/
theorem card_sepSet_filter_le (f : F) (I : Finset ℕ) :
    ((T.sepSet f).filter (fun v => T.level v ∈ I)).card ≤ M.faceDeg f * I.card := by
  simpa using T.card_sepSet_filter_shift_le f 0 I

/-- **Lipton–Tarjan's Lemma 2 (three-path form).**  Let `M` be a planar map all of whose faces
have degree at most `3`, with a rooted spanning tree of depth at most `r` and vertex weights `w`
of total `W`.  Then the vertices split into `A`, `B`, `S` with no edge between `A` and `B`,
`w(A), w(B) ≤ 2W/3` and `|S| ≤ 3 (r + 1)`. -/
theorem cycle_separator (hM : M.Planar) (hdeg : ∀ g, M.faceDeg g ≤ 3)
    (r : ℕ) (hr : ∀ v, T.level v ≤ r) (w : V → ℕ) :
    ∃ A B S : Finset V, Disjoint A B ∧ Disjoint A S ∧ Disjoint B S ∧
      A ∪ B ∪ S = Finset.univ ∧ (∀ e, M.vert e ∈ A → M.head e ∉ B) ∧
      3 * ∑ v ∈ A, w v ≤ 2 * ∑ v, w v ∧ 3 * ∑ v ∈ B, w v ≤ 2 * ∑ v, w v ∧
      S.card ≤ 3 * (r + 1) := by
  classical
  obtain ⟨f, lab, -, hadj, hgroup⟩ := T.exists_face_separator hM w
  obtain ⟨A, B, h1, h2, h3, h4, h5, h6, h7⟩ := exists_partition_of_labeling (T.sepSet f) lab
    (fun u v => ∃ e, M.vert e = u ∧ M.head e = v)
    (by rintro u v ⟨e, rfl, rfl⟩ hu hv; exact hadj e hu hv) w
    (fun d => by have := hgroup d; omega)
  refine ⟨A, B, T.sepSet f, h1, h2, h3, h4, fun e he => h5 _ _ ⟨e, rfl, rfl⟩ he, h6, h7, ?_⟩
  have hfilter : (T.sepSet f).filter (fun v => T.level v ∈ Finset.range (r + 1)) = T.sepSet f := by
    ext v; simp only [Finset.mem_filter, Finset.mem_range, and_iff_left_iff_imp]
    intro _; have := hr v; omega
  have := T.card_sepSet_filter_le f (Finset.range (r + 1))
  rw [hfilter, Finset.card_range] at this
  exact this.trans (Nat.mul_le_mul_right _ (hdeg f))

end SpanTree

end CombMap

end

end Chazelle.Separator
