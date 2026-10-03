module

public import Chazelle.Chain.DualTree

/-!
# Contraction: the regions of a coarser submap

Domain-parametrised port of the second half of `Chazelle/Visibility/DualTree.lean`
(`SameRegion`, `sameRegion_iff_reflTransGen`, `subset_iff_reflTransGen`) to a `ChordSystem D F`.

For submaps `T ⊆ S ⊆ F`, two regions `U, V` of `S` lie in a common region of the coarser
submap `T` iff they are joined, in the dual graph of `S`, by a walk whose edges all come from
chords of `S \ T` (`ChordSystem.sameRegion_iff_reflTransGen`).  This is the formal content of
the paper's "the dual graph of a submap is obtained by contracting the edges of the visibility
tree that correspond to the removed chords" (p. 495): a region of `T` is the union of the
regions of `S` in one component of the forest obtained by keeping only the edges of `S \ T`.

The chain instance is `Chain.sameRegion_iff_reflTransGen`.
-/

namespace Chazelle.Chain

@[expose] public section

open Set Filter Topology Metric

variable {D : Set Point} {F : Set (Set Point)}

/-- Adjacency in the dual graph of `S` *through a chord of `E`*: two distinct regions of `S`
touched by a common chord of `E`.  (`DualAdjIn D S = DualAdjViaIn D S S`.) -/
def DualAdjViaIn (D : Set Point) (S E : Set (Set Point)) (U V : Set Point) : Prop :=
  U ∈ regionsIn D S ∧ V ∈ regionsIn D S ∧ U ≠ V ∧ ∃ c ∈ E, TouchesIn D c U ∧ TouchesIn D c V

theorem dualAdjIn_iff_dualAdjViaIn (D : Set Point) (S : Set (Set Point)) (U V : Set Point) :
    DualAdjIn D S U V ↔ DualAdjViaIn D S S U V := Iff.rfl

theorem DualAdjViaIn.symm {S E : Set (Set Point)} {U V : Set Point}
    (h : DualAdjViaIn D S E U V) : DualAdjViaIn D S E V U := by
  obtain ⟨hU, hV, hne, c, hc, h1, h2⟩ := h
  exact ⟨hV, hU, hne.symm, c, hc, h2, h1⟩

theorem DualAdjViaIn.mono {S E E' : Set (Set Point)} (hE : E ⊆ E') {U V : Set Point}
    (h : DualAdjViaIn D S E U V) : DualAdjViaIn D S E' U V := by
  obtain ⟨hU, hV, hne, c, hc, h1, h2⟩ := h
  exact ⟨hU, hV, hne, c, hE hc, h1, h2⟩

/-- The reflexive-transitive closure of a symmetric relation is symmetric. -/
theorem reflTransGen_symm {α : Type} {r : α → α → Prop} (hr : ∀ a b, r a b → r b a) {a b : α}
    (h : Relation.ReflTransGen r a b) : Relation.ReflTransGen r b a := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact Relation.ReflTransGen.head (hr _ _ hbc) ih

/-- Two sets lie in a common region of the submap `T` of the domain `D`. -/
def SameRegionIn (D : Set Point) (T : Set (Set Point)) (U V : Set Point) : Prop :=
  ∃ W ∈ regionsIn D T, U ⊆ W ∧ V ⊆ W

theorem SameRegionIn.symm {T : Set (Set Point)} {U V : Set Point}
    (h : SameRegionIn D T U V) : SameRegionIn D T V U := by
  obtain ⟨W, hW, h1, h2⟩ := h
  exact ⟨W, hW, h2, h1⟩

theorem SameRegionIn.mono {T : Set (Set Point)} {U V U' V' : Set Point}
    (h : SameRegionIn D T U V) (hU : U' ⊆ U) (hV : V' ⊆ V) : SameRegionIn D T U' V' := by
  obtain ⟨W, hW, h1, h2⟩ := h
  exact ⟨W, hW, hU.trans h1, hV.trans h2⟩

/-- Two regions containing a common nonempty set coincide. -/
theorem regionsIn_eq_of_subset {T : Set (Set Point)} {W W' : Set Point}
    (hW : W ∈ regionsIn D T) (hW' : W' ∈ regionsIn D T) {U : Set Point} (hU : U.Nonempty)
    (h1 : U ⊆ W) (h2 : U ⊆ W') : W = W' := by
  obtain ⟨p, hp⟩ := hU
  rw [regionsIn_eq_component hW (h1 hp), regionsIn_eq_component hW' (h2 hp)]

theorem SameRegionIn.trans {T : Set (Set Point)} {U V X : Set Point}
    (h1 : SameRegionIn D T U V) (h2 : SameRegionIn D T V X) (hV : V.Nonempty) :
    SameRegionIn D T U X := by
  obtain ⟨W, hW, hUW, hVW⟩ := h1
  obtain ⟨W', hW', hVW', hXW'⟩ := h2
  rw [regionsIn_eq_of_subset hW hW' hV hVW hVW'] at hUW
  exact ⟨W', hW', hUW, hXW'⟩

/-- Every region of a submap lies in a region of any coarser submap. -/
theorem exists_regionsIn_superset {S T : Set (Set Point)} (hT : T ⊆ S)
    {U : Set Point} (hU : U ∈ regionsIn D S) : ∃ W ∈ regionsIn D T, U ⊆ W := by
  obtain ⟨u, hu, rfl⟩ := hU
  have huT : u ∈ freeIn D T := freeIn_anti D hT hu
  exact ⟨_, mem_regionsIn huT, connectedComponentIn_mono u (freeIn_anti D hT)⟩

theorem sameRegionIn_self {S T : Set (Set Point)} (hT : T ⊆ S) {U : Set Point}
    (hU : U ∈ regionsIn D S) : SameRegionIn D T U U := by
  obtain ⟨W, hW, hUW⟩ := exists_regionsIn_superset hT hU
  exact ⟨W, hW, hUW, hUW⟩

/-- Two regions of `T` lie in a common region of `T` iff they are equal. -/
theorem sameRegionIn_iff_eq {T : Set (Set Point)} {U V : Set Point}
    (hU : U ∈ regionsIn D T) (hV : V ∈ regionsIn D T) : SameRegionIn D T U V ↔ U = V := by
  constructor
  · rintro ⟨W, hW, hUW, hVW⟩
    rw [regionsIn_eq_of_subset hU hW (regionsIn_nonempty hU) subset_rfl hUW,
      regionsIn_eq_of_subset hV hW (regionsIn_nonempty hV) subset_rfl hVW]
  · rintro rfl
    exact ⟨U, hU, subset_rfl, subset_rfl⟩

/-- A subset of a region `W` of `T` and a region of `S ⊇ T` containing it lie in `W`. -/
theorem subset_of_sameRegionIn_superset {S T : Set (Set Point)} (hT : T ⊆ S)
    {U U' W : Set Point} (hU' : U' ∈ regionsIn D S) (hUU' : U ⊆ U') (hU : U.Nonempty)
    (hW : W ∈ regionsIn D T) (hUW : U ⊆ W) : U' ⊆ W := by
  obtain ⟨W', hW', hU'W'⟩ := exists_regionsIn_superset hT hU'
  rw [regionsIn_eq_of_subset hW hW' hU hUW (hUU'.trans hU'W')]
  exact hU'W'

/-- The contraction statement, in the form used for the induction: for disjoint `T` and `E`
with `T ∪ E ⊆ F`, two regions of `T ∪ E` lie in a common region of `T` iff they are
joined in the dual graph of `T ∪ E` by a walk through chords of `E` only. -/
theorem ChordSystem.sameRegionIn_iff_reflTransGen_aux (hF : ChordSystem D F)
    {E : Set (Set Point)} (hE : E.Finite) :
    ∀ T : Set (Set Point), Disjoint T E → T ∪ E ⊆ F →
      ∀ U ∈ regionsIn D (T ∪ E), ∀ V ∈ regionsIn D (T ∪ E),
        SameRegionIn D T U V ↔ Relation.ReflTransGen (DualAdjViaIn D (T ∪ E) E) U V := by
  induction E, hE using Set.Finite.induction_on with
  | empty =>
    intro T _ hT U hU V hV
    rw [union_empty] at hU hV ⊢
    rw [sameRegionIn_iff_eq hU hV, Relation.reflTransGen_iff_eq, eq_comm]
    rintro W ⟨-, -, -, c, hc, -⟩
    exact hc
  | @insert c E hcE hEfin ih =>
    intro T hTE hsub U' hU' V' hV'
    have hTE' : Disjoint T E := hTE.mono_right (subset_insert c E)
    have hcT : c ∉ T := fun h => hTE.notMem_of_mem_left h (mem_insert c E)
    set S := T ∪ E with hSdef
    have hS : S ⊆ F := (union_subset_union_right T (subset_insert c E)).trans hsub
    have hc : c ∈ F := hsub (Or.inr (mem_insert c E))
    have hcS : c ∉ S := fun h => h.elim hcT hcE
    have hS' : T ∪ insert c E = insert c S := union_insert
    have hTS : T ⊆ S := subset_union_left
    have hTS' : T ⊆ insert c S := hTS.trans (subset_insert c S)
    have hEE : E ⊆ insert c E := subset_insert c E
    rw [hS'] at hU' hV' ⊢
    have ih' := ih T hTE' hS
    obtain ⟨R, hR, hcR, R₁, R₂, hne, hunion, hR₁, hR₂, heq⟩ := hF.regionsIn_insert hS hc hcS
    have htouch := hF.touches_iff_of_split hS hc hcS hR hcR hunion hR₁ hR₂ heq
    have hR₁R : R₁ ⊆ R := fun p hp => by
      have : p ∈ R₁ ∪ R₂ := Or.inl hp
      rw [hunion] at this
      exact this.1
    have hR₂R : R₂ ⊆ R := fun p hp => by
      have : p ∈ R₁ ∪ R₂ := Or.inr hp
      rw [hunion] at this
      exact this.1
    -- old regions other than `R` differ from the two new ones and persist
    have hnotR : ∀ V ∈ regionsIn D S, V ≠ R → V ≠ R₁ ∧ V ≠ R₂ := by
      intro V hV hVR
      have hdisj := regionsIn_disjoint_of_ne hV hR hVR
      constructor
      · rintro rfl
        obtain ⟨p, hp⟩ := regionsIn_nonempty hR₁
        exact hdisj.notMem_of_mem_left hp (hR₁R hp)
      · rintro rfl
        obtain ⟨p, hp⟩ := regionsIn_nonempty hR₂
        exact hdisj.notMem_of_mem_left hp (hR₂R hp)
    have hold : ∀ V ∈ regionsIn D S, V ≠ R → V ∈ regionsIn D (insert c S) := by
      intro V hV hVR
      rw [heq]
      exact Or.inl ⟨hV, hVR⟩
    have hnew : ∀ U ∈ regionsIn D (insert c S),
        (U ∈ regionsIn D S ∧ U ≠ R) ∨ U = R₁ ∨ U = R₂ := by
      intro U hU
      rw [heq] at hU
      rcases hU with ⟨h1, h2⟩ | h
      · exact Or.inl ⟨h1, h2⟩
      · simp only [mem_insert_iff, mem_singleton_iff] at h
        exact Or.inr h
    -- the maps between old and new regions
    let φ : Set Point → Set Point := fun U => if U = R then R₁ else U
    have hφR : φ R = R₁ := by simp [φ]
    have hφ : ∀ U, U ≠ R → φ U = U := fun U h => by simp [φ, h]
    let ψ : Set Point → Set Point := fun U => if U = R₁ ∨ U = R₂ then R else U
    have hψ₁ : ψ R₁ = R := by simp [ψ]
    have hψ₂ : ψ R₂ = R := by simp [ψ]
    have hψ : ∀ U, U ≠ R₁ → U ≠ R₂ → ψ U = U := fun U h1 h2 => by simp [ψ, h1, h2]
    have hψmem : ∀ U ∈ regionsIn D (insert c S), ψ U ∈ regionsIn D S := by
      intro U hU
      rcases hnew U hU with ⟨h1, h2⟩ | rfl | rfl
      · rw [hψ U (hnotR U h1 h2).1 (hnotR U h1 h2).2]; exact h1
      · rw [hψ₁]; exact hR
      · rw [hψ₂]; exact hR
    have hψsub : ∀ U ∈ regionsIn D (insert c S), U ⊆ ψ U := by
      intro U hU
      rcases hnew U hU with ⟨h1, h2⟩ | rfl | rfl
      · rw [hψ U (hnotR U h1 h2).1 (hnotR U h1 h2).2]
      · rw [hψ₁]; exact hR₁R
      · rw [hψ₂]; exact hR₂R
    have hψtouch : ∀ U ∈ regionsIn D (insert c S), ∀ c',
        TouchesIn D c' U → TouchesIn D c' (ψ U) := by
      rintro U hU c' ⟨z, hz, hzU⟩
      exact ⟨z, hz, closure_mono (hψsub U hU) hzU⟩
    -- the new edge
    have hadj12 : DualAdjViaIn D (insert c S) (insert c E) R₁ R₂ :=
      ⟨hR₁, hR₂, hne, c, mem_insert c E, (htouch R₁ hR₁).2 (Or.inl rfl),
        (htouch R₂ hR₂).2 (Or.inr rfl)⟩
    -- every new region is joined to `φ (ψ U)`
    have hφψ : ∀ U ∈ regionsIn D (insert c S),
        Relation.ReflTransGen (DualAdjViaIn D (insert c S) (insert c E)) U (φ (ψ U)) := by
      intro U hU
      rcases hnew U hU with ⟨h1, h2⟩ | rfl | rfl
      · rw [hψ U (hnotR U h1 h2).1 (hnotR U h1 h2).2, hφ U h2]
      · rw [hψ₁, hφR]
      · rw [hψ₂, hφR]
        exact Relation.ReflTransGen.single hadj12.symm
    -- an old edge through a chord of `E` lifts to a walk between the images under `φ`
    have hedgeR : ∀ V ∈ regionsIn D S, V ≠ R → ∀ c' ∈ E, TouchesIn D c' R → TouchesIn D c' V →
        Relation.ReflTransGen (DualAdjViaIn D (insert c S) (insert c E)) R₁ V := by
      intro V hV hVR c' hc' hR' hV'
      have hV'' : V ∈ regionsIn D (insert c S) := hold V hV hVR
      have hne' := hnotR V hV hVR
      have hcc' : c ≠ c' := fun h => hcE (h ▸ hc')
      have hc'c : c' ∈ F := hS (Or.inr hc')
      rcases hF.touches_split_or hc hc'c hcc' hunion hR' with h1 | h2
      · exact Relation.ReflTransGen.single ⟨hR₁, hV'', hne'.1.symm, c', hEE hc', h1, hV'⟩
      · exact Relation.ReflTransGen.head hadj12
          (Relation.ReflTransGen.single ⟨hR₂, hV'', hne'.2.symm, c', hEE hc', h2, hV'⟩)
    have hlift : ∀ U V, DualAdjViaIn D S E U V →
        Relation.ReflTransGen (DualAdjViaIn D (insert c S) (insert c E)) (φ U) (φ V) := by
      intro U V hUV
      obtain ⟨hU, hV, hUV', c', hc', hU', hV'⟩ := hUV
      by_cases hUR : U = R
      · subst hUR
        have hVR : V ≠ U := Ne.symm hUV'
        rw [hφR, hφ V hVR]
        exact hedgeR V hV hVR c' hc' hU' hV'
      · by_cases hVR : V = R
        · subst hVR
          rw [hφR, hφ U hUR]
          exact reflTransGen_symm (fun _ _ h => h.symm) (hedgeR U hU hUR c' hc' hV' hU')
        · rw [hφ U hUR, hφ V hVR]
          exact Relation.ReflTransGen.single
            ⟨hold U hU hUR, hold V hV hVR, hUV', c', hEE hc', hU', hV'⟩
    have hreach : ∀ U V, Relation.ReflTransGen (DualAdjViaIn D S E) U V →
        Relation.ReflTransGen (DualAdjViaIn D (insert c S) (insert c E)) (φ U) (φ V) := by
      intro U V h
      induction h with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hab ih'' => exact ih''.trans (hlift _ _ hab)
    -- a new edge joins regions in a common `T`-region
    have hstep : ∀ A B, DualAdjViaIn D (insert c S) (insert c E) A B → SameRegionIn D T A B := by
      intro A B hAB
      obtain ⟨hA, hB, hABne, c', hc', hA', hB'⟩ := hAB
      rcases (mem_insert_iff.1 hc') with rfl | hc'E
      · -- the new chord: both are `R₁` or `R₂`, inside `R`
        obtain ⟨W, hW, hRW⟩ := exists_regionsIn_superset hTS hR
        have hAR : A ⊆ R := by
          rcases (htouch A hA).1 hA' with rfl | rfl
          · exact hR₁R
          · exact hR₂R
        have hBR : B ⊆ R := by
          rcases (htouch B hB).1 hB' with rfl | rfl
          · exact hR₁R
          · exact hR₂R
        exact ⟨W, hW, hAR.trans hRW, hBR.trans hRW⟩
      · -- an old chord: pass to `ψ A`, `ψ B`
        have hψA := hψmem A hA
        have hψB := hψmem B hB
        by_cases hψeq : ψ A = ψ B
        · obtain ⟨W, hW, hAW⟩ := exists_regionsIn_superset hTS hψA
          exact ⟨W, hW, (hψsub A hA).trans hAW, (hψsub B hB).trans (hψeq ▸ hAW)⟩
        · have hadj : DualAdjViaIn D S E (ψ A) (ψ B) :=
            ⟨hψA, hψB, hψeq, c', hc'E, hψtouch A hA c' hA', hψtouch B hB c' hB'⟩
          have := (ih' (ψ A) hψA (ψ B) hψB).2 (Relation.ReflTransGen.single hadj)
          exact this.mono (hψsub A hA) (hψsub B hB)
    constructor
    · -- same `T`-region ⇒ walk
      rintro ⟨W, hW, hUW, hVW⟩
      have hψUW : ψ U' ⊆ W :=
        subset_of_sameRegionIn_superset hTS (hψmem U' hU') (hψsub U' hU')
          (regionsIn_nonempty hU') hW hUW
      have hψVW : ψ V' ⊆ W :=
        subset_of_sameRegionIn_superset hTS (hψmem V' hV') (hψsub V' hV')
          (regionsIn_nonempty hV') hW hVW
      have hold' := (ih' (ψ U') (hψmem U' hU') (ψ V') (hψmem V' hV')).1 ⟨W, hW, hψUW, hψVW⟩
      have hmid := hreach _ _ hold'
      exact ((hφψ U' hU').trans hmid).trans
        (reflTransGen_symm (fun _ _ h => h.symm) (hφψ V' hV'))
    · -- walk ⇒ same `T`-region
      intro h
      clear hV'
      induction h with
      | refl => exact sameRegionIn_self hTS' hU'
      | @tail A B _ hAB ih'' =>
        exact ih''.trans (hstep A B hAB) (regionsIn_nonempty hAB.1)

/-- **Contraction** (generic).  Let `T ⊆ S ⊆ F`.  Two regions of `S` lie in a common region of
the coarser submap `T` iff they are joined, in the dual graph of `S`, by a walk whose edges
come from chords of `S \ T` only. -/
theorem ChordSystem.sameRegion_iff_reflTransGen (hF : ChordSystem D F) {S : Set (Set Point)}
    (hS : S ⊆ F) {T : Set (Set Point)} (hT : T ⊆ S) {U V : Set Point}
    (hU : U ∈ regionsIn D S) (hV : V ∈ regionsIn D S) :
    SameRegionIn D T U V ↔ Relation.ReflTransGen (DualAdjViaIn D S (S \ T)) U V := by
  have hfin : (S \ T).Finite := (hF.finite.subset hS).sdiff
  have hTS : T ∪ (S \ T) = S := union_sdiff_cancel hT
  have h := hF.sameRegionIn_iff_reflTransGen_aux hfin T disjoint_sdiff_right
    (by rw [hTS]; exact hS)
  rw [hTS] at h
  exact h U hU V hV

/-- The regions of `S` contained in a given region `W` of `T ⊆ S` are exactly those reachable
from any one of them through chords of `S \ T`. -/
theorem ChordSystem.subset_iff_reflTransGen (hF : ChordSystem D F) {S : Set (Set Point)}
    (hS : S ⊆ F) {T : Set (Set Point)} (hT : T ⊆ S) {W : Set Point}
    (hW : W ∈ regionsIn D T) {U V : Set Point} (hU : U ∈ regionsIn D S) (hUW : U ⊆ W)
    (hV : V ∈ regionsIn D S) :
    V ⊆ W ↔ Relation.ReflTransGen (DualAdjViaIn D S (S \ T)) U V := by
  rw [← hF.sameRegion_iff_reflTransGen hS hT hU hV]
  constructor
  · intro hVW
    exact ⟨W, hW, hUW, hVW⟩
  · rintro ⟨W', hW', hUW', hVW'⟩
    rw [regionsIn_eq_of_subset hW hW' (regionsIn_nonempty hU) hUW hUW']
    exact hVW'

/-- Every region of the coarser submap `T ⊆ S` is the union of the regions of `S` it contains,
together with its points on the removed chords `S \ T`. -/
theorem regionsIn_eq_sUnion {S T : Set (Set Point)} (hT : T ⊆ S) {W : Set Point}
    (hW : W ∈ regionsIn D T) :
    W = ⋃₀ {U | U ∈ regionsIn D S ∧ U ⊆ W} ∪ (W ∩ ⋃₀ (S \ T)) := by
  apply Subset.antisymm
  · intro p hp
    by_cases hpS : p ∈ ⋃₀ (S \ T)
    · exact Or.inr ⟨hp, hpS⟩
    · left
      have hpW : p ∈ freeIn D T := regionsIn_subset hW hp
      have hpS' : p ∈ freeIn D S := by
        refine ⟨hpW.1, fun h => ?_⟩
        obtain ⟨c, hc, hpc⟩ := h
        by_cases hcT : c ∈ T
        · exact hpW.2 ⟨c, hcT, hpc⟩
        · exact hpS ⟨c, ⟨hc, hcT⟩, hpc⟩
      refine ⟨connectedComponentIn (freeIn D S) p, ⟨mem_regionsIn hpS', ?_⟩,
        mem_connectedComponentIn hpS'⟩
      rw [regionsIn_eq_component hW hp]
      exact connectedComponentIn_mono p (freeIn_anti D hT)
  · rintro p (⟨U, ⟨-, hUW⟩, hpU⟩ | ⟨hpW, -⟩)
    · exact hUW hpU
    · exact hpW

/-! ### The chain instance -/

variable (C : Chain)

/-- Adjacency in the dual graph of a chain submap `S` through a chord of `E`. -/
abbrev DualAdjVia (S E : Set (Set Point)) (U V : Set Point) : Prop := DualAdjViaIn C.dom S E U V

/-- Two sets lie in a common region of the chain submap `T`. -/
abbrev SameRegion (T : Set (Set Point)) (U V : Set Point) : Prop := SameRegionIn C.dom T U V

/-- **Contraction** for chain submaps: for `T ⊆ S ⊆ C.chords`, two regions of `S` lie in a
common region of `T` iff they are joined in the dual graph of `S` by a walk through chords of
`S \ T`. -/
theorem sameRegion_iff_reflTransGen {S : Set (Set Point)} (hS : S ⊆ C.chords)
    {T : Set (Set Point)} (hT : T ⊆ S) {U V : Set Point} (hU : U ∈ C.regionsOf S)
    (hV : V ∈ C.regionsOf S) :
    C.SameRegion T U V ↔ Relation.ReflTransGen (C.DualAdjVia S (S \ T)) U V :=
  C.chordSystem.sameRegion_iff_reflTransGen hS hT hU hV

/-- The regions of `S` inside a region `W` of `T ⊆ S` are those reachable through `S \ T`. -/
theorem subset_iff_reflTransGen {S : Set (Set Point)} (hS : S ⊆ C.chords)
    {T : Set (Set Point)} (hT : T ⊆ S) {W : Set Point} (hW : W ∈ C.regionsOf T) {U V : Set Point}
    (hU : U ∈ C.regionsOf S) (hUW : U ⊆ W) (hV : V ∈ C.regionsOf S) :
    V ⊆ W ↔ Relation.ReflTransGen (C.DualAdjVia S (S \ T)) U V :=
  C.chordSystem.subset_iff_reflTransGen hS hT hW hU hUW hV

end

end Chazelle.Chain
