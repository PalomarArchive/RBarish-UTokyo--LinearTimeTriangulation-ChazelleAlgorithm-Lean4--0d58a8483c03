module

public import Chazelle.Separator.Maps
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
# Operations on combinatorial maps (planar separators, part 2)

**Adding an edge inside a face** (`CombMap.addEdge`).  Let `a ≠ b` be two darts of the same face,
`b = fperm^k a` with `k` minimal.  The *arc* `arc a k = {a, fperm a, …, fperm^(k-1) a}` is the
part of the face walk from `a` up to (excluding) `b`.  The new map has darts `D ⊕ Bool`:
the new dart `inr true` is inserted in the rotation just before `a` (at `vert a`), the new dart
`inr false` just before `b` (at `vert b`), and they are opposite to each other.  The face of `a`
splits into the new face `none = arc ∪ {inr false}` and the old face `some (face a)` which keeps
the other darts together with `inr true`; all other faces are unchanged.  Hence
`V' = V`, `E' = E + 1`, `F' = F + 1`, so the Euler characteristic and connectivity are
preserved (`addEdge_planar`).  The face degrees are computed exactly (`addEdge_faceDeg_none`,
`addEdge_faceDeg_some_self`, `addEdge_faceDeg_some_of_ne`).

**Triangulation** (`exists_triangulation`).  Iterating the operation on a face of degree
`≥ 4` with `b = fperm² a` cuts off a triangle; the excess `Σ_g (deg g - 3)` drops by one.  Every
planar map therefore extends (same vertex type, old darts embedded with the same endpoints) to a
planar map all of whose faces have degree `≤ 3`.  Faces of degree `1` and `2` (loops, parallel
edges) are allowed: the separator argument only needs each face to have at most three darts.

Edge deletion (between two distinct faces) and contraction (deletion in the dual) are in
`Delete.lean`; the separator proof itself only adds edges (the Lipton–Tarjan step works on the
triangulation of the whole map, with the BFS levels of the original map, so no contraction of
the levels below `l₀` and no deletion of the levels above `l₂` is needed; see
`LiptonTarjan.lean`).
-/

namespace Chazelle.Separator

universe uF uD

@[expose] public section

open Equiv Finset Sum

namespace CombMap

variable {V F D : Type*} [DecidableEq D] (M : CombMap V F D)

/-! ### The arc of a face between two darts -/

section Arc

/-- The arc `{fperm^j a : j < k}`. -/
def arc (a : D) (k : ℕ) : Finset D := (Finset.range k).image (fun j => (M.fperm ^ j) a)

variable {M} {a b : D} {k : ℕ}

/-- Membership in the arc `{fperm^j a : j < k}`. -/
theorem mem_arc {x : D} : x ∈ M.arc a k ↔ ∃ j < k, (M.fperm ^ j) a = x := by
  simp [arc]

omit [DecidableEq D] in
/-- The arc from `a` to `b ≠ a` is nonempty. -/
theorem arc_pos (hab : a ≠ b) (hk : (M.fperm ^ k) a = b) : 0 < k := by
  rcases Nat.eq_zero_or_pos k with rfl | h
  · simp at hk; exact absurd hk hab
  · exact h

/-- The arc starts at `a`. -/
theorem mem_arc_self (hab : a ≠ b) (hk : (M.fperm ^ k) a = b) : a ∈ M.arc a k :=
  mem_arc.mpr ⟨0, arc_pos hab hk, by simp⟩

/-- The arc stops before `b`. -/
theorem notMem_arc_end (hmin : ∀ j < k, (M.fperm ^ j) a ≠ b) : b ∉ M.arc a k := by
  rintro hb
  obtain ⟨j, hj, hjb⟩ := mem_arc.mp hb
  exact hmin j hj hjb

/-- The arc is closed under `fperm` until it reaches `b`. -/
theorem fperm_mem_arc (hk : (M.fperm ^ k) a = b) {x : D} (hx : x ∈ M.arc a k)
    (hxb : M.fperm x ≠ b) : M.fperm x ∈ M.arc a k := by
  obtain ⟨j, hj, rfl⟩ := mem_arc.mp hx
  refine mem_arc.mpr ⟨j + 1, ?_, by rw [pow_succ', Perm.mul_apply]⟩
  rcases Nat.lt_or_ge (j + 1) k with h | h
  · exact h
  · exfalso; apply hxb
    rw [← Perm.mul_apply, ← pow_succ', show j + 1 = k by omega, hk]

/-- The complement of the arc is closed under `fperm` until it reaches `a`. -/
theorem fperm_notMem_arc {x : D} (hx : x ∉ M.arc a k) (hxa : M.fperm x ≠ a) :
    M.fperm x ∉ M.arc a k := by
  intro h
  obtain ⟨j, hj, hjx⟩ := mem_arc.mp h
  rcases j with _ | j
  · simp at hjx; exact hxa hjx.symm
  · apply hx
    refine mem_arc.mpr ⟨j, by omega, ?_⟩
    apply M.fperm.injective
    rw [← hjx, pow_succ', Perm.mul_apply]

/-- The dart before `b` is the last dart of the arc. -/
theorem fperm_symm_end_mem_arc (hab : a ≠ b) (hk : (M.fperm ^ k) a = b) :
    M.fperm.symm b ∈ M.arc a k := by
  have hk0 := arc_pos hab hk
  refine mem_arc.mpr ⟨k - 1, by omega, ?_⟩
  rw [Equiv.eq_symm_apply, ← Perm.mul_apply, ← pow_succ', show k - 1 + 1 = k by omega, hk]

/-- The dart before `a` is not in the arc. -/
theorem fperm_symm_start_notMem_arc (hk : (M.fperm ^ k) a = b)
    (hmin : ∀ j < k, (M.fperm ^ j) a ≠ b) : M.fperm.symm a ∉ M.arc a k := by
  intro h
  obtain ⟨j, hj, hjx⟩ := mem_arc.mp h
  have ha : (M.fperm ^ (j + 1)) a = a := by
    rw [pow_succ', Perm.mul_apply, hjx, Equiv.apply_symm_apply]
  apply hmin (k - (j + 1)) (by omega)
  rw [← hk, show k = (k - (j + 1)) + (j + 1) by omega, pow_add, Perm.mul_apply, ha]
  congr 2; omega

/-- The arc lies in the face of `a`. -/
theorem sameCycle_of_mem_arc {x : D} (hx : x ∈ M.arc a k) : M.fperm.SameCycle a x := by
  obtain ⟨j, -, rfl⟩ := mem_arc.mp hx
  exact ⟨j, by simp⟩

omit [DecidableEq D] in
/-- The iterates enumerating the arc are distinct. -/
theorem arc_injective (hk : (M.fperm ^ k) a = b) (hmin : ∀ j < k, (M.fperm ^ j) a ≠ b)
    {i j : ℕ} (hi : i < k) (hj : j < k) (hij : (M.fperm ^ i) a = (M.fperm ^ j) a) : i = j := by
  by_contra hne
  wlog h : i < j generalizing i j
  · exact this hj hi hij.symm (Ne.symm hne) (by omega)
  have ha : (M.fperm ^ (j - i)) a = a := by
    apply (M.fperm ^ i).injective
    rw [← Perm.mul_apply, ← pow_add, show i + (j - i) = j by omega, hij]
  apply hmin (k - (j - i)) (by omega)
  rw [← hk, show k = (k - (j - i)) + (j - i) by omega, pow_add, Perm.mul_apply, ha]
  congr 2; omega

/-- The arc has `k` darts. -/
theorem card_arc (hk : (M.fperm ^ k) a = b) (hmin : ∀ j < k, (M.fperm ^ j) a ≠ b) :
    (M.arc a k).card = k := by
  unfold arc
  rw [Finset.card_image_of_injOn, Finset.card_range]
  intro i hi j hj hij
  exact arc_injective hk hmin (by simpa using hi) (by simpa using hj) hij

end Arc

/-! ### The new permutations and labels -/

section AddEdge

variable (a b : D) (k : ℕ)

/-- Rotation after adding the edge: `inr true` just before `a`, `inr false` just before `b`. -/
def addRot : Perm (D ⊕ Bool) :=
  swap (inl b) (inr false) * swap (inl a) (inr true) * Perm.sumCongr M.rot 1

/-- The opposite-dart involution after adding the edge `{inr true, inr false}`. -/
def addOpp : Perm (D ⊕ Bool) := Perm.sumCongr M.opp (swap true false)

/-- Vertex labels after adding the edge. -/
def addVert : D ⊕ Bool → V := Sum.elim M.vert (fun t => if t then M.vert a else M.vert b)

/-- Face labels after adding the edge: the arc and `inr false` form the new face `none`. -/
def addFace : D ⊕ Bool → Option F :=
  Sum.elim (fun x => if x ∈ M.arc a k then none else some (M.face x))
    (fun t => if t then some (M.face a) else none)

variable {a b}

/-- The new rotation on an old dart. -/
theorem addRot_inl (hab : a ≠ b) (x : D) : M.addRot a b (inl x) =
    if M.rot x = a then inr true else if M.rot x = b then inr false else inl (M.rot x) := by
  simp only [addRot, Perm.mul_apply, Perm.sumCongr_apply, Sum.map_inl, swap_apply_def]
  by_cases h1 : M.rot x = a
  · subst h1; simp
  · by_cases h2 : M.rot x = b
    · subst h2; simp [h1]
    · simp [h1, h2]

/-- The new dart `inr true` is followed by `a`. -/
theorem addRot_true (hab : a ≠ b) : M.addRot a b (inr true) = inl a := by
  simp only [addRot, Perm.mul_apply, Perm.sumCongr_apply, Sum.map_inr, Perm.one_apply,
    swap_apply_def]
  simp [hab]

/-- The new dart `inr false` is followed by `b`. -/
theorem addRot_false : M.addRot a b (inr false) = inl b := by
  simp only [addRot, Perm.mul_apply, Perm.sumCongr_apply, Sum.map_inr, Perm.one_apply,
    swap_apply_def]
  simp

omit [DecidableEq D] in
/-- The new `opp` on an old dart. -/
theorem addOpp_inl (x : D) : M.addOpp (inl x) = inl (M.opp x) := rfl

omit [DecidableEq D] in
/-- The two new darts are opposite. -/
theorem addOpp_inr (t : Bool) : M.addOpp (inr t) = inr (!t) := by
  cases t <;> simp [addOpp]

/-- The new face permutation on an old dart. -/
theorem addFperm_inl (hab : a ≠ b) (x : D) : (M.addRot a b * M.addOpp) (inl x) =
    if M.fperm x = a then inr true else if M.fperm x = b then inr false else inl (M.fperm x) := by
  rw [Perm.mul_apply, addOpp_inl, addRot_inl M hab]; rfl

/-- The new face permutation at `inr true`. -/
theorem addFperm_true : (M.addRot a b * M.addOpp) (inr true) = inl b := by
  rw [Perm.mul_apply, addOpp_inr, Bool.not_true, addRot_false]

/-- The new face permutation at `inr false`. -/
theorem addFperm_false (hab : a ≠ b) : (M.addRot a b * M.addOpp) (inr false) = inl a := by
  rw [Perm.mul_apply, addOpp_inr, Bool.not_false, addRot_true M hab]

/-- Away from the insertion points the new face permutation is the old one. -/
theorem addFperm_inl_of_ne (hab : a ≠ b) {x : D} (h1 : M.fperm x ≠ a) (h2 : M.fperm x ≠ b) :
    (M.addRot a b * M.addOpp) (inl x) = inl (M.fperm x) := by
  rw [addFperm_inl M hab]; simp [h1, h2]

/-! #### The structure axioms -/

omit [DecidableEq D] in
/-- The new `opp` is an involution. -/
theorem addOpp_addOpp (z : D ⊕ Bool) : M.addOpp (M.addOpp z) = z := by
  rcases z with x | t
  · simp [addOpp_inl, M.opp_opp]
  · simp [addOpp_inr]

omit [DecidableEq D] in
/-- The new `opp` has no fixed point. -/
theorem addOpp_ne (z : D ⊕ Bool) : M.addOpp z ≠ z := by
  rcases z with x | t
  · simp [addOpp_inl, M.opp_ne]
  · cases t <;> simp [addOpp_inr]

/-- The new rotation preserves vertices. -/
theorem addVert_addRot (hab : a ≠ b) (z : D ⊕ Bool) :
    M.addVert a b (M.addRot a b z) = M.addVert a b z := by
  rcases z with x | t
  · rw [addRot_inl M hab]
    split_ifs with h1 h2
    · simp [addVert, ← h1, M.vert_rot]
    · simp [addVert, ← h2, M.vert_rot]
    · simp [addVert, M.vert_rot]
  · cases t
    · simp [addRot_false, addVert]
    · simp [addRot_true M hab, addVert]

variable [Fintype D]

omit [Fintype D] in
/-- An old dart and its old successor stay in one new rotation cycle. -/
theorem addRot_step (hab : a ≠ b) (x : D) :
    (M.addRot a b).SameCycle (inl x) (inl (M.rot x)) := by
  by_cases h1 : M.rot x = a
  · refine ⟨2, ?_⟩
    rw [show ((2 : ℤ)) = ((2 : ℕ) : ℤ) by rfl, zpow_natCast, pow_two, Perm.mul_apply,
      addRot_inl M hab, ite_eq_left h1, addRot_true M hab, h1]
  · by_cases h2 : M.rot x = b
    · refine ⟨2, ?_⟩
      rw [show ((2 : ℤ)) = ((2 : ℕ) : ℤ) by rfl, zpow_natCast, pow_two, Perm.mul_apply,
        addRot_inl M hab, ite_eq_right h1, ite_eq_left h2, addRot_false, h2]
    · refine ⟨1, ?_⟩
      rw [zpow_one, addRot_inl M hab, ite_eq_right h1, ite_eq_right h2]

/-- Darts with the same vertex are in one cycle of the new rotation. -/
theorem addVert_sameCycle (hab : a ≠ b) (z w : D ⊕ Bool)
    (h : M.addVert a b z = M.addVert a b w) : (M.addRot a b).SameCycle z w := by
  -- every dart is in the rotation cycle of an old dart with the same vertex
  have hrep : ∀ z : D ⊕ Bool, ∃ x : D, M.vert x = M.addVert a b z ∧
      (M.addRot a b).SameCycle z (inl x) := by
    rintro (x | t)
    · exact ⟨x, rfl, Perm.SameCycle.refl _ _⟩
    · cases t
      · exact ⟨b, rfl, ⟨1, by rw [zpow_one, addRot_false]⟩⟩
      · exact ⟨a, rfl, ⟨1, by rw [zpow_one, addRot_true M hab]⟩⟩
  obtain ⟨x, hx, hzx⟩ := hrep z
  obtain ⟨y, hy, hwy⟩ := hrep w
  have hxy : M.rot.SameCycle x y := M.sameCycle_of_vert x y (by rw [hx, hy, h])
  exact hzx.trans ((sameCycle_of_step M.rot (M.addRot a b) inl (M.addRot_step hab) hxy).trans
    hwy.symm)

variable {k}

/-- The new face permutation preserves the new face labels. -/
theorem addFace_addFperm (hab : a ≠ b) (hk : (M.fperm ^ k) a = b)
    (hmin : ∀ j < k, (M.fperm ^ j) a ≠ b) (z : D ⊕ Bool) :
    M.addFace a k ((M.addRot a b * M.addOpp) z) = M.addFace a k z := by
  have hfb : M.face b = M.face a := by
    rw [← hk]; exact (eq_of_sameCycle M.fperm M.face M.face_fperm ⟨k, by simp⟩).symm
  rcases z with x | t
  · rw [addFperm_inl M hab]
    split_ifs with h1 h2
    · -- `x = fperm⁻¹ a`
      have hx : x = M.fperm.symm a := by rw [← h1, Equiv.symm_apply_apply]
      have hxn : x ∉ M.arc a k := hx ▸ fperm_symm_start_notMem_arc hk hmin
      simp only [addFace, Sum.elim_inr, Sum.elim_inl, ite_true, ite_eq_right hxn]
      rw [← h1, M.face_fperm_apply]
    · have hx : x = M.fperm.symm b := by rw [← h2, Equiv.symm_apply_apply]
      have hxm : x ∈ M.arc a k := hx ▸ fperm_symm_end_mem_arc hab hk
      simp [addFace, hxm]
    · simp only [addFace, Sum.elim_inl, M.face_fperm_apply]
      by_cases hx : x ∈ M.arc a k
      · rw [ite_eq_left (fperm_mem_arc hk hx h2), ite_eq_left hx]
      · rw [ite_eq_right (fperm_notMem_arc hx h1), ite_eq_right hx]
  · cases t
    · rw [addFperm_false M hab]
      simp [addFace, mem_arc_self hab hk]
    · rw [addFperm_true]
      simp [addFace, notMem_arc_end hmin, hfb]

/-- Darts with the same new face label are in one cycle of the new face permutation. -/
theorem addFace_sameCycle (hab : a ≠ b) (hk : (M.fperm ^ k) a = b)
    (hmin : ∀ j < k, (M.fperm ^ j) a ≠ b) (z w : D ⊕ Bool)
    (h : M.addFace a k z = M.addFace a k w) : (M.addRot a b * M.addOpp).SameCycle z w := by
  set ψ := M.addRot a b * M.addOpp with hψ
  have hfb : M.face b = M.face a := by
    rw [← hk]; exact (eq_of_sameCycle M.fperm M.face M.face_fperm ⟨k, by simp⟩).symm
  -- representatives: label `none` ↦ `inr false`, label `some (face a)` ↦ `inr true`
  have hnone : ∀ z, M.addFace a k z = none → ψ.SameCycle z (inr false) := by
    rintro (x | t) hz
    · have hx : x ∈ M.arc a k := by
        by_contra hx; simp [addFace, hx] at hz
      have h1 : ψ.SameCycle (inl x) (inl (M.fperm.symm b)) := by
        refine sameCycle_follow M.fperm ψ inl (fun y => y ∈ M.arc a k)
          (t := M.fperm.symm b) hx ?_ ?_
        · have hab' : M.fperm.SameCycle a b := ⟨(k : ℤ), by rw [zpow_natCast, hk]⟩
          have hbb : M.fperm.SameCycle b (M.fperm.symm b) := ⟨-1, by rw [zpow_neg_one]; rfl⟩
          exact ((sameCycle_of_mem_arc hx).symm.trans hab').trans hbb
        · intro y hy hyb
          have hya : M.fperm y ≠ a := by
            rintro h; apply fperm_symm_start_notMem_arc hk hmin
            have hy' : M.fperm.symm a = y := by rw [← h, Equiv.symm_apply_apply]
            rw [hy']; exact hy
          have hyb' : M.fperm y ≠ b := by
            rintro h; apply hyb; rw [← h, Equiv.symm_apply_apply]
          exact ⟨addFperm_inl_of_ne M hab hya hyb', fperm_mem_arc hk hy hyb'⟩
      refine h1.trans ⟨1, ?_⟩
      rw [zpow_one, hψ, addFperm_inl M hab, Equiv.apply_symm_apply, ite_eq_right (Ne.symm hab),
        ite_eq_left rfl]
    · cases t
      · exact Perm.SameCycle.refl _ _
      · simp [addFace] at hz
  have hsome : ∀ z, M.addFace a k z = some (M.face a) → ψ.SameCycle z (inr true) := by
    rintro (x | t) hz
    · have hx : x ∉ M.arc a k := by
        intro hx; simp [addFace, hx] at hz
      have hfx : M.face x = M.face a := by simpa [addFace, hx] using hz
      have h1 : ψ.SameCycle (inl x) (inl (M.fperm.symm a)) := by
        refine sameCycle_follow M.fperm ψ inl
          (fun y => y ∉ M.arc a k ∧ M.face y = M.face a) (t := M.fperm.symm a) ⟨hx, hfx⟩ ?_ ?_
        · have haa : M.fperm.SameCycle a (M.fperm.symm a) := ⟨-1, by rw [zpow_neg_one]; rfl⟩
          exact (M.sameCycle_of_face x a hfx).trans haa
        · rintro y ⟨hy, hfy⟩ hya
          have hya' : M.fperm y ≠ a := by
            rintro h; apply hya; rw [← h, Equiv.symm_apply_apply]
          have hyb : M.fperm y ≠ b := by
            rintro h; apply hy
            have : y = M.fperm.symm b := by rw [← h, Equiv.symm_apply_apply]
            rw [this]; exact fperm_symm_end_mem_arc hab hk
          exact ⟨addFperm_inl_of_ne M hab hya' hyb,
            fperm_notMem_arc hy hya', by rw [M.face_fperm_apply, hfy]⟩
      refine h1.trans ⟨1, ?_⟩
      rw [zpow_one, hψ, addFperm_inl M hab, Equiv.apply_symm_apply, ite_eq_left rfl]
    · cases t
      · simp [addFace] at hz
      · exact Perm.SameCycle.refl _ _
  -- the other faces are untouched
  have hother : ∀ x y : D, M.face x = M.face y → M.face x ≠ M.face a →
      ψ.SameCycle (inl x) (inl y) := by
    intro x y hxy hxa
    refine sameCycle_follow M.fperm ψ inl (fun w => M.face w = M.face x) rfl
      (M.sameCycle_of_face x y hxy) ?_
    intro w hw _
    have h1 : M.fperm w ≠ a := by
      rintro h; apply hxa; rw [← hw, ← M.face_fperm_apply, h]
    have h2 : M.fperm w ≠ b := by
      rintro h; apply hxa; rw [← hw, ← M.face_fperm_apply, h, hfb]
    exact ⟨addFperm_inl_of_ne M hab h1 h2, by rw [M.face_fperm_apply, hw]⟩
  -- conclude
  rcases hz : M.addFace a k z with _ | g
  · rw [hz] at h
    exact (hnone z hz).trans (hnone w h.symm).symm
  · by_cases hg : g = M.face a
    · subst hg
      rw [hz] at h
      exact (hsome z hz).trans (hsome w h.symm).symm
    · rw [hz] at h
      rcases z with x | t
      · rcases w with y | s
        · have hx : x ∉ M.arc a k := by intro hx; simp [addFace, hx] at hz
          have hy : y ∉ M.arc a k := by intro hy; simp [addFace, hy] at h
          have hfx : M.face x = g := by
            have : some (M.face x) = some g := by rw [← hz]; simp [addFace, hx]
            exact Option.some.inj this
          have hfy : M.face y = g := by
            have : some g = some (M.face y) := by rw [h]; simp [addFace, hy]
            exact (Option.some.inj this).symm
          exact hother x y (hfx.trans hfy.symm) (hfx ▸ hg)
        · cases s
          · simp [addFace] at h
          · have : some g = some (M.face a) := by rw [h]; simp [addFace]
            exact absurd (Option.some.inj this) hg
      · cases t
        · simp [addFace] at hz
        · have : some (M.face a) = some g := by rw [← hz]; simp [addFace]
          exact absurd (Option.some.inj this).symm hg

omit [DecidableEq D] [Fintype D] in
/-- Every vertex keeps a dart. -/
theorem addVert_surj : Function.Surjective (M.addVert a b) := fun v => by
  obtain ⟨x, rfl⟩ := M.vert_surj v
  exact ⟨inl x, rfl⟩

/-- Every new face label is used. -/
theorem addFace_surj :
    Function.Surjective (M.addFace a k) := by
  rintro (_ | g)
  · exact ⟨inr false, rfl⟩
  · obtain ⟨x, rfl⟩ := M.face_surj g
    by_cases hx : x ∈ M.arc a k
    · refine ⟨inr true, ?_⟩
      simp only [addFace, Sum.elim_inr, ite_true]
      exact congrArg some (eq_of_sameCycle M.fperm M.face M.face_fperm
        (sameCycle_of_mem_arc hx))
    · exact ⟨inl x, by simp [addFace, hx]⟩

/-- **Adding an edge inside a face.**  `a ≠ b` are darts of one face, `b = fperm^k a` with `k`
minimal. -/
def addEdge (hab : a ≠ b) (hk : (M.fperm ^ k) a = b) (hmin : ∀ j < k, (M.fperm ^ j) a ≠ b) :
    CombMap V (Option F) (D ⊕ Bool) where
  rot := M.addRot a b
  opp := M.addOpp
  vert := M.addVert a b
  face := M.addFace a k
  opp_opp := M.addOpp_addOpp
  opp_ne := M.addOpp_ne
  vert_rot := M.addVert_addRot hab
  sameCycle_of_vert := M.addVert_sameCycle hab
  face_fperm := M.addFace_addFperm hab hk hmin
  sameCycle_of_face := M.addFace_sameCycle hab hk hmin
  vert_surj := M.addVert_surj
  face_surj := M.addFace_surj

variable (hab : a ≠ b) (hk : (M.fperm ^ k) a = b) (hmin : ∀ j < k, (M.fperm ^ j) a ≠ b)

/-- Old darts keep their vertex. -/
@[simp] theorem addEdge_vert_inl (x : D) : (M.addEdge hab hk hmin).vert (inl x) = M.vert x := rfl

/-- Old darts keep their opposite. -/
@[simp] theorem addEdge_opp_inl (x : D) :
    (M.addEdge hab hk hmin).opp (inl x) = inl (M.opp x) := rfl

/-- Old darts keep their head. -/
@[simp] theorem addEdge_head_inl (x : D) :
    (M.addEdge hab hk hmin).head (inl x) = M.head x := rfl

/-- The new face label of an old dart. -/
theorem addEdge_face_inl (x : D) : (M.addEdge hab hk hmin).face (inl x) =
    if x ∈ M.arc a k then none else some (M.face x) := rfl

/-- The new edge joins `vert a` and `vert b`. -/
theorem addEdge_vert_true : (M.addEdge hab hk hmin).vert (inr true) = M.vert a := rfl

/-- The new edge ends at `vert b`. -/
theorem addEdge_head_true : (M.addEdge hab hk hmin).head (inr true) = M.vert b := rfl

/-- Adding an edge inside a face preserves connectivity. -/
theorem addEdge_connected (hM : M.Connected) : (M.addEdge hab hk hmin).Connected := by
  intro S hrot hopp z hz w
  set M' := M.addEdge hab hk hmin
  have hS : ∀ z w, M'.rot.SameCycle z w → z ∈ S → w ∈ S := fun z w h =>
    mem_of_sameCycle M'.rot S hrot h
  -- the old darts in `S`
  have hold : ∀ x : D, inl x ∈ S := by
    have hx0 : ∃ x0 : D, inl x0 ∈ S := by
      rcases z with x | t
      · exact ⟨x, hz⟩
      · cases t
        · exact ⟨b, by have := hrot _ hz; rwa [show M'.rot (inr false) = inl b from
            M.addRot_false] at this⟩
        · exact ⟨a, by have := hrot _ hz; rwa [show M'.rot (inr true) = inl a from
            M.addRot_true hab] at this⟩
    obtain ⟨x0, hx0⟩ := hx0
    intro x
    refine hM {y | inl y ∈ S} (fun y hy => hS _ _ (M.addRot_step hab y) hy)
      (fun y hy => hopp _ hy) x0 hx0 x
  rcases w with x | t
  · exact hold x
  · have htrue : inr true ∈ S := by
      have := hrot _ (hold (M.rot.symm a))
      rwa [show M'.rot (inl (M.rot.symm a)) = inr true by
        show M.addRot a b _ = _
        rw [addRot_inl M hab, Equiv.apply_symm_apply, ite_eq_left rfl]] at this
    cases t
    · exact hopp _ htrue
    · exact htrue

section Euler

variable [Fintype V] [Fintype F]

omit [Fintype V] [Fintype F] in
/-- Adding an edge adds one edge. -/
theorem addEdge_numE : (M.addEdge hab hk hmin).numE = M.numE + 1 := by
  have h1 := (M.addEdge hab hk hmin).two_mul_numE
  have h2 := M.two_mul_numE
  rw [Fintype.card_sum, Fintype.card_bool] at h1
  omega

/-- Adding an edge inside a face preserves the Euler characteristic. -/
theorem addEdge_euler : (M.addEdge hab hk hmin).euler = M.euler := by
  unfold euler
  rw [M.addEdge_numE hab hk hmin, Fintype.card_option]
  push_cast; ring

/-- **Adding an edge inside a face preserves planarity.** -/
theorem addEdge_planar (hM : M.Planar) : (M.addEdge hab hk hmin).Planar :=
  ⟨M.addEdge_connected hab hk hmin hM.1, (M.addEdge_euler hab hk hmin).trans hM.2⟩

end Euler

/-! #### Face degrees after adding an edge -/

variable [DecidableEq F]

/-- Face degrees after adding an edge, split into old and new darts. -/
theorem addEdge_faceDeg (L : Option F) : (M.addEdge hab hk hmin).faceDeg L =
    (Finset.univ.filter (fun x : D => M.addFace a k (inl x) = L)).card +
      (Finset.univ.filter (fun t : Bool => M.addFace a k (inr t) = L)).card := by
  unfold faceDeg
  simp only [Finset.card_filter]
  rw [Fintype.sum_sum_type]
  rfl

/-- The new face has `k + 1` darts (the arc and the new dart `inr false`). -/
theorem addEdge_faceDeg_none : (M.addEdge hab hk hmin).faceDeg none = k + 1 := by
  rw [addEdge_faceDeg]
  have h1 : (Finset.univ.filter (fun x : D => M.addFace a k (inl x) = none)) = M.arc a k := by
    ext x; by_cases hx : x ∈ M.arc a k <;> simp [addFace, hx]
  have h2 : (Finset.univ.filter (fun t : Bool => M.addFace a k (inr t) = none)) = {false} := by
    ext t; cases t <;> simp [addFace]
  rw [h1, h2, card_arc hk hmin, Finset.card_singleton]

/-- Faces other than the split one keep their degree. -/
theorem addEdge_faceDeg_some_of_ne {g : F} (hg : g ≠ M.face a) :
    (M.addEdge hab hk hmin).faceDeg (some g) = M.faceDeg g := by
  rw [addEdge_faceDeg]
  have h1 : (Finset.univ.filter (fun x : D => M.addFace a k (inl x) = some g)) =
      Finset.univ.filter (fun x => M.face x = g) := by
    ext x
    by_cases hx : x ∈ M.arc a k
    · have : M.face x = M.face a :=
        (eq_of_sameCycle M.fperm M.face M.face_fperm (sameCycle_of_mem_arc hx)).symm
      simp [addFace, hx, this, Ne.symm hg]
    · simp [addFace, hx]
  have h2 : (Finset.univ.filter (fun t : Bool => M.addFace a k (inr t) = some g)) = ∅ := by
    ext t; cases t <;> simp [addFace, Ne.symm hg]
  rw [h1, h2, Finset.card_empty, add_zero]; rfl

/-- The rest of the split face loses the `k` arc darts and gains `inr true`. -/
theorem addEdge_faceDeg_some_self :
    (M.addEdge hab hk hmin).faceDeg (some (M.face a)) + k = M.faceDeg (M.face a) + 1 := by
  rw [addEdge_faceDeg]
  have h1 : (Finset.univ.filter (fun x : D => M.addFace a k (inl x) = some (M.face a))) =
      (Finset.univ.filter (fun x => M.face x = M.face a)) \ M.arc a k := by
    ext x
    by_cases hx : x ∈ M.arc a k <;> simp [addFace, hx]
  have h2 : (Finset.univ.filter (fun t : Bool => M.addFace a k (inr t) = some (M.face a))) =
      {true} := by
    ext t; cases t <;> simp [addFace]
  have hsub : M.arc a k ⊆ Finset.univ.filter (fun x => M.face x = M.face a) := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (eq_of_sameCycle M.fperm M.face M.face_fperm (sameCycle_of_mem_arc hx)).symm
  rw [h1, h2, Finset.card_sdiff_of_subset hsub, card_arc hk hmin, Finset.card_singleton]
  have := Finset.card_le_card hsub
  rw [card_arc hk hmin] at this
  unfold faceDeg; omega

end AddEdge

/-! ### Triangulation -/

section Triangulation

variable [Fintype D]

/-- If `fperm^m a = a` with `m ≥ 1`, the face of `a` has at most `m` darts. -/
theorem faceDeg_le_of_pow [DecidableEq F] {a : D} {m : ℕ} (hm : 0 < m)
    (ha : (M.fperm ^ m) a = a) : M.faceDeg (M.face a) ≤ m := by
  have hpow : ∀ q : ℕ, ((M.fperm ^ m) ^ q) a = a := by
    intro q; induction q with
    | zero => simp
    | succ q ih => rw [pow_succ', Perm.mul_apply, ih, ha]
  have hsub : Finset.univ.filter (fun x => M.face x = M.face a) ⊆
      (Finset.range m).image (fun j => (M.fperm ^ j) a) := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    have hsc : M.fperm.SameCycle a x := M.sameCycle_of_face a x hx.symm
    obtain ⟨n, rfl⟩ := hsc.exists_nat_pow_eq
    refine Finset.mem_image.mpr ⟨n % m, Finset.mem_range.mpr (Nat.mod_lt _ hm), ?_⟩
    conv_rhs => rw [← Nat.mod_add_div n m, pow_add, pow_mul, Perm.mul_apply, hpow]
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))

variable [Fintype F] [DecidableEq F]

/-- The excess `Σ_g (deg g - 3)`: zero iff every face has degree at most `3`. -/
def excess : ℕ := ∑ g, (M.faceDeg g - 3)

omit [DecidableEq D] in
/-- Zero excess means every face has degree at most `3`. -/
theorem faceDeg_le_three_of_excess (h : M.excess = 0) (g : F) : M.faceDeg g ≤ 3 := by
  have := (Finset.sum_eq_zero_iff.mp h) g (Finset.mem_univ g)
  omega

/-- Cutting a triangle off a face of degree `≥ 4` lowers the excess by one. -/
theorem excess_addEdge_two {a : D} (hdeg : 4 ≤ M.faceDeg (M.face a))
    (hab : a ≠ (M.fperm ^ 2) a) (hk : (M.fperm ^ 2) a = (M.fperm ^ 2) a)
    (hmin : ∀ j < 2, (M.fperm ^ j) a ≠ (M.fperm ^ 2) a) :
    (M.addEdge hab hk hmin).excess + 1 = M.excess := by
  unfold excess
  rw [Fintype.sum_option, M.addEdge_faceDeg_none hab hk hmin]
  have hself := M.addEdge_faceDeg_some_self hab hk hmin
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (M.face a)),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ (M.face a))]
  have hrest : ∑ g ∈ Finset.univ.erase (M.face a),
      ((M.addEdge hab hk hmin).faceDeg (some g) - 3) =
      ∑ g ∈ Finset.univ.erase (M.face a), (M.faceDeg g - 3) := by
    refine Finset.sum_congr rfl (fun g hg => ?_)
    rw [M.addEdge_faceDeg_some_of_ne hab hk hmin (Finset.ne_of_mem_erase hg)]
  rw [hrest]
  omega

/-- **Triangulation.**  Every planar map extends, on the same vertex set, to a planar map all of
whose faces have degree at most `3`; the old darts embed with the same endpoints. -/
theorem exists_triangulation {V : Type*} [Fintype V] :
    ∀ (n : ℕ) {F : Type uF} {D : Type uD} [Fintype F] [DecidableEq F] [Fintype D]
      [DecidableEq D] (M : CombMap V F D), M.Planar → M.excess ≤ n →
      ∃ (F' : Type uF) (D' : Type uD) (_ : Fintype F') (_ : DecidableEq F') (_ : Fintype D')
        (_ : DecidableEq D') (M' : CombMap V F' D') (ι : D → D'),
        M'.Planar ∧ (∀ g, M'.faceDeg g ≤ 3) ∧
        ∀ d, M'.vert (ι d) = M.vert d ∧ M'.opp (ι d) = ι (M.opp d) := by
  intro n
  induction n with
  | zero =>
    intro F D _ _ _ _ M hM hn
    exact ⟨F, D, inferInstance, inferInstance, inferInstance, inferInstance, M, id, hM,
      M.faceDeg_le_three_of_excess (by omega), fun d => ⟨rfl, rfl⟩⟩
  | succ n ih =>
    intro F D _ _ _ _ M hM hn
    by_cases h : ∀ g, M.faceDeg g ≤ 3
    · exact ⟨F, D, inferInstance, inferInstance, inferInstance, inferInstance, M, id, hM, h,
        fun d => ⟨rfl, rfl⟩⟩
    push Not at h
    obtain ⟨g, hg⟩ := h
    obtain ⟨a, rfl⟩ := M.face_surj g
    have hab : a ≠ (M.fperm ^ 2) a := by
      intro h
      have := M.faceDeg_le_of_pow (by norm_num) h.symm
      omega
    have h1 : (M.fperm ^ 1) a ≠ (M.fperm ^ 2) a := by
      intro h
      rw [pow_one, pow_two, Perm.mul_apply] at h
      have h' : (M.fperm ^ 1) a = a := by rw [pow_one]; exact M.fperm.injective h.symm
      have := M.faceDeg_le_of_pow (by norm_num) h'
      omega
    have hmin : ∀ j < 2, (M.fperm ^ j) a ≠ (M.fperm ^ 2) a := by
      intro j hj
      rcases j with _ | _ | j
      · simpa using hab
      · exact h1
      · omega
    have hk : (M.fperm ^ 2) a = (M.fperm ^ 2) a := rfl
    set M1 := M.addEdge hab hk hmin
    have hM1 : M1.Planar := M.addEdge_planar hab hk hmin hM
    have hex : M1.excess + 1 = M.excess := M.excess_addEdge_two (by omega) hab hk hmin
    obtain ⟨F', D', i1, i2, i3, i4, M', ι, hM', hdeg, hι⟩ := ih M1 hM1 (by omega)
    refine ⟨F', D', i1, i2, i3, i4, M', ι ∘ inl, hM', hdeg, fun d => ?_⟩
    obtain ⟨h1, h2⟩ := hι (inl d)
    exact ⟨h1, h2⟩

end Triangulation

end CombMap

end

end Chazelle.Separator
