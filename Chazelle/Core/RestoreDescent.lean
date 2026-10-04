module

public import Chazelle.Core.RestoreSearchArc

/-!
# WP-E, Lemma 3.2 part 16: descending the tree decomposition

The search descends the tree decomposition of a canonical normal form from its root, moving from
the node of a chord to one of its two children.  With a valid decomposition (`IsDecomp`, with the
properness clauses of finding R-D1):

* `Reach N x i`: the code `x` is reached from the root in `i` child steps;
* `reach_valid`, `reach_ne_root`, `reach_parent`: reached codes are valid, children are not the
  root, and `i` parent steps lead back to the root;
* `reach_le`: **at most `d` steps** (the depth of the decomposition);
* `reach_child`: the target region stays below the descent when the child on its side is taken;
* `leaf_eq`: at a leaf code, the region below is the leaf's own region.
-/

namespace Chazelle.Core

namespace Restore

@[expose] public section

/-- A valid code of a normal form: a chord node or a region leaf. -/
def ValidCode (N : NF) (x : ℕ) : Prop :=
  (x % 2 = 0 ∧ x / 2 < N.nChords) ∨ (x % 2 = 1 ∧ x / 2 < N.nRegions)

/-- The code `x` is reached from the root of the decomposition in `i` child steps. -/
def Reach (N : NF) : ℕ → ℕ → Prop
  | x, 0 => x = N.root
  | x, i + 1 => ∃ y, Reach N y i ∧ y % 2 = 0 ∧ y / 2 < N.nChords ∧
      (x = (N.dnode (y / 2)).lo ∨ x = (N.dnode (y / 2)).hi)

variable {N : NF} {d : ℕ}

theorem reach_zero {x : ℕ} : Reach N x 0 ↔ x = N.root := Iff.rfl

theorem reach_succ {x i : ℕ} : Reach N x (i + 1) ↔ ∃ y, Reach N y i ∧ y % 2 = 0 ∧
    y / 2 < N.nChords ∧ (x = (N.dnode (y / 2)).lo ∨ x = (N.dnode (y / 2)).hi) := Iff.rfl

/-- Reached codes are valid. -/
theorem reach_valid (hD : IsDecomp N d) {x : ℕ} : ∀ {i}, Reach N x i → ValidCode N x
  | 0, h => by rw [reach_zero.1 h]; exact hD.2.2.2.2.2.2.2.2.2
  | _ + 1, h => by
    obtain ⟨y, -, -, hy, hx⟩ := h
    exact (hD.2.2.2.2.2.2.2.2.1 _ hy x hx).2

/-- Codes reached in at least one step are not the root. -/
theorem reach_ne_root (hD : IsDecomp N d) {x i : ℕ} (h : Reach N x (i + 1)) : x ≠ N.root := by
  obtain ⟨y, -, -, hy, hx⟩ := h
  exact (hD.2.2.2.2.2.2.2.2.1 _ hy x hx).1

/-- `i` parent steps lead from a code reached in `i` steps back to the root; more precisely,
`l ≤ i` parent steps lead to a code reached in `i - l` steps. -/
theorem reach_parent (hD : IsDecomp N d) {x : ℕ} : ∀ {i}, Reach N x i →
    ∀ l, l ≤ i → Reach N (N.parentCode^[l] x) (i - l)
  | 0, h, l, hl => by
    obtain rfl : l = 0 := by omega
    exact h
  | i + 1, h, l, hl => by
    rcases Nat.eq_zero_or_pos l with rfl | hl0
    · exact h
    · obtain ⟨y, hy, hy0, hyk, hx⟩ := h
      have hpar : N.parentCode x = y := by
        have h3 := hD.2.2.1 _ hyk
        rcases hx with rfl | rfl
        · rw [h3.1]; omega
        · rw [h3.2]; omega
      obtain ⟨l', rfl⟩ : ∃ l', l = l' + 1 := ⟨l - 1, by omega⟩
      rw [Function.iterate_succ_apply, hpar, show i + 1 - (l' + 1) = i - l' by omega]
      exact reach_parent hD hy l' (by omega)

/-- **The descent takes at most `d` steps.** -/
theorem reach_le (hD : IsDecomp N d) {x i : ℕ} (h : Reach N x i) : i ≤ d := by
  by_contra hlt
  push Not at hlt
  have hv := reach_valid hD h
  obtain ⟨j, hj, hjx⟩ := hD.2.2.2.2.2.2.1 x (fun h0 => by
    rcases hv with ⟨-, h1⟩ | ⟨h2, -⟩
    · exact h1
    · omega)
  have hr := reach_parent hD h j (by omega)
  rw [hjx] at hr
  obtain ⟨i', hi'⟩ : ∃ i', i - j = i' + 1 := ⟨i - j - 1, by omega⟩
  rw [hi'] at hr
  exact reach_ne_root hD hr rfl

/-- Below a reached child: the regions below a chord node's child are below the node. -/
theorem below_parent {x y r : ℕ} (hpar : N.parentCode x = y) (h : N.Below x r) : N.Below y r := by
  obtain ⟨j, hj⟩ := h
  exact ⟨j + 1, by rw [Function.iterate_succ_apply', hj, hpar]⟩

/-- **Taking the child on the side of the target keeps the target below.** -/
theorem below_lo (hD : IsDecomp N d) {k r : ℕ} (hk : k < N.nChords) (hb : N.Below (2 * k) r)
    (hs : r ∈ N.lowSide k) : N.Below (N.dnode k).lo r :=
  (hD.2.2.2.1 k hk r hb).2 hs

theorem below_hi (hD : IsDecomp N d) {k r : ℕ} (hk : k < N.nChords) (hb : N.Below (2 * k) r)
    (hs : r ∈ N.highSide k) : N.Below (N.dnode k).hi r :=
  (hD.2.2.2.2.1 k hk r hb).2 hs

/-- The target is below the root. -/
theorem below_root (hD : IsDecomp N d) {r : ℕ} (hr : r < N.nRegions) : N.Below N.root r :=
  hD.2.2.2.2.2.1 r hr

/-- **At a leaf code, the region below is the leaf's own region.** -/
theorem leaf_eq (hD : IsDecomp N d) {x r : ℕ} (hx : ValidCode N x) (hodd : x % 2 = 1)
    (hr : r < N.nRegions) (hb : N.Below x r) : r = x / 2 := by
  rcases hx with ⟨h1, -⟩ | ⟨-, h2⟩
  · omega
  · have e : x = 2 * (x / 2) + 1 := by omega
    rw [e] at hb
    exact hD.2.2.2.2.2.2.2.1 _ _ h2 hr hb

end

end Restore

end Chazelle.Core
