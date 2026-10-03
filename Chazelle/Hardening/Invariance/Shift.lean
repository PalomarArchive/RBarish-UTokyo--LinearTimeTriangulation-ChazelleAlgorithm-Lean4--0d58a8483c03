module

public import Chazelle.Hardening.Invariance.Transport
public import Chazelle.Mountain.PiecesMain

/-!
# Cyclic shifts and reversal of the vertex list

The specification takes a polygon as the list of its vertices in boundary order, starting
anywhere and in either orientation.  This file proves that the specification does not depend on
these two choices.

* **Cyclic shift.**  `shiftPoly P s = ⟨P.vertices.rotate s⟩` lists the same vertices starting
  from vertex `s` (`(shiftPoly P s).vtx i = P.vtx ((i + s) % n)`).
  - `simple_shiftPoly_iff : (shiftPoly P s).Simple ↔ P.Simple`;
  - `triangulates_shiftPoly` : a triangulation `T` of `P` gives the triangulation
    `T.map (triMap fun i => (i + n - s % n) % n)` of `shiftPoly P s` (for `s < n` the index map
    is `i ↦ (i + n - s) % n`, `triangulates_shiftPoly_of_lt`);
  - `triangulates_of_triangulates_shiftPoly` : the converse direction, with the inverse index
    map `i ↦ (i + s) % n`;
  - `triangulates_shiftPoly_iff` : the equivalence, for lists with in-range indices.
* **Reversal.**  `reversePoly P = ⟨P.vertices.reverse⟩`
  (`(reversePoly P).vtx i = P.vtx (n - 1 - i)`).
  - `simple_reversePoly_iff : (reversePoly P).Simple ↔ P.Simple`;
  - `triangulates_reversePoly` : `T` triangulates `P` ⟹
    `T.map (triMap fun i => n - 1 - i)` triangulates `reversePoly P`;
  - `triangulates_of_triangulates_reversePoly`, `triangulates_reversePoly_iff`.

The equivalences carry the hypothesis that the indices of `T` are in range: for an arbitrary list
the backward direction is false, since the index maps send out-of-range indices to valid ones
(e.g. for `s = 0` the map `i ↦ (i + n) % n` sends `n` to `0`, so `[(n, 1, 2)]`, which is not a
triangulation of a triangle, is sent to `[(0, 1, 2)]`, which is).  The one-directional
statements hold for every list.
-/

@[expose] public section

namespace Chazelle.Hardening.Invariance

open Chazelle

/-! ### Cyclic shift -/

/-- The polygon with its vertex list cyclically shifted to start at vertex `s`. -/
def shiftPoly (P : Polygon) (s : ℕ) : Polygon := ⟨P.vertices.rotate s⟩

/-- The reversed polygon: the same vertices in the opposite boundary order. -/
def reversePoly (P : Polygon) : Polygon := ⟨P.vertices.reverse⟩

/-- `getD` below the length is indexing. -/
theorem getD_of_lt' {l : List Point} {i : ℕ} (h : i < l.length) (d : Point) :
    l.getD i d = l[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]; rfl

variable (P : Polygon)

@[simp] theorem n_shiftPoly (s : ℕ) : (shiftPoly P s).n = P.n := by
  simp [shiftPoly, Polygon.n]

/-- Vertex `i` of the shifted polygon is vertex `(i + s) % n` of `P`. -/
theorem vtx_shiftPoly (s : ℕ) {i : ℕ} (hi : i < P.n) :
    (shiftPoly P s).vtx i = P.vtx ((i + s) % P.n) := by
  have hi' : i < (P.vertices.rotate s).length := by simpa [Polygon.n] using hi
  have hn : 0 < P.vertices.length := by simp only [Polygon.n] at hi; omega
  unfold Polygon.vtx shiftPoly
  rw [getD_of_lt' hi', List.getElem_rotate,
    getD_of_lt' (by unfold Polygon.n; exact Nat.mod_lt _ hn)]
  rfl

/-- The shifted polygon is the rotation `Polygon.rotate` of `Chazelle.Existence`. -/
theorem shiftPoly_eq_rotate (s : ℕ) : shiftPoly P s = P.rotate s := by
  apply EarClip.polygon_ext
  apply List.ext_getElem
  · simp [shiftPoly, Polygon.rotate, Polygon.n]
  · intro k h1 h2
    have hk : k < P.n := by simpa [shiftPoly, Polygon.n] using h1
    have e1 := vtx_shiftPoly P s hk
    have e2 := Existence.vtx_rotate P s hk
    unfold Polygon.vtx at e1 e2
    rw [getD_of_lt' h1] at e1
    rw [getD_of_lt' h2] at e2
    rw [e1, e2, Nat.add_comm]

/-- **A cyclic shift preserves simplicity (both ways).** -/
theorem simple_shiftPoly_iff (s : ℕ) : (shiftPoly P s).Simple ↔ P.Simple := by
  rw [shiftPoly_eq_rotate]
  exact ⟨Mountain.simple_of_simple_rotate, Existence.simple_rotate P s⟩

/-- The shifted polygon has the same filled region. -/
theorem filled_shiftPoly (s : ℕ) : (shiftPoly P s).filled = P.filled := by
  rw [shiftPoly_eq_rotate, Existence.filled_rotate]

/-- The index arithmetic of the shift. -/
theorem shift_index {n : ℕ} (hn : 0 < n) (s : ℕ) {i : ℕ} (hi : i < n) :
    ((i + n - s % n) % n + s) % n = i := by
  have hr : s % n < n := Nat.mod_lt _ hn
  have hs : n * (s / n) + s % n = s := Nat.div_add_mod s n
  rw [Nat.mod_add_mod]
  have : i + n - s % n + s = i + n * (s / n + 1) := by rw [Nat.mul_succ]; omega
  rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi]

/-- The inverse index arithmetic of the shift. -/
theorem shift_index' {n : ℕ} (hn : 0 < n) (s : ℕ) {i : ℕ} (hi : i < n) :
    ((i + s) % n + n - s % n) % n = i := by
  have hr : s % n < n := Nat.mod_lt _ hn
  have hs : n * (s / n) + s % n = s := Nat.div_add_mod s n
  have hq : (i + s) % n = (i + s % n) % n := by rw [Nat.add_mod_mod]
  rw [hq]
  rcases Nat.lt_or_ge (i + s % n) n with h | h
  · rw [Nat.mod_eq_of_lt h, show i + s % n + n - s % n = i + n by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt hi]
  · have e : (i + s % n) % n = i + s % n - n := by
      rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]
    rw [e, show i + s % n - n + n - s % n = i by omega, Nat.mod_eq_of_lt hi]

/-- **A cyclic shift carries triangulations along.**  If `T` triangulates `P`, then the
relabelled list `T.map (triMap fun i => (i + n - s % n) % n)` triangulates `shiftPoly P s`. -/
theorem triangulates_shiftPoly (s : ℕ) {T : List Polygon.Triangle} (hT : P.Triangulates T) :
    (shiftPoly P s).Triangulates (T.map (triMap fun i => (i + P.n - s % P.n) % P.n)) := by
  have hn : 0 < P.n := by have := hT.2.1; omega
  refine triangulates_transport (n_shiftPoly P s).symm (filled_shiftPoly P s).symm
    (fun i _ => by rw [n_shiftPoly]; exact Nat.mod_lt _ hn) (fun i hi => ?_) hT
  rw [n_shiftPoly] at hi
  rw [vtx_shiftPoly P s (Nat.mod_lt _ hn), shift_index hn s hi]

/-- **The converse direction of the shift**, with the inverse index map. -/
theorem triangulates_of_triangulates_shiftPoly (s : ℕ) {T : List Polygon.Triangle}
    (hT : (shiftPoly P s).Triangulates T) :
    P.Triangulates (T.map (triMap fun i => (i + s) % P.n)) := by
  have hn : 0 < P.n := by have := hT.2.1; rw [n_shiftPoly] at this; omega
  exact triangulates_transport (n_shiftPoly P s) (filled_shiftPoly P s)
    (fun i _ => Nat.mod_lt _ hn) (fun i hi => vtx_shiftPoly P s hi) hT

/-- **The shift equivalence**, for lists whose indices are in range. -/
theorem triangulates_shiftPoly_iff (s : ℕ) {T : List Polygon.Triangle}
    (hT : ∀ t ∈ T, TriInRange P.n t) :
    P.Triangulates T ↔
      (shiftPoly P s).Triangulates (T.map (triMap fun i => (i + P.n - s % P.n) % P.n)) := by
  rcases Nat.eq_zero_or_pos P.n with h0 | hn
  · constructor
    · intro h; have := h.2.1; omega
    · intro h; have := h.2.1; rw [n_shiftPoly] at this; omega
  exact triangulates_transport_iff (n_shiftPoly P s) (filled_shiftPoly P s)
    (fun i _ => Nat.mod_lt _ hn) (fun i _ => Nat.mod_lt _ hn)
    (fun i hi => shift_index hn s hi) (fun i hi => vtx_shiftPoly P s hi) hT

/-- **Cyclic shift, for `s < n`** (`s < n`, index map `i ↦ (i + n - s) % n`). -/
theorem triangulates_shiftPoly_of_lt {s : ℕ} (hs : s < P.n) {T : List Polygon.Triangle}
    (hT : P.Triangulates T) :
    (shiftPoly P s).Triangulates (T.map (triMap fun i => (i + P.n - s) % P.n)) := by
  have := triangulates_shiftPoly P s hT
  rwa [Nat.mod_eq_of_lt hs] at this

/-- **Cyclic shift equivalence, for `s < n`** (`s < n`, in-range indices). -/
theorem triangulates_shiftPoly_iff_of_lt {s : ℕ} (hs : s < P.n) {T : List Polygon.Triangle}
    (hT : ∀ t ∈ T, TriInRange P.n t) :
    P.Triangulates T ↔
      (shiftPoly P s).Triangulates (T.map (triMap fun i => (i + P.n - s) % P.n)) := by
  have := triangulates_shiftPoly_iff P s hT
  rwa [Nat.mod_eq_of_lt hs] at this

/-! ### Reversal -/

@[simp] theorem n_reversePoly : (reversePoly P).n = P.n := by
  simp [reversePoly, Polygon.n]

/-- Vertex `i` of the reversed polygon is vertex `n - 1 - i` of `P`. -/
theorem vtx_reversePoly {i : ℕ} (hi : i < P.n) : (reversePoly P).vtx i = P.vtx (P.n - 1 - i) := by
  have hi' : i < P.vertices.reverse.length := by simpa [Polygon.n] using hi
  unfold Polygon.vtx reversePoly
  rw [getD_of_lt' hi', List.getElem_reverse,
    getD_of_lt' (by unfold Polygon.n; unfold Polygon.n at hi; omega)]
  rfl

/-- The reversal hypothesis in the form used by `Chazelle.Mountain.rev_simple`. -/
theorem rev_hyp : ∀ k < P.n, (reversePoly P).vtx k = P.vtx (P.n - 1 - k) :=
  fun _ hk => vtx_reversePoly P hk

/-- The reversal hypothesis, read backwards. -/
theorem rev_hyp' : ∀ k < (reversePoly P).n, P.vtx k = (reversePoly P).vtx ((reversePoly P).n - 1 - k) := by
  intro k hk
  rw [n_reversePoly] at hk ⊢
  rw [vtx_reversePoly P (by omega), show P.n - 1 - (P.n - 1 - k) = k by omega]

/-- **Reversal preserves simplicity (both ways).** -/
theorem simple_reversePoly_iff : (reversePoly P).Simple ↔ P.Simple :=
  ⟨Mountain.rev_simple (n_reversePoly P).symm (rev_hyp' P),
    Mountain.rev_simple (n_reversePoly P) (rev_hyp P)⟩

/-- The reversed polygon has the same filled region. -/
theorem filled_reversePoly : (reversePoly P).filled = P.filled :=
  Mountain.rev_filled (n_reversePoly P) (rev_hyp P)

/-- **Reversal carries triangulations along**, with the index map `i ↦ n - 1 - i`. -/
theorem triangulates_reversePoly {T : List Polygon.Triangle} (hT : P.Triangulates T) :
    (reversePoly P).Triangulates (T.map (triMap fun i => P.n - 1 - i)) := by
  refine triangulates_transport (n_reversePoly P).symm (filled_reversePoly P).symm
    (fun i hi => by rw [n_reversePoly] at hi ⊢; omega) (fun i hi => ?_) hT
  rw [n_reversePoly] at hi
  rw [vtx_reversePoly P (by omega), show P.n - 1 - (P.n - 1 - i) = i by omega]

/-- **The converse direction of the reversal** (the index map is an involution). -/
theorem triangulates_of_triangulates_reversePoly {T : List Polygon.Triangle}
    (hT : (reversePoly P).Triangulates T) :
    P.Triangulates (T.map (triMap fun i => P.n - 1 - i)) :=
  triangulates_transport (n_reversePoly P) (filled_reversePoly P)
    (fun i hi => by omega) (fun i hi => vtx_reversePoly P hi) hT

/-- **The reversal equivalence**, for lists whose indices are in range. -/
theorem triangulates_reversePoly_iff {T : List Polygon.Triangle}
    (hT : ∀ t ∈ T, TriInRange P.n t) :
    P.Triangulates T ↔ (reversePoly P).Triangulates (T.map (triMap fun i => P.n - 1 - i)) :=
  triangulates_transport_iff (n_reversePoly P) (filled_reversePoly P)
    (fun i hi => by omega) (fun i hi => by omega) (fun i hi => by omega)
    (fun i hi => vtx_reversePoly P hi) hT

end Chazelle.Hardening.Invariance
