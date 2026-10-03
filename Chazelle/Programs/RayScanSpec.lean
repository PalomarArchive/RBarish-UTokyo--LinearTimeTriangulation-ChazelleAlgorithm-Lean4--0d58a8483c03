module

public import Chazelle.Programs.RayScan
public import Chazelle.Jordan.SegmentFacts

/-!
# What the ray-shooting scan computes, geometrically

`FirstHitRight P q x`: `x` is the smallest hit abscissa of the horizontal ray to the right from
`q` over the edges of `P` that it hits (half-open straddling rule `StraddlesY`, see
`EdgeHit.lean`).  The scan `rayScanStmt` computes exactly this (`rayScan_exec_firstHit`).

Consequences, all honest about the half-open convention:

* `fst_eq_hitX_of_mem_segment`: a straddling segment meets the horizontal line through `q`
  exactly once, at abscissa `hitX q u v`.
* `FirstHitRight.mem_boundary`: `(x, q.2) ∈ P.boundary`; `FirstHitRight.lt`: `q.1 < x`.
* `FirstHitRight.not_straddlesY_of_between`: a point of edge `i` on the horizontal line with
  abscissa strictly between `q.1` and `x` lies on a *non-straddling* edge (a horizontal edge at
  height `q.2`, or an edge touching the line at an endpoint on the wrong half-open side).
  Nothing more is claimed: such boundary points may exist.
* `FirstHitRight.unique`, `exists_firstHitRight`: the first hit is unique and exists as soon as
  some edge is hit.
-/

namespace Chazelle

namespace Programs

open Machine

@[expose] public section

/-! ### A straddling segment meets the horizontal line only at `hitX` -/

/-- **Uniqueness of the crossing.**  If the edge `u v` straddles the ordinate of `q` and `p` is a
point of the closed segment `u v` on the horizontal line through `q`, then `p.1 = hitX q u v`. -/
theorem fst_eq_hitX_of_mem_segment {q u v p : Point} (h : StraddlesY q u v)
    (hp : p ∈ Chazelle.segment u v) (hy : p.2 = q.2) : p.1 = hitX q u v := by
  have hd : v.2 - u.2 ≠ 0 := h.sub_ne_zero
  obtain ⟨t, -, -, rfl⟩ := hp
  simp only at hy ⊢
  have ht : t = (q.2 - u.2) / (v.2 - u.2) := by
    rw [eq_div_iff hd]; linarith
  rw [ht]; unfold hitX; ring

/-- On a straddling edge, the points of the horizontal line through `q` that lie on the edge
are exactly those with abscissa `hitX q u v`. -/
theorem mem_segment_iff_fst_eq_hitX {q u v p : Point} (h : StraddlesY q u v) (hy : p.2 = q.2) :
    p ∈ Chazelle.segment u v ↔ p.1 = hitX q u v := by
  constructor
  · intro hp; exact fst_eq_hitX_of_mem_segment h hp hy
  · intro hx
    have : p = (hitX q u v, q.2) := Prod.ext hx hy
    rw [this]; exact hitX_mem_segment h

/-! ### The first hit -/

/-- `x` is the abscissa of the first hit of the horizontal ray to the right from `q` on the
boundary of `P`: some edge `i < n` is hit (`HitsRight`, half-open rule) with hit abscissa `x`,
and `x` is `≤` the hit abscissa of every hit edge. -/
def FirstHitRight (P : Polygon) (q : Point) (x : ℝ) : Prop :=
  (∃ i, i < P.n ∧ HitsRight q (P.vtx i) (P.vtx ((i + 1) % P.n)) ∧
    x = hitX q (P.vtx i) (P.vtx ((i + 1) % P.n))) ∧
  (∀ i, i < P.n → HitsRight q (P.vtx i) (P.vtx ((i + 1) % P.n)) →
    x ≤ hitX q (P.vtx i) (P.vtx ((i + 1) % P.n)))

variable {P : Polygon} {q : Point} {x y : ℝ}

/-- The first hit point lies on the boundary. -/
theorem FirstHitRight.mem_boundary (h : FirstHitRight P q x) : (x, q.2) ∈ P.boundary := by
  obtain ⟨⟨i, hi, hhit, rfl⟩, -⟩ := h
  exact ⟨i, hi, hitX_mem_segment hhit.1⟩

/-- The first hit is strictly to the right of `q`. -/
theorem FirstHitRight.lt (h : FirstHitRight P q x) : q.1 < x := by
  obtain ⟨⟨i, hi, hhit, rfl⟩, -⟩ := h
  exact hhit.2

/-- The first hit is unique. -/
theorem FirstHitRight.unique (h₁ : FirstHitRight P q x) (h₂ : FirstHitRight P q y) : x = y := by
  obtain ⟨⟨i, hi, hhit, rfl⟩, hmin₁⟩ := h₁
  obtain ⟨⟨j, hj, hhit', rfl⟩, hmin₂⟩ := h₂
  exact le_antisymm (hmin₁ j hj hhit') (hmin₂ i hi hhit)

/-- A hit abscissa of a straddling edge, when to the right of `q`, is not before the first
hit. -/
theorem FirstHitRight.le_hitX (h : FirstHitRight P q x) {i : ℕ} (hi : i < P.n)
    (hs : StraddlesY q (P.vtx i) (P.vtx ((i + 1) % P.n)))
    (hq : q.1 < hitX q (P.vtx i) (P.vtx ((i + 1) % P.n))) :
    x ≤ hitX q (P.vtx i) (P.vtx ((i + 1) % P.n)) :=
  h.2 i hi ⟨hs, hq⟩

/-- **No straddling edge crosses the open segment from `q` to the first hit.**  A point `p` of
edge `i` on the horizontal line through `q` with `q.1 < p.1 < x` lies on an edge that does
*not* straddle the ordinate of `q` (in the half-open sense). -/
theorem FirstHitRight.not_straddlesY_of_between (h : FirstHitRight P q x) {i : ℕ} (hi : i < P.n)
    {p : Point} (hp : p ∈ P.edge i) (hy : p.2 = q.2) (hq : q.1 < p.1) (hx : p.1 < x) :
    ¬ StraddlesY q (P.vtx i) (P.vtx ((i + 1) % P.n)) := by
  intro hs
  have hpx : p.1 = hitX q (P.vtx i) (P.vtx ((i + 1) % P.n)) :=
    fst_eq_hitX_of_mem_segment hs hp hy
  have hle := h.le_hitX hi hs (hpx ▸ hq)
  rw [← hpx] at hle
  exact absurd hx (not_lt.2 hle)

/-- Every boundary point on the horizontal line strictly between `q` and the first hit lies on
a non-straddling edge. -/
theorem FirstHitRight.boundary_between (h : FirstHitRight P q x) {p : Point}
    (hp : p ∈ P.boundary) (hy : p.2 = q.2) (hq : q.1 < p.1) (hx : p.1 < x) :
    ∃ i, i < P.n ∧ p ∈ P.edge i ∧ ¬ StraddlesY q (P.vtx i) (P.vtx ((i + 1) % P.n)) := by
  obtain ⟨i, hi, hpi⟩ := hp
  exact ⟨i, hi, hpi, h.not_straddlesY_of_between hi hpi hy hq hx⟩

/-- Among the hit edges with index `< m` there is one of minimal hit abscissa. -/
theorem exists_min_edgeHitX (P : Polygon) (q : Point) (m : ℕ)
    (hex : ∃ i, i < m ∧ EdgeHit P q i) :
    ∃ x, (∃ i, i < m ∧ EdgeHit P q i ∧ x = edgeHitX P q i) ∧
      ∀ i, i < m → EdgeHit P q i → x ≤ edgeHitX P q i := by
  induction m with
  | zero => obtain ⟨i, hi, -⟩ := hex; omega
  | succ m ih =>
    by_cases hm : ∃ i, i < m ∧ EdgeHit P q i
    · obtain ⟨x, ⟨i, hi, hhit, rfl⟩, hmin⟩ := ih hm
      by_cases hhm : EdgeHit P q m
      · by_cases hlt : edgeHitX P q m < edgeHitX P q i
        · refine ⟨edgeHitX P q m, ⟨m, by omega, hhm, rfl⟩, ?_⟩
          intro j hj hj'
          rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
          · exact hlt.le.trans (hmin j hj hj')
          · exact le_rfl
        · refine ⟨edgeHitX P q i, ⟨i, by omega, hhit, rfl⟩, ?_⟩
          intro j hj hj'
          rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
          · exact hmin j hj hj'
          · exact not_lt.1 hlt
      · refine ⟨edgeHitX P q i, ⟨i, by omega, hhit, rfl⟩, ?_⟩
        intro j hj hj'
        rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
        · exact hmin j hj hj'
        · exact absurd hj' hhm
    · obtain ⟨i, hi, hhit⟩ := hex
      have him : i = m := by
        by_contra hne
        exact hm ⟨i, by omega, hhit⟩
      subst him
      refine ⟨edgeHitX P q i, ⟨i, by omega, hhit, rfl⟩, ?_⟩
      intro j hj hj'
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
      · exact absurd ⟨j, hj, hj'⟩ hm
      · exact le_rfl

/-- **Existence.**  If some edge is hit, there is a first hit. -/
theorem exists_firstHitRight (P : Polygon) (q : Point)
    (hex : ∃ i, i < P.n ∧ HitsRight q (P.vtx i) (P.vtx ((i + 1) % P.n))) :
    ∃ x, FirstHitRight P q x :=
  exists_min_edgeHitX P q P.n hex

/-- The first hit exists iff some edge is hit. -/
theorem exists_firstHitRight_iff (P : Polygon) (q : Point) :
    (∃ x, FirstHitRight P q x) ↔
      ∃ i, i < P.n ∧ HitsRight q (P.vtx i) (P.vtx ((i + 1) % P.n)) :=
  ⟨fun ⟨_, ⟨i, hi, hhit, _⟩, _⟩ => ⟨i, hi, hhit⟩, exists_firstHitRight P q⟩

/-! ### The program computes the first hit -/

/-- **The scan computes the first hit.**  From any word-bounded configuration with
`P.n + 1 ≤ W` and query `q = (rreg 9, rreg 10)`: cost `≤ 33 * P.n + 8`; `nreg 5 ∈ {0, 1}`;
`nreg 5 = 1` iff the ray hits some edge; and then `rreg 11` is the first hit abscissa
(`FirstHitRight`).  The query registers and the output are unchanged (the full frame is in
`rayScan_exec`). -/
theorem rayScan_exec_firstHit (P : Polygon) (W : ℕ) (hn : P.n + 1 ≤ W) (c : Config)
    (hc : WordsBounded W c) :
    ∃ c' k, Exec P W rayScanStmt c c' k ∧ k ≤ 33 * P.n + 8 ∧
      (c'.nreg 5 = 0 ∨ c'.nreg 5 = 1) ∧
      (c'.nreg 5 = 1 ↔ ∃ i, i < P.n ∧
        HitsRight (c.rreg 9, c.rreg 10) (P.vtx i) (P.vtx ((i + 1) % P.n))) ∧
      (c'.nreg 5 = 1 → FirstHitRight P (c.rreg 9, c.rreg 10) (c'.rreg 11)) ∧
      c'.rreg 9 = c.rreg 9 ∧ c'.rreg 10 = c.rreg 10 ∧ c'.output = c.output := by
  obtain ⟨c', k, ex, hk, h01, hiff, hfound, -, -, -, h9, h10, -, -, -, -, hout⟩ :=
    rayScan_exec P W hn c hc
  refine ⟨c', k, ex, hk, h01, hiff, fun h5 => ?_, h9, h10, hout⟩
  obtain ⟨hlt, hhit, hx, hmin⟩ := hfound h5
  exact ⟨⟨c'.nreg 4, hlt, hhit, hx⟩, hmin⟩

/-- **The geometric guarantee of the scan.**  When the scan reports a hit, the point
`(rreg 11, qy)` is on the boundary, strictly to the right of `q`, and every point of an edge
`i` on the horizontal line through `q` strictly between `q` and that point lies on an edge that
does not straddle the ordinate of `q` (half-open rule). -/
theorem rayScan_exec_geometric (P : Polygon) (W : ℕ) (hn : P.n + 1 ≤ W) (c : Config)
    (hc : WordsBounded W c) :
    ∃ c' k, Exec P W rayScanStmt c c' k ∧ k ≤ 33 * P.n + 8 ∧
      (c'.nreg 5 = 1 ↔ ∃ i, i < P.n ∧
        HitsRight (c.rreg 9, c.rreg 10) (P.vtx i) (P.vtx ((i + 1) % P.n))) ∧
      (c'.nreg 5 = 1 →
        (c'.rreg 11, c.rreg 10) ∈ P.boundary ∧ c.rreg 9 < c'.rreg 11 ∧
        ∀ i, i < P.n → ∀ p ∈ P.edge i, p.2 = c.rreg 10 → c.rreg 9 < p.1 → p.1 < c'.rreg 11 →
          ¬ StraddlesY (c.rreg 9, c.rreg 10) (P.vtx i) (P.vtx ((i + 1) % P.n))) := by
  obtain ⟨c', k, ex, hk, -, hiff, hfirst, -, -, -⟩ := rayScan_exec_firstHit P W hn c hc
  refine ⟨c', k, ex, hk, hiff, fun h5 => ?_⟩
  have h := hfirst h5
  exact ⟨h.mem_boundary, h.lt, fun i hi p hp hy hq hx => h.not_straddlesY_of_between hi hp hy hq hx⟩

end

end Programs

end Chazelle
