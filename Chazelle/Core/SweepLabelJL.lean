module

public import Chazelle.Core.SweepLabelJ

/-!
# The sweep (WP-D), mirror part 5: label consistency for the left side of a junction

The mirror of `SweepLabelJ` for the sweep with `i = 1` (points of `C₂` located in the regions of
`S₁`): the walk of `C = J.whole`, read from the copy of the shared vertex left towards `C₁` (tour
position `m₁ + 2 m₂`), and the walk of `C₁`, read from the shared vertex (its last vertex, tour
position `m₁`), with the families

  `F₁⁺ = J.fusion S₁ ∅ ∪ topChords₁ J`   (in the model of `C`)   and   `S₁`   (in the model of
  `C₁`).

* `off_vertexEnd`: the positions at the last vertex of a chain are at offset `0` from its tour
  position (or `2m` when that tour position is `0`).
* `topChords₁`, `F₁plus`, `trans_left`.
* `lL1`, `lL2`, `lδ`, `corr_left`: the correspondence in the three cases.
* `LLabel`, `label_left`: lemma (K) for the left side.
-/

namespace Chazelle.Core

@[expose] public section

open Set Filter Topology
open Chazelle.Chain (SideAttach sideInArc sidePt sideLeft sideLeftOf sideE sidePrev sideNext)
open Chazelle.Visibility (rayPt)
open WalkEmbed

namespace Sweep

/-! ## Walk positions at the last vertex of a chain -/

section VertexEnd

variable (C : Chain)

/-- Arithmetic of the tour positions at the last vertex `m`. -/
theorem vertexEnd_arith {m b i : ℕ} (hm : 0 < m) (hb : b ≤ 2 * m) (hi : i ≤ 2 * m)
    (h : (b + i) % (2 * m) = m) :
    (i + 6 + (2 * m + 7) - (6 + (m + 2 * m - b) % (2 * m))) % (2 * m + 7) = 0 ∨
      ((m + 2 * m - b) % (2 * m) = 0 ∧
        (i + 6 + (2 * m + 7) - (6 + (m + 2 * m - b) % (2 * m))) % (2 * m + 7) = 2 * m) := by
  have hq : b + i = (b + i) / (2 * m) * (2 * m) + m := by
    have := Nat.div_add_mod (b + i) (2 * m)
    rw [h] at this; linarith
  have hq2 : (b + i) / (2 * m) ≤ 1 := by
    by_contra hc; push Not at hc
    have : 2 * (2 * m) ≤ (b + i) / (2 * m) * (2 * m) := Nat.mul_le_mul_right _ hc
    omega
  have key : ∀ x, x < 2 * (2 * m + 7) →
      x % (2 * m + 7) = if x < 2 * m + 7 then x else x - (2 * m + 7) := by
    intro x hx; split_ifs with h
    · exact Nat.mod_eq_of_lt h
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  have key2 : ∀ x, x < 2 * (2 * m) → x % (2 * m) = if x < 2 * m then x else x - 2 * m := by
    intro x hx; split_ifs with h
    · exact Nat.mod_eq_of_lt h
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [key2 _ (by omega)]
  interval_cases hq' : (b + i) / (2 * m) <;> split_ifs <;> rw [key _ (by omega)] <;>
    split_ifs <;> omega

/-- **The positions at the last vertex** of the walk of a chain model, read from its tour
position: offset `0`, or offset `2m` when that tour position is `0`. -/
theorem off_vertexEnd (hP : C.P.Simple) {p : ℕ} (hp : p < (chainModel C).W.n) {t : ℝ}
    (ht : 0 ≤ t) (ht1 : t < 1) (h : sidePt (chainModel C).W p t = C.vertex C.m) :
    off (chainModel C).W.n ((6 + tpos C C.m : ℕ) : ℝ) (p + t) = 0 ∨
      (tpos C C.m = 0 ∧ off (chainModel C).W.n ((6 + tpos C C.m : ℕ) : ℝ) (p + t) = 2 * C.m) := by
  obtain ⟨rfl, i, hi, rfl, hidx⟩ := pos_eq_vertex C hP C.sideBeta hp ht ht1 le_rfl h
  have hn := cm_n C
  have hτ := tpos_lt C C.m
  have hm := C.two_m_pos
  rw [off_key' (by rw [hn]; omega) hp le_rfl zero_lt_one, add_zero]
  have h0 : (bS C + i) % (2 * C.m) = C.m := by
    rw [Chain.sideIdx_eq] at hidx
    unfold Chain.sideE at hidx
    have := Nat.mod_lt (C.sideS C.sideBeta + i) hm
    split_ifs at hidx
    · exact hidx
    · omega
  have := vertexEnd_arith (m := C.m) (b := bS C) (i := i) (by omega) (bS_le C) hi h0
  unfold dOf
  rw [hn]
  unfold tpos
  rcases this with h | ⟨h1, h2⟩
  · left; rw [h]; simp
  · right; exact ⟨h1, by rw [h2]; push_cast; ring⟩

end VertexEnd

/-! ## The families -/

section FamiliesL

variable (J : Merge.Junction)

/-- **The top chords of `C` at the top of `C₁`** (the vertex chords of `C` at its vertex
`topIdx C₁`). -/
def topChords₁ : Set (Set Point) :=
  {d | ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ J.whole.DirFree J.left.topIdx σ ∧
    d = J.whole.chordSet J.left.topIdx σ}

/-- **The family `F₁⁺`** of the mirror sweep, in the model of `C`. -/
def F₁plus (S₁ : Set (Set Point)) : Set (Set Point) := J.fusion S₁ ∅ ∪ topChords₁ J

theorem topChords₁_subset_chords : topChords₁ J ⊆ J.whole.chords := by
  rintro d ⟨σ, hσ, hfree, rfl⟩
  have := J.left.topIdx_le
  exact ⟨_, σ, by simp only [Merge.Junction.whole_m, Merge.Junction.left_m] at this ⊢; omega,
    hσ, hfree, rfl⟩

theorem F₁plus_subset {S₁ : Set (Set Point)} (hS₁ : S₁ ⊆ Merge.augChords J.left) :
    F₁plus J S₁ ⊆ Merge.augChords J.whole := by
  rintro e (he | he)
  · exact J.fusion_subset_augChords hS₁ (empty_subset _) he
  · exact Merge.chords_subset_augChords _ (topChords₁_subset_chords J he)

theorem F₁plus_finite {S₁ : Set (Set Point)} (hS₁ : S₁.Finite) : (F₁plus J S₁).Finite :=
  (J.fusion_finite hS₁ finite_empty).union (J.whole.chords_finite.subset (topChords₁_subset_chords J))

/-- **Endpoints of the chords of `S₁`** other than the shared vertex lie on chords of the fusion
inside them. -/
theorem trans_left (hP : J.P.Simple) {S₁ : Set (Set Point)} (hS₁ : S₁ ⊆ Merge.augChords J.left) :
    ∀ c ∈ S₁, ∀ q ∈ c, q ∉ J.left.dom → q ≠ J.shared → ∃ e ∈ F₁plus J S₁, q ∈ e ∧ e ⊆ c := by
  intro c hc q hq hqD hqv
  obtain ⟨hL, hR⟩ := J.end_mem_fusion hP hS₁ (empty_subset _) (Or.inl hc)
  obtain ⟨y, a, b, hH, -, rfl, hl, hr⟩ := Merge.augChords_spec (hS₁ hc)
  obtain ⟨hq2, hqa, hqb⟩ := hq
  rcases hqa.lt_or_eq with h1 | h1
  · rcases hqb.lt_or_eq with h2 | h2
    · exact absurd (by rw [show q = (q.1, y) from Prod.ext rfl hq2]; exact hH.open_mem q.1 h1 h2)
        hqD
    · have hqr : Merge.rend (Visibility.hseg y a b) = q := by rw [hr]; exact Prod.ext h2.symm hq2.symm
      rw [hqr] at hR
      obtain ⟨e, he, hqe, hec⟩ := hR hqv
      exact ⟨e, Or.inl he, hqe, hec⟩
  · have hql : Merge.lend (Visibility.hseg y a b) = q := by rw [hl]; exact Prod.ext h1 hq2.symm
    rw [hql] at hL
    obtain ⟨e, he, hqe, hec⟩ := hL hqv
    exact ⟨e, Or.inl he, hqe, hec⟩

end FamiliesL

/-! ## The correspondence for the left side of a junction -/

section CorrLeft

variable (J : Merge.Junction)

/-- The length of the left stretch of the walk of `C` (read from the copy of the shared vertex
left towards `C₁`). -/
noncomputable def llen : ℕ :=
  if 2 * J.whole.m - tpos J.whole (J.m₁ + 2 * J.m₂) < 2 * J.m₁ then 2 * J.m₁ + 7 else 2 * J.m₁

/-- The length of the first agreeing piece of the left correspondence. -/
noncomputable def lL1 : ℕ :=
  if 2 * J.whole.m - tpos J.whole (J.m₁ + 2 * J.m₂) < 2 * J.m₁ then 2 * J.m₁ + 7
  else if 2 * J.m₁ ≤ 2 * J.left.m - tpos J.left J.m₁ then 2 * J.m₁
  else 2 * J.left.m - tpos J.left J.m₁

/-- The length of the second agreeing piece of the left correspondence (case G only). -/
noncomputable def lL2 : ℕ :=
  if 2 * J.whole.m - tpos J.whole (J.m₁ + 2 * J.m₂) < 2 * J.m₁ then 0
  else if 2 * J.m₁ ≤ 2 * J.left.m - tpos J.left J.m₁ then 0
  else 2 * J.m₁ - (2 * J.left.m - tpos J.left J.m₁)

/-- The gap of the left correspondence: the box block of `C₁` in case G. -/
noncomputable def lδ : ℕ :=
  if 2 * J.whole.m - tpos J.whole (J.m₁ + 2 * J.m₂) < 2 * J.m₁ then 0
  else if 2 * J.m₁ ≤ 2 * J.left.m - tpos J.left J.m₁ then 0
  else 7

theorem lL1_add_lL2 : lL1 J + lL2 J = llen J := by
  have := tpos_lt J.left J.m₁
  have hm1 : J.left.m = J.m₁ := rfl
  unfold lL1 lL2 llen
  split_ifs <;> omega

/-- **The correspondence for the left side of a junction.** -/
theorem corr_left (hP : J.P.Simple) (hT1 : TopStrict J.left) {S₁ : Set (Set Point)}
    (hS₁ : S₁ ⊆ Merge.augChords J.left) (hS₁f : S₁.Finite) :
    Corr (chainModel J.whole) (chainModel J.left) (F₁plus J S₁) S₁
      (6 + tpos J.whole (J.m₁ + 2 * J.m₂)) (6 + tpos J.left J.m₁) (lL1 J) (lL2 J) (lδ J) := by
  unfold lL1 lL2 lδ
  set C := J.whole with hC
  set C₁ := J.left with hC₁
  set W := (chainModel C).W with hW
  set W₁ := (chainModel C₁).W with hW₁
  have hn : W.n = 2 * C.m + 7 := cm_n C
  have hn₁ : W₁.n = 2 * C₁.m + 7 := cm_n C₁
  have hwm : C.m = J.m₁ + J.m₂ := rfl
  have hm1 : C₁.m = J.m₁ := rfl
  have h1 := J.one_le_m₁
  have h2 := J.one_le_m₂
  set τ := tpos C (J.m₁ + 2 * J.m₂) with hτ_def
  set τ' := tpos C₁ J.m₁ with hτ'_def
  have hτ : τ < 2 * C.m := tpos_lt C _
  have hτ' : τ' < 2 * C₁.m := tpos_lt C₁ _
  set ℓ := 2 * J.m₁ with hℓ_def
  set s := 2 * C.m - τ with hs_def
  set s' := 2 * C₁.m - τ' with hs'_def
  have hT : ∀ e, e ≤ ℓ → tourV C (J.m₁ + 2 * J.m₂) e = tourV C₁ J.m₁ e :=
    fun e he => tourV_left J he
  have hM := walkAx_chainModel (C := C) hP
  have hM₁ := walkAx_chainModel (C := C₁) hP
  have hR : C₁.radius = C.radius := FuseMath.radius_of_P J rfl
  have hg : 6 + τ < W.n := by rw [hn]; omega
  have hg' : 6 + τ' < W₁.n := by rw [hn₁]; omega
  have hv0 : W₁.vtx (6 + τ') = J.shared := by
    have := walk_tour C₁ J.m₁ 0 (by omega)
    rw [add_zero, Nat.mod_eq_of_lt hg', tourV_left_zero] at this
    exact this
  have hnoV : ∀ L : ℝ, (τ' = 0 → L ≤ 2 * C₁.m) → ∀ p < W₁.n, ∀ t : ℝ, 0 ≤ t → t < 1 →
      0 < off W₁.n ((6 + τ' : ℕ) : ℝ) (p + t) → off W₁.n ((6 + τ' : ℕ) : ℝ) (p + t) < L →
      sidePt W₁ p t ≠ W₁.vtx (6 + τ') := by
    intro L hL p hp t ht ht1 hpos hlt heq
    rw [hv0, show J.shared = C₁.vertex C₁.m from rfl] at heq
    have hvx := off_vertexEnd C₁ hP hp ht ht1 heq
    rw [show C₁.m = J.m₁ from rfl, ← hτ'_def, ← hW₁] at hvx
    rcases hvx with h | ⟨h0, h⟩
    · rw [h] at hpos; exact lt_irrefl _ hpos
    · have := hL h0
      have hc1 : (C₁.m : ℝ) = (J.m₁ : ℝ) := rfl
      rw [h] at hlt
      linarith
  have htrans : ∀ c ∈ S₁, ∀ q ∈ c, q ∉ (chainModel C₁).D → q ≠ W₁.vtx (6 + τ') →
      ∃ e ∈ F₁plus J S₁, q ∈ e ∧ e ⊆ c := by
    rw [hv0]; exact trans_left J hP hS₁
  have hnest : ∀ e ∈ F₁plus J S₁, ∀ e' ∈ F₁plus J S₁, e ⊆ e' → e = e' :=
    fun e he e' he' h => augChords_nest (F₁plus_subset J hS₁ he) (F₁plus_subset J hS₁ he') h
  have hFs := F₁plus_subset J hS₁
  have hFf := F₁plus_finite J hS₁f
  have hℓ : ℓ < 2 * C.m := by omega
  have hℓ' : ℓ ≤ 2 * C₁.m := by omega
  have hℓ'R : (ℓ : ℝ) ≤ 2 * C₁.m := by exact_mod_cast hℓ'
  by_cases hsl : s < ℓ
  · -- case Sh
    have hss : s = s' := (left_box_eq J hsl).symm
    have hA := agree_Sh hT hR.symm hℓ.le hℓ' hss hsl
    rw [ite_eq_left hsl, ite_eq_left hsl, ite_eq_left hsl]
    refine ⟨hM, hM₁, hFs, hFf, hS₁, hS₁f, hg, hg', by rw [hn]; omega,
      by rw [hn₁]; omega, fun _ => rfl, fun h => absurd h (lt_irrefl 0), hA, ?_,
      hnoV _ (fun h0 => absurd h0 (by omega)), htrans, fun h => absurd h (lt_irrefl 0), hnest⟩
    intro d hd
    obtain rfl : d = 0 := by omega
    simpa using hA (ℓ + 7) le_rfl
  push Not at hsl
  by_cases hsl' : ℓ ≤ s'
  · -- case N
    have hA := agree_N hT hsl hsl'
    rw [ite_eq_right (show ¬ s < ℓ by omega), ite_eq_right (show ¬ s < ℓ by omega),
      ite_eq_right (show ¬ s < ℓ by omega), ite_eq_left hsl', ite_eq_left hsl', ite_eq_left hsl']
    refine ⟨hM, hM₁, hFs, hFf, hS₁, hS₁f, hg, hg', by rw [hn]; omega,
      by rw [hn₁]; omega, fun _ => rfl, fun h => absurd h (lt_irrefl 0), hA, ?_,
      hnoV _ (fun _ => by push_cast; linarith), htrans, fun h => absurd h (lt_irrefl 0), hnest⟩
    intro d hd
    obtain rfl : d = 0 := by omega
    simpa using hA ℓ le_rfl
  -- case G
  push Not at hsl'
  have hA1 := agree_G1 hT hsl hsl'
  have hA2 := agree_G2 hT hℓ' hsl hsl'
  have hs'1 : 1 ≤ s' := by omega
  rw [ite_eq_right (show ¬ s < ℓ by omega), ite_eq_right (show ¬ s < ℓ by omega),
    ite_eq_right (show ¬ s < ℓ by omega), ite_eq_right (show ¬ ℓ ≤ s' by omega),
    ite_eq_right (show ¬ ℓ ≤ s' by omega), ite_eq_right (show ¬ ℓ ≤ s' by omega)]
  refine ⟨hM, hM₁, hFs, hFf, hS₁, hS₁f, hg, hg', by rw [hn]; omega,
    by rw [hn₁]; omega, fun h => absurd h (by norm_num), fun _ => by rw [hn₁]; omega, hA1, ?_,
    hnoV _ (fun h0 => absurd h0 (by omega)), htrans, ?_, hnest⟩
  · intro d hd
    have := hA2 d hd
    rwa [Nat.mod_add_mod, Nat.mod_add_mod] at this
  intro _
  set k₀ := (6 + τ + s') % W.n with hk₀
  have hk₀n : k₀ < W.n := Nat.mod_lt _ (by omega)
  have hpt : W.vtx k₀ = C₁.top := by
    rw [hA1 s' le_rfl]
    have := walk_box C₁ J.m₁ 0 (by omega)
    rw [add_zero] at this
    exact this
  have hprev : sidePrev W k₀ 0 = C₁.sideTour C₁.sideBeta (2 * C₁.m - 1) := by
    unfold sidePrev
    rw [ite_eq_left rfl, hk₀, mod_pred_mod (by omega) _ hs'1, hA1 (s' - 1) (by omega),
      show 6 + τ' + (s' - 1) = (2 * C₁.m - 1) + 6 by omega,
      Nat.mod_eq_of_lt (by rw [hn₁]; omega)]
    exact C₁.sideWalk_vtx_tour _ (by omega)
  have hnext : sideNext W k₀ = C₁.sideTour C₁.sideBeta 1 := by
    unfold sideNext
    rw [hk₀, hA2 1 (by omega)]
    rw [show (6 + τ' + s' + 7) % W₁.n = 6 by
        rw [hn₁, show 6 + τ' + s' + 7 = 6 + (2 * C₁.m + 7) by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)],
      Nat.mod_eq_of_lt (show 6 + 1 < W₁.n by rw [hn₁]; omega)]
    exact C₁.sideWalk_vtx_tour _ (by omega)
  have hkt : C₁.topIdx ≤ C.m := by
    have := C₁.topIdx_le; omega
  have hvert : C.vertex C₁.topIdx = C₁.top := Merge.Junction.whole_vertex J _
  obtain ⟨σ, hσ, hl⟩ := FuseMath.top_sector C₁ hP
  have hpt' : sidePt W k₀ 0 = C.vertex C₁.topIdx := by
    rw [Chazelle.Chain.sidePt_zero, hpt, hvert]
  have hl' : sideLeft W k₀ 0 (rayPt (C.vertex C₁.topIdx) σ 1) := by
    unfold sideLeft; rw [hprev, hnext, hpt', hvert]; exact hl
  obtain ⟨hfree, hA⟩ := FuseMath.sideAttach_chordSet hP hk₀n hkt hpt' hσ hl'
  refine ⟨_, Or.inr ⟨σ, hσ, hfree, rfl⟩, hA, ?_⟩
  rintro p t hat hne ⟨hpos, hlt⟩
  obtain ⟨hp, ht0, ht1, hxe, -⟩ := hat
  set d := dOf W.n (6 + τ) p with hd_def
  have hoff : off W.n ((6 + τ : ℕ) : ℝ) (p + t) = d + t := off_key' hg hp ht0 ht1
  rw [hoff] at hpos hlt
  have hcast : (s' : ℝ) + ((ℓ - s' : ℕ) : ℝ) = ℓ := by
    exact_mod_cast (show s' + (ℓ - s') = ℓ by omega)
  have hdl : d < ℓ := by
    have : (d : ℝ) < ℓ := by linarith
    exact_mod_cast this
  have hpd : (6 + τ + d) % W.n = p := add_dOf hg hp
  have hx : sidePt W p t ∈ C₁.set := by
    rw [← hpd]
    by_cases hds : d < s'
    · rw [hA1.sidePt_eq hds t, Nat.mod_eq_of_lt (show 6 + τ' + d < W₁.n by rw [hn₁]; omega),
        show 6 + τ' + d = (τ' + d) + 6 by ring]
      exact C₁.sideWalk_tour_pt_mem _ (by omega) (fun h => by omega) ht0 ht1
    · push Not at hds
      have := hA2.sidePt_eq (d := d - s') (by omega) t
      rw [Nat.mod_add_mod, Nat.mod_add_mod, show 6 + τ + s' + (d - s') = 6 + τ + d by omega,
        show 6 + τ' + s' + 7 + (d - s') = (d - s' + 6) + W₁.n by rw [hn₁]; omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (show d - s' + 6 < W₁.n by rw [hn₁]; omega)] at this
      rw [this]
      exact C₁.sideWalk_tour_pt_mem _ (by omega) (fun h => by omega) ht0 ht1
  have hx2 : (sidePt W p t).2 = C₁.top.2 := by
    rw [Chain.chordSet_eq_hseg] at hxe
    rw [hxe.1, hvert]
  exact hne ((hT1 _ hx hx2).trans (hpt'.trans hvert).symm)

end CorrLeft

/-! ## Lemma (K) for the left side -/

section LabelLeft

variable (J : Merge.Junction)

/-- **The label of a region of `F₁⁺`** (mirror of `RLabel`). -/
def LLabel (S₁ : Set (Set Point)) (G V : Set Point) : Prop :=
  ∃ d < lL1 J + lL2 J, ∃ t ∈ Ioo (0 : ℝ) 1,
    ¬ (chainModel J.whole).IsCut (F₁plus J S₁)
        ((((6 + tpos J.whole (J.m₁ + 2 * J.m₂)) + d) % (chainModel J.whole).W.n : ℕ) + t) ∧
      (chainModel J.whole).Faces
        (((6 + tpos J.whole (J.m₁ + 2 * J.m₂)) + d) % (chainModel J.whole).W.n) t G ∧
      (chainModel J.left).Faces
        (((6 + tpos J.left J.m₁) + dq (lL1 J) (lδ J) d) % (chainModel J.left).W.n) t V

/-- **Lemma (K) for the left side**: a region of `F₁⁺` has at most one label. -/
theorem label_left (hP : J.P.Simple) (hT1 : TopStrict J.left) {S₁ : Set (Set Point)}
    (hS₁ : S₁ ⊆ Merge.augChords J.left) (hS₁f : S₁.Finite) {G : Set Point}
    (hG : G ∈ (chainModel J.whole).regions (F₁plus J S₁)) {V V' : Set Point}
    (hV : V ∈ (chainModel J.left).regions S₁) (hV' : V' ∈ (chainModel J.left).regions S₁)
    (h : LLabel J S₁ G V) (h' : LLabel J S₁ G V') : V = V' := by
  obtain ⟨d, hd, t, ht, hc, hf, hfV⟩ := h
  obtain ⟨d', hd', t', ht', hc', hf', hfV'⟩ := h'
  exact (corr_left J hP hT1 hS₁ hS₁f).label_gen hd hd' ht ht' hc hc' hG hf hf' hV hV' hfV hfV'

end LabelLeft

end Sweep

end

end Chazelle.Core
