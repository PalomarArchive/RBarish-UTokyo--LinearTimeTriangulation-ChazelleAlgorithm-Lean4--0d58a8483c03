module

public import Chazelle.Core.SweepAnswer

/-!
# The sweep (WP-D), part 4: label consistency (lemma (K))

The corrected sweep (design doc §10.y, finding S2) tracks, along the part of the walk of
`C = J.whole` that belongs to `C₁`, the regions of the family `F₂⁺ = J.fusion ∅ S₂ ∪ T₂` (the
chords of `C` seen from the endpoints of the chords of `S₂`, the shared chords and the chords of
`C` at the top of `C₂`), and labels each with a region of `S₂`.  Lemma (K) says that the label is
well defined: two walk positions of `C` on the `C₂` side facing the same region of `F₂⁺`
correspond to positions of the walk of `C₂` facing the same region of `S₂`.

This file proves (K) for two abstract models whose walks agree along two pieces
(`label_gen`): the separations of `S` are mirrored by separations of `F`.

* `xor_btw`, `sep_iff_btw`: a chord separates two keys iff exactly one of its attachments lies
  strictly between them (measured in offsets from a base outside).
* `label_gen`: the generic lemma (K).
-/

namespace Chazelle.Core

@[expose] public section

open Set Filter Topology
open Chazelle.Chain (SideAttach sideInArc sidePt sideLeft)
open WalkEmbed

namespace Sweep

/-! ## Separation as betweenness -/

/-- `r` lies strictly between `p` and `q`. -/
def Btw (p q r : ℝ) : Prop := (p < r ∧ r < q) ∨ (q < r ∧ r < p)

theorem Btw.symm {p q r : ℝ} (h : Btw p q r) : Btw q p r := Or.symm h

/-- **Four points on a line**: `x`, `y` are on different sides of the interval `(a, b)` iff
exactly one of `a`, `b` lies between `x` and `y`. -/
theorem xor_btw {a b x y : ℝ} (hab : a < b) (hxy : x ≠ y) (hxa : x ≠ a) (hxb : x ≠ b)
    (hya : y ≠ a) (hyb : y ≠ b) :
    ((a < x ∧ x < b) ↔ ¬ (a < y ∧ y < b)) ↔ (Btw x y a ↔ ¬ Btw x y b) := by
  unfold Btw
  rcases lt_or_gt_of_ne hxa with h1 | h1 <;> rcases lt_or_gt_of_ne hxb with h2 | h2 <;>
    rcases lt_or_gt_of_ne hya with h3 | h3 <;> rcases lt_or_gt_of_ne hyb with h4 | h4 <;>
    rcases lt_or_gt_of_ne hxy with h5 | h5 <;>
    first
    | (exfalso; linarith)
    | simp [h1, h2, h3, h4, lt_asymm]

/-- **Separation as betweenness of offsets.**  For keys on a cycle of length `n`, measured by
offsets from a base `g`: the interval `(a, b)` separates `x` from `y` iff exactly one of `a`, `b`
lies strictly between `x` and `y` in offsets. -/
theorem sep_iff_btw {n g a b x y : ℝ} (hg : 0 ≤ g) (hgn : g < n) (ha : 0 ≤ a) (han : a < n)
    (hb : 0 ≤ b) (hbn : b < n) (hx : 0 ≤ x) (hxn : x < n) (hy : 0 ≤ y) (hyn : y < n)
    (hab : a ≠ b) (hxy : x ≠ y) (hxa : x ≠ a) (hxb : x ≠ b) (hya : y ≠ a) (hyb : y ≠ b) :
    (sideInArc a b x ↔ ¬ sideInArc a b y) ↔
      (Btw (off n g x) (off n g y) (off n g a) ↔ ¬ Btw (off n g x) (off n g y) (off n g b)) := by
  have hne : ∀ {u w : ℝ}, 0 ≤ u → u < n → 0 ≤ w → w < n → u ≠ w → off n g u ≠ off n g w :=
    fun hu hun hw hwn huw h => huw (off_inj hg hgn hu hun hw hwn h)
  have hoab := hne ha han hb hbn hab
  have hoxy := hne hx hxn hy hyn hxy
  have hoxa := hne hx hxn ha han hxa
  have hoxb := hne hx hxn hb hbn hxb
  have hoya := hne hy hyn ha han hya
  have hoyb := hne hy hyn hb hbn hyb
  rcases lt_or_gt_of_ne hoab with h | h
  · rw [sideInArc_iff_off hg hgn ha han hb hbn hx hxn h,
      sideInArc_iff_off hg hgn ha han hb hbn hy hyn h]
    exact xor_btw h hoxy hoxa hoxb hoya hoyb
  · rw [Chazelle.Chain.sideInArc_swap hab hxa hxb, Chazelle.Chain.sideInArc_swap hab hya hyb,
      sideInArc_iff_off hg hgn hb hbn ha han hx hxn h,
      sideInArc_iff_off hg hgn hb hbn ha han hy hyn h]
    have key := xor_btw h hoxy hoxb hoxa hoyb hoya
    have prop : ∀ PX PY BA BB : Prop, ((PX ↔ ¬PY) ↔ (BB ↔ ¬BA)) →
        ((¬PX ↔ ¬¬PY) ↔ (BA ↔ ¬BB)) := by
      intro PX PY BA BB h; by_cases h1 : PX <;> by_cases h2 : PY <;> by_cases h3 : BA <;>
        by_cases h4 : BB <;> simp_all
    exact prop _ _ _ _ key


/-! ## Endpoints of admissible chords -/

/-- A point of an admissible chord outside the domain is an endpoint. -/
theorem end_of_not_mem {M : Model} (hM : WalkAx M) {c : Set Point} (hc : c ∈ M.Adm) :
    ∃ a b : Point, a ≠ b ∧ c = Chazelle.segment a b ∧
      ∀ x ∈ c, x ∉ M.D → x = a ∨ x = b := by
  obtain ⟨a, b, hab, hcab, -, hopen, -, -⟩ := hM.ends c hc
  refine ⟨a, b, hab, hcab, fun x hx hxD => ?_⟩
  rw [hcab] at hx
  obtain ⟨s, hs0, hs1, rfl⟩ := Geometry.mem_segment_iff_lerp.1 hx
  rcases hs0.lt_or_eq with hs0 | hs0
  · rcases hs1.lt_or_eq with hs1 | hs1
    · exact absurd (hopen s ⟨hs0, hs1⟩) hxD
    · right; rw [hs1, Geometry.lerp_one]
  · left; rw [← hs0, Geometry.lerp_zero]

/-- An admissible chord inside another one containing both endpoints of the latter is equal to
it. -/
theorem eq_of_ends {M M₂ : Model} (hM : WalkAx M) (hM₂ : WalkAx M₂) {e c : Set Point}
    (he : e ∈ M.Adm) (hc : c ∈ M₂.Adm) (hec : e ⊆ c) {q y : Point} (hqy : q ≠ y) (hq : q ∈ e)
    (hy : y ∈ e) (hqD : q ∉ M₂.D) (hyD : y ∉ M₂.D) : e = c := by
  obtain ⟨a, b, hab, hcab, hend⟩ := end_of_not_mem hM₂ hc
  obtain ⟨a1, b1, -, heab, -⟩ := end_of_not_mem hM he
  have hqc := hend q (hec hq) hqD
  have hyc := hend y (hec hy) hyD
  have hconv : Convex ℝ e := by rw [heab]; exact Geometry.segment_convex _ _
  refine Set.Subset.antisymm hec ?_
  rw [hcab]
  rcases hqc with rfl | rfl <;> rcases hyc with rfl | rfl
  · exact absurd rfl hqy
  · exact Geometry.segment_subset_of_convex hconv hq hy
  · exact Geometry.segment_subset_of_convex hconv hy hq
  · exact absurd rfl hqy

/-! ## Two walks agreeing along two pieces -/

/-- **A correspondence** between the walk of a model `M` (read from the vertex `g`) and the walk
of a model `M₂` (read from `g'`): they agree along a first piece of length `L1` and, after a gap of
`δ` walk vertices of `M₂` (the box of `C₂`, when `δ > 0`), along a second piece of length `L2`.
Chords of `S` (in `M₂`) through walk points of `M₂` other than the base point contain chords of
`F` (in `M`) through the same point; when there is a gap, a chord of `F` is attached at the split
vertex of `M` and has its other attachments outside the stretch; distinct chords of `F` are not
nested. -/
structure Corr (M M₂ : Model) (F S : Set (Set Point)) (g g' L1 L2 δ : ℕ) : Prop where
  hM : WalkAx M
  hM₂ : WalkAx M₂
  hF : F ⊆ M.Adm
  hfin : F.Finite
  hS : S ⊆ M₂.Adm
  hSfin : S.Finite
  hg : g < M.W.n
  hg' : g' < M₂.W.n
  hL : L1 + L2 ≤ M.W.n
  hL₂ : L1 + δ + L2 ≤ M₂.W.n
  hδ : δ = 0 → L2 = 0
  hfull : 0 < δ → L1 + δ + L2 = M₂.W.n
  A1 : Agree M.W M₂.W g g' L1
  A2 : Agree M.W M₂.W (g + L1) (g' + L1 + δ) L2
  noV : ∀ p < M₂.W.n, ∀ t : ℝ, 0 ≤ t → t < 1 → 0 < off M₂.W.n g' (p + t) →
    off M₂.W.n g' (p + t) < L1 + δ + L2 → sidePt M₂.W p t ≠ M₂.W.vtx g'
  trans : ∀ c ∈ S, ∀ q ∈ c, q ∉ M₂.D → q ≠ M₂.W.vtx g' → ∃ e ∈ F, q ∈ e ∧ e ⊆ c
  box : 0 < δ → ∃ e ∈ F, SideAttach M.W e ((g + L1) % M.W.n) 0 ∧ ∀ (p : ℕ) (t : ℝ),
    SideAttach M.W e p t → sidePt M.W p t ≠ sidePt M.W ((g + L1) % M.W.n) 0 →
      ¬ (0 < off M.W.n g (p + t) ∧ off M.W.n g (p + t) < L1 + L2)
  nest : ∀ e ∈ F, ∀ e' ∈ F, e ⊆ e' → e = e'

/-- The offset in the walk of `M₂` of the offset `d` of the walk of `M`. -/
def dq (L1 δ d : ℕ) : ℕ := if d < L1 then d else d + δ

namespace Corr

variable {M M₂ : Model} {F S : Set (Set Point)} {g g' L1 L2 δ : ℕ}

theorem n_pos (hC : Corr M M₂ F S g g' L1 L2 δ) : 0 < M.W.n := by have := hC.hg; omega

theorem n₂_pos (hC : Corr M M₂ F S g g' L1 L2 δ) : 0 < M₂.W.n := by have := hC.hg'; omega

theorem dq_lt (hC : Corr M M₂ F S g g' L1 L2 δ) {d : ℕ} (hd : d < L1 + L2) :
    dq L1 δ d < M₂.W.n := by
  have := hC.hL₂; unfold dq; split_ifs <;> omega

/-- Agreeing points. -/
theorem sidePt_eq (hC : Corr M M₂ F S g g' L1 L2 δ) {d : ℕ} (hd : d < L1 + L2) (t : ℝ) :
    sidePt M.W ((g + d) % M.W.n) t = sidePt M₂.W ((g' + dq L1 δ d) % M₂.W.n) t := by
  unfold dq
  split_ifs with h
  · exact hC.A1.sidePt_eq h t
  · have := hC.A2.sidePt_eq (d := d - L1) (by omega) t
    rwa [show g + L1 + (d - L1) = g + d by omega,
      show g' + L1 + δ + (d - L1) = g' + (d + δ) by omega] at this

/-- Agreeing attachments (away from the base and the split vertex). -/
theorem attach_iff (hC : Corr M M₂ F S g g' L1 L2 δ) {d : ℕ} (hd : d < L1 + L2) {t : ℝ}
    (hsec : t = 0 → d ≠ 0 ∧ d ≠ L1) (c : Set Point) :
    SideAttach M.W c ((g + d) % M.W.n) t ↔ SideAttach M₂.W c ((g' + dq L1 δ d) % M₂.W.n) t := by
  unfold dq
  split_ifs with h
  · exact hC.A1.sideAttach_iff hC.n_pos hC.n₂_pos h (fun h0 => by
      have := (hsec h0).1; omega) c
  · have := hC.A2.sideAttach_iff hC.n_pos hC.n₂_pos (d := d - L1) (by omega) (t := t)
      (fun h0 => by have := (hsec h0).2; omega) c
    rwa [show g + L1 + (d - L1) = g + d by omega,
      show g' + L1 + δ + (d - L1) = g' + (d + δ) by omega] at this

/-- Agreeing faced sets. -/
theorem faces_iff (hC : Corr M M₂ F S g g' L1 L2 δ) {d : ℕ} (hd : d < L1 + L2) (t : ℝ)
    (U : Set Point) :
    M.Faces ((g + d) % M.W.n) t U ↔ M₂.Faces ((g' + dq L1 δ d) % M₂.W.n) t U := by
  unfold dq
  split_ifs with h
  · exact hC.A1.faces_iff h t U
  · have := hC.A2.faces_iff (M := M) (M' := M₂) (d := d - L1) (by omega) t U
    rwa [show g + L1 + (d - L1) = g + d by omega,
      show g' + L1 + δ + (d - L1) = g' + (d + δ) by omega] at this

/-- The offset of a position of the stretch of `M`. -/
theorem off_M (hC : Corr M M₂ F S g g' L1 L2 δ) {d : ℕ} (hd : d < L1 + L2) {t : ℝ}
    (ht : 0 ≤ t) (ht1 : t < 1) :
    off M.W.n g (((g + d) % M.W.n : ℕ) + t) = d + t :=
  off_key hC.hg (by have := hC.hL; omega) ht ht1

/-- The offset of the corresponding position of `M₂`. -/
theorem off_M₂ (hC : Corr M M₂ F S g g' L1 L2 δ) {d : ℕ} (hd : d < L1 + L2) {t : ℝ}
    (ht : 0 ≤ t) (ht1 : t < 1) :
    off M₂.W.n g' (((g' + dq L1 δ d) % M₂.W.n : ℕ) + t) = dq L1 δ d + t :=
  off_key hC.hg' (hC.dq_lt hd) ht ht1

/-- **Transfer of an attachment** from `M₂` to `M` along the stretch. -/
theorem transfer (hC : Corr M M₂ F S g g' L1 L2 δ) {d : ℕ} (hd : d < L1 + L2) {t : ℝ}
    (ht : 0 ≤ t) (ht1 : t < 1) (hsec : t = 0 → d ≠ 0 ∧ d ≠ L1) {c : Set Point} (hc : c ∈ S)
    (hA : SideAttach M₂.W c ((g' + dq L1 δ d) % M₂.W.n) t) :
    ∃ e ∈ F, e ⊆ c ∧ sidePt M.W ((g + d) % M.W.n) t ∈ e ∧
      SideAttach M.W e ((g + d) % M.W.n) t := by
  have hpos : 0 < (dq L1 δ d : ℝ) + t := by
    rcases ht.lt_or_eq with h | h
    · have : (0 : ℝ) ≤ dq L1 δ d := Nat.cast_nonneg _
      linarith
    · have hd0 := (hsec h.symm).1
      have : 1 ≤ dq L1 δ d := by unfold dq; split_ifs <;> omega
      have : (1 : ℝ) ≤ dq L1 δ d := by exact_mod_cast this
      linarith
  have hlt : (dq L1 δ d : ℝ) + t < L1 + δ + L2 := by
    have : dq L1 δ d + 1 ≤ L1 + δ + L2 := by unfold dq; split_ifs <;> omega
    have : (dq L1 δ d : ℝ) + 1 ≤ L1 + δ + L2 := by exact_mod_cast this
    linarith
  have hq : sidePt M₂.W ((g' + dq L1 δ d) % M₂.W.n) t ≠ M₂.W.vtx g' := by
    refine hC.noV _ (Nat.mod_lt _ hC.n₂_pos) t ht ht1 ?_ ?_ <;> rw [hC.off_M₂ hd ht ht1]
    · exact hpos
    · exact hlt
  have hqD : sidePt M₂.W ((g' + dq L1 δ d) % M₂.W.n) t ∉ M₂.D :=
    hC.hM₂.trace _ (Nat.mod_lt _ hC.n₂_pos) t ht ht1.le
  obtain ⟨e, he, hqe, hec⟩ := hC.trans c hc _ hA.2.2.2.1 hqD hq
  have hpt := hC.sidePt_eq hd t
  refine ⟨e, he, hec, by rw [hpt]; exact hqe, ?_⟩
  rw [hC.attach_iff hd hsec]
  obtain ⟨hp, ht0, ht1', -, r, hr, hl⟩ := hA
  exact ⟨hp, ht0, ht1', hqe, r, hr, fun x hx => hl x (hec hx)⟩

end Corr

/-! ## Collapsing the gap -/

/-- The offset of the walk of `M` corresponding to the offset `o` of the walk of `M₂` (the gap
`[L1, L1 + δ]` collapses to `L1`). -/
noncomputable def psi (L1 δ : ℕ) (o : ℝ) : ℝ :=
  if o ≤ L1 then o else if o ≤ (L1 : ℝ) + δ then L1 else o - δ

theorem psi_dq {L1 δ d : ℕ} {t : ℝ} (ht : 0 ≤ t) (ht1 : t < 1) :
    psi L1 δ ((dq L1 δ d : ℕ) + t) = d + t := by
  unfold psi dq
  by_cases h : d < L1
  · rw [ite_eq_left h, ite_eq_left]
    have : (d : ℝ) + 1 ≤ L1 := by exact_mod_cast h
    linarith
  · rw [ite_eq_right h]
    push_cast
    have hL : (L1 : ℝ) ≤ d := by exact_mod_cast (not_lt.1 h)
    by_cases h1 : (d : ℝ) + δ + t ≤ L1
    · rw [ite_eq_left h1]
      have hδ : (0 : ℝ) ≤ δ := Nat.cast_nonneg _
      have : (d : ℝ) = L1 := by linarith
      rw [this]; linarith
    · rw [ite_eq_right h1]
      by_cases h2 : (d : ℝ) + δ + t ≤ L1 + δ
      · rw [ite_eq_left h2]
        have : (d : ℝ) = L1 ∧ t = 0 := ⟨by linarith, by linarith⟩
        rw [this.1, this.2]; ring
      · rw [ite_eq_right h2]; ring

theorem psi_mono {L1 δ : ℕ} {o o' : ℝ} (h : o ≤ o') : psi L1 δ o ≤ psi L1 δ o' := by
  have hδ : (0 : ℝ) ≤ δ := Nat.cast_nonneg _
  unfold psi
  split_ifs <;> linarith

/-- The gap of the walk of `M₂`. -/
def InGap (L1 δ : ℕ) (o : ℝ) : Prop := (L1 : ℝ) ≤ o ∧ o ≤ (L1 : ℝ) + δ

theorem psi_strict {L1 δ : ℕ} {o o' : ℝ} (h : o < o') (hg : ¬ InGap L1 δ o ∨ ¬ InGap L1 δ o') :
    psi L1 δ o < psi L1 δ o' := by
  have hδ : (0 : ℝ) ≤ δ := Nat.cast_nonneg _
  unfold psi
  rcases hg with hg | hg <;> (unfold InGap at hg; push Not at hg) <;> split_ifs <;>
    first
    | linarith
    | (by_contra hc; push Not at hc; have := hg (by linarith); linarith)

theorem btw_psi {L1 δ : ℕ} {a b o : ℝ} (ha : ¬ InGap L1 δ a) (hb : ¬ InGap L1 δ b)
    (h : Btw a b o) : Btw (psi L1 δ a) (psi L1 δ b) (psi L1 δ o) := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨psi_strict h1 (Or.inl ha), psi_strict h2 (Or.inr hb)⟩
  · exact Or.inr ⟨psi_strict h1 (Or.inl hb), psi_strict h2 (Or.inr ha)⟩

theorem btw_of_psi {L1 δ : ℕ} {a b o : ℝ} (h : Btw (psi L1 δ a) (psi L1 δ b) (psi L1 δ o)) :
    Btw a b o := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left
    constructor
    · by_contra hc; push Not at hc; linarith [psi_mono (L1 := L1) (δ := δ) hc]
    · by_contra hc; push Not at hc; linarith [psi_mono (L1 := L1) (δ := δ) hc]
  · right
    constructor
    · by_contra hc; push Not at hc; linarith [psi_mono (L1 := L1) (δ := δ) hc]
    · by_contra hc; push Not at hc; linarith [psi_mono (L1 := L1) (δ := δ) hc]

theorem not_inGap_dq {L1 δ d : ℕ} {t : ℝ} (ht : 0 < t) (ht1 : t < 1) :
    ¬ InGap L1 δ ((dq L1 δ d : ℕ) + t) := by
  unfold InGap dq
  rintro ⟨h1, h2⟩
  split_ifs at h1 h2 with h
  · have : (d : ℝ) + 1 ≤ L1 := by exact_mod_cast h
    linarith
  · push_cast at h1 h2
    have : (L1 : ℝ) ≤ d := by exact_mod_cast (not_lt.1 h)
    linarith

namespace Corr

variable {M M₂ : Model} {F S : Set (Set Point)} {g g' L1 L2 δ : ℕ}

/-- Decomposing a position of the walk of `M` by its offset from `g`. -/
theorem decomp (hC : Corr M M₂ F S g g' L1 L2 δ) {p : ℕ} (hp : p < M.W.n) {t : ℝ} (ht : 0 ≤ t)
    (ht1 : t < 1) :
    (g + dOf M.W.n g p) % M.W.n = p ∧ off M.W.n g (p + t) = dOf M.W.n g p + t :=
  ⟨add_dOf hC.hg hp, off_key' hC.hg hp ht ht1⟩

/-- Decomposing a position of the walk of `M₂` by its offset from `g'`. -/
theorem decomp₂ (hC : Corr M M₂ F S g g' L1 L2 δ) {p : ℕ} (hp : p < M₂.W.n) {t : ℝ} (ht : 0 ≤ t)
    (ht1 : t < 1) :
    (g' + dOf M₂.W.n g' p) % M₂.W.n = p ∧ off M₂.W.n g' (p + t) = dOf M₂.W.n g' p + t :=
  ⟨add_dOf hC.hg' hp, off_key' hC.hg' hp ht ht1⟩

/-- A second attachment of a transferred chord (through a point `q` of a chord `c` of `S`) never
lies between two positions of the stretch unless the corresponding attachment of `c` does. -/
theorem other_not_btw (hC : Corr M M₂ F S g g' L1 L2 δ) {d d' : ℕ} (hd : d < L1 + L2)
    (hd' : d' < L1 + L2) {t t' : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (ht' : t' ∈ Ioo (0 : ℝ) 1)
    {c : Set Point} (hc : c ∈ S) {pb : ℕ} {tb : ℝ} (hB : SideAttach M₂.W c pb tb)
    (hout : ¬ Btw ((dq L1 δ d : ℕ) + t) ((dq L1 δ d' : ℕ) + t') (off M₂.W.n g' (pb + tb)))
    {e : Set Point} (he : e ∈ F) (hec : e ⊆ c) {q : Point} (hqe : q ∈ e) (hqD : q ∉ M₂.D)
    (hqB : sidePt M₂.W pb tb ≠ q) {p₃ : ℕ} {t₃ : ℝ} (hA₃ : SideAttach M.W e p₃ t₃)
    (hne : sidePt M.W p₃ t₃ ≠ q) :
    ¬ Btw (d + t) (d' + t') (off M.W.n g (p₃ + t₃)) := by
  intro hb3
  have hn := hC.n_pos
  have hn₂ := hC.n₂_pos
  have hcS : c ∈ M₂.Adm := hC.hS hc
  have heF : e ∈ M.Adm := hC.hF he
  -- the offsets of the positions
  have hox0 : (0 : ℝ) < d + t := by have := ht.1; positivity
  have hox0' : (0 : ℝ) < d' + t' := by have := ht'.1; positivity
  have hoxL : (d : ℝ) + t < L1 + L2 := by
    have : (d : ℝ) + 1 ≤ L1 + L2 := by exact_mod_cast hd
    linarith [ht.2]
  have hoxL' : (d' : ℝ) + t' < L1 + L2 := by
    have : (d' : ℝ) + 1 ≤ L1 + L2 := by exact_mod_cast hd'
    linarith [ht'.2]
  obtain ⟨hp₃e, ho₃⟩ := hC.decomp hA₃.1 hA₃.2.1 hA₃.2.2.1
  set d₃ := dOf M.W.n g p₃ with hd₃def
  have ho₃b : 0 < (d₃ : ℝ) + t₃ ∧ (d₃ : ℝ) + t₃ < L1 + L2 := by
    rw [← ho₃]
    rcases hb3 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> constructor <;> linarith
  have hd₃ : d₃ < L1 + L2 := by
    have : (d₃ : ℝ) < L1 + L2 := by linarith [hA₃.2.1, ho₃b.2]
    exact_mod_cast this
  -- the ends of `c`
  obtain ⟨a₀, b₀, hab₀, -, hend⟩ := end_of_not_mem hC.hM₂ hcS
  have hyb : sidePt M₂.W pb tb ∈ c := hB.2.2.2.1
  have hybD : sidePt M₂.W pb tb ∉ M₂.D := hC.hM₂.trace _ hB.1 _ hB.2.1 hB.2.2.1.le
  -- the other end of `c` is the point of the attachment `(pb, tb)`
  have hother : ∀ y ∈ c, y ∉ M₂.D → y ≠ q → y = sidePt M₂.W pb tb := by
    intro y hy hyD hyq
    have h1 := hend q (hec hqe) hqD
    have h2 := hend y hy hyD
    have h3 := hend _ hyb hybD
    rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> rcases h3 with h3 | h3 <;>
      first | exact absurd rfl hyq | exact h3.symm | exact absurd h3 hqB
  by_cases hsplit : t₃ = 0 ∧ d₃ = L1
  · -- the second attachment is at the split vertex
    obtain ⟨ht₃, hd₃L⟩ := hsplit
    have hL2 : 0 < L2 := by
      have : (d₃ : ℝ) + t₃ < L1 + L2 := ho₃b.2
      rw [ht₃, hd₃L] at this
      have : (0 : ℝ) < L2 := by linarith
      exact_mod_cast this
    have hδ : 0 < δ := by
      rcases Nat.eq_zero_or_pos δ with h | h
      · exact absurd (hC.hδ h) (by omega)
      · exact h
    have hpt₃ : sidePt M.W p₃ t₃ = M₂.W.vtx ((g' + L1) % M₂.W.n) := by
      rw [ht₃, Chazelle.Chain.sidePt_zero, ← hp₃e, hd₃L]; exact hC.A1 L1 le_rfl
    have hy₃D : sidePt M.W p₃ t₃ ∉ M₂.D := by
      rw [hpt₃, ← Chazelle.Chain.sidePt_zero]
      exact hC.hM₂.trace _ (Nat.mod_lt _ hn₂) 0 le_rfl zero_le_one
    have hec' : e = c := eq_of_ends hC.hM hC.hM₂ heF hcS hec (Ne.symm hne) hqe hA₃.2.2.2.1 hqD hy₃D
    have hyb₃ : sidePt M₂.W pb tb = sidePt M.W p₃ t₃ :=
      (hother _ (hec hA₃.2.2.2.1) hy₃D hne).symm
    -- the positions lie on both sides of the gap
    have hL1pos : (0 : ℝ) < L1 := by rw [ht₃, hd₃L] at ho₃b; simpa using ho₃b.1
    have hx_side : ∀ {k : ℕ} {s : ℝ}, s ∈ Ioo (0 : ℝ) 1 → (k : ℝ) + s < L1 →
        ((dq L1 δ k : ℕ) : ℝ) + s < L1 := by
      intro k s hs h
      have hk : k < L1 := by
        have : (k : ℝ) < L1 := by linarith [hs.1]
        exact_mod_cast this
      unfold dq; rw [ite_eq_left hk]; exact h
    have hx_side' : ∀ {k : ℕ} {s : ℝ}, s ∈ Ioo (0 : ℝ) 1 → (L1 : ℝ) < k + s →
        (L1 : ℝ) + δ < ((dq L1 δ k : ℕ) : ℝ) + s := by
      intro k s hs h
      have hk : L1 ≤ k := by
        have : (L1 : ℝ) < k + 1 := by linarith [hs.2]
        have : L1 < k + 1 := by exact_mod_cast this
        omega
      unfold dq; rw [ite_eq_right (by omega)]; push_cast
      have : (L1 : ℝ) ≤ k := by exact_mod_cast hk
      linarith [hs.1]
    obtain ⟨hpbe, hob⟩ := hC.decomp₂ hB.1 hB.2.1 hB.2.2.1
    set db := dOf M₂.W.n g' pb with hdbdef
    have hδR : (0 : ℝ) < δ := by exact_mod_cast hδ
    -- the attachment `(pb, tb)` is outside the gap
    have hgap : off M₂.W.n g' (pb + tb) < L1 ∨ (L1 : ℝ) + δ < off M₂.W.n g' (pb + tb) := by
      rw [ho₃, ht₃, hd₃L, add_zero] at hb3
      rcases hb3 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have a1 := hx_side ht h1
        have a2 := hx_side' ht' h2
        by_contra hc'; push Not at hc'
        exact hout (Or.inl ⟨by linarith [hc'.1], by linarith [hc'.2]⟩)
      · have a1 := hx_side ht' h1
        have a2 := hx_side' ht h2
        by_contra hc'; push Not at hc'
        exact hout (Or.inr ⟨by linarith [hc'.1], by linarith [hc'.2]⟩)
    -- transfer `(pb, tb)` to the walk of `M` and compare with the split vertex
    have key : ∀ d₀ : ℕ, d₀ < L1 + L2 → (tb = 0 → d₀ ≠ 0 ∧ d₀ ≠ L1) →
        (g' + dq L1 δ d₀) % M₂.W.n = pb → d₀ = L1 ∧ tb = 0 := by
      intro d₀ hd₀ hsec hpb
      have hB' : SideAttach M₂.W c ((g' + dq L1 δ d₀) % M₂.W.n) tb := by rw [hpb]; exact hB
      obtain ⟨e'', he'', he''c, hpt'', hA''⟩ := hC.transfer hd₀ hB.2.1 hB.2.2.1 hsec hc hB'
      have he''e : e'' = e := hC.nest e'' he'' e he (by rw [hec']; exact he''c)
      rw [he''e] at hA''
      have hpteq : sidePt M.W ((g + d₀) % M.W.n) tb = sidePt M.W p₃ t₃ := by
        rw [hC.sidePt_eq hd₀, hpb, hyb₃]
      obtain ⟨h1, h2⟩ := WalkAx.attach_unique hC.hM heF hA'' hA₃ hpteq
      rw [← hp₃e, hd₃L] at h1
      exact ⟨add_mod_inj (by have := hC.hL; omega) (by have := hC.hL; omega) h1, by rw [h2, ht₃]⟩
    have hobn : (db : ℝ) + tb < M₂.W.n := by
      have : db + 1 ≤ M₂.W.n := dOf_lt hn₂ g' pb
      have : (db : ℝ) + 1 ≤ M₂.W.n := by exact_mod_cast this
      linarith [hB.2.2.1]
    rw [hob] at hgap
    rcases hgap with hlow | hhigh
    · have hdb : db < L1 := by
        have : (db : ℝ) < L1 := by linarith [hB.2.1]
        exact_mod_cast this
      by_cases h0 : db = 0 ∧ tb = 0
      · -- the base point is not the split vertex
        apply hC.noV ((g' + L1) % M₂.W.n) (Nat.mod_lt _ hn₂) 0 le_rfl zero_lt_one
        · rw [off_key hC.hg' (by have := hC.hL₂; omega) le_rfl zero_lt_one]; simpa using hL1pos
        · rw [off_key hC.hg' (by have := hC.hL₂; omega) le_rfl zero_lt_one]
          have : (0 : ℝ) < L2 := by exact_mod_cast hL2
          linarith
        · rw [Chazelle.Chain.sidePt_zero, ← hpt₃, ← hyb₃, ← hpbe, h0.1, h0.2, add_zero,
            Nat.mod_eq_of_lt hC.hg', Chazelle.Chain.sidePt_zero]
      · have hsec : tb = 0 → db ≠ 0 ∧ db ≠ L1 := fun htb =>
          ⟨fun hdb0 => h0 ⟨hdb0, htb⟩, by omega⟩
        have hdq : dq L1 δ db = db := by unfold dq; rw [ite_eq_left hdb]
        obtain ⟨h1, -⟩ := key db (by omega) hsec (by rw [hdq]; exact hpbe)
        omega
    · have hdb : L1 + δ ≤ db := by
        by_contra hlt; push Not at hlt
        have : (db : ℝ) + 1 ≤ L1 + δ := by exact_mod_cast hlt
        linarith [hB.2.2.1]
      have hdbn : db < L1 + δ + L2 := by
        have : (db : ℝ) < L1 + δ + L2 := by
          have := hC.hfull hδ
          have : ((L1 + δ + L2 : ℕ) : ℝ) = M₂.W.n := by exact_mod_cast this
          push_cast at this; linarith [hB.2.1]
        exact_mod_cast this
      have hsec : tb = 0 → db - δ ≠ 0 ∧ db - δ ≠ L1 := by
        intro htb
        rw [htb, add_zero] at hhigh
        have : L1 + δ < db := by exact_mod_cast hhigh
        constructor <;> omega
      have hdq : dq L1 δ (db - δ) = db := by unfold dq; rw [ite_eq_right (by omega)]; omega
      obtain ⟨h1, h2⟩ := key (db - δ) (by omega) hsec (by rw [hdq]; exact hpbe)
      rw [h2, add_zero] at hhigh
      have : (db : ℝ) = L1 + δ := by
        have : db = L1 + δ := by omega
        exact_mod_cast this
      linarith
  · -- the second attachment is at a regular position of the stretch
    have hsec₃ : t₃ = 0 → d₃ ≠ 0 ∧ d₃ ≠ L1 := by
      intro h0
      refine ⟨fun hz => ?_, fun hL => hsplit ⟨h0, hL⟩⟩
      have := ho₃b.1; rw [hz, h0] at this; simp at this
    have hA₃' : SideAttach M.W e ((g + d₃) % M.W.n) t₃ := by rw [hp₃e]; exact hA₃
    have hpt₃ : sidePt M.W p₃ t₃ = sidePt M₂.W ((g' + dq L1 δ d₃) % M₂.W.n) t₃ := by
      rw [← hp₃e]; exact hC.sidePt_eq hd₃ t₃
    have hy₃D : sidePt M.W p₃ t₃ ∉ M₂.D := by
      rw [hpt₃]; exact hC.hM₂.trace _ (Nat.mod_lt _ hn₂) _ hA₃.2.1 hA₃.2.2.1.le
    have hec' : e = c := eq_of_ends hC.hM hC.hM₂ heF hcS hec (Ne.symm hne) hqe hA₃.2.2.2.1 hqD hy₃D
    have hAc : SideAttach M₂.W c ((g' + dq L1 δ d₃) % M₂.W.n) t₃ := by
      rw [← hec']; exact (hC.attach_iff hd₃ hsec₃ e).1 hA₃'
    have hyb₃ : sidePt M₂.W pb tb = sidePt M₂.W ((g' + dq L1 δ d₃) % M₂.W.n) t₃ := by
      rw [← hpt₃]; exact (hother _ (hec hA₃.2.2.2.1) hy₃D hne).symm
    obtain ⟨h1, h2⟩ := WalkAx.attach_unique hC.hM₂ hcS hB hAc hyb₃
    apply hout
    have hob : off M₂.W.n g' (pb + tb) = ((dq L1 δ d₃ : ℕ) : ℝ) + t₃ := by
      rw [h1, h2]; exact hC.off_M₂ hd₃ hA₃.2.1 hA₃.2.2.1
    rw [hob]
    apply btw_of_psi (L1 := L1) (δ := δ)
    rw [psi_dq ht.1.le ht.2, psi_dq ht'.1.le ht'.2, psi_dq hA₃.2.1 hA₃.2.2.1, ← ho₃]
    exact hb3

end Corr

namespace Corr

variable {M M₂ : Model} {F S : Set (Set Point)} {g g' L1 L2 δ : ℕ}

/-- **Mirroring a separation**: if a chord of `S` has one attachment between the positions of
`M₂` corresponding to two positions of the stretch and the other not, a chord of `F` has one
attachment between the two positions of `M` and the other not. -/
theorem mirror (hC : Corr M M₂ F S g g' L1 L2 δ) {d d' : ℕ} (hd : d < L1 + L2)
    (hd' : d' < L1 + L2) {t t' : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (ht' : t' ∈ Ioo (0 : ℝ) 1)
    {c : Set Point} (hc : c ∈ S) {pa pb : ℕ} {ta tb : ℝ} (hA : SideAttach M₂.W c pa ta)
    (hB : SideAttach M₂.W c pb tb) (hAB : sidePt M₂.W pa ta ≠ sidePt M₂.W pb tb)
    (hin : Btw ((dq L1 δ d : ℕ) + t) ((dq L1 δ d' : ℕ) + t') (off M₂.W.n g' (pa + ta)))
    (hout : ¬ Btw ((dq L1 δ d : ℕ) + t) ((dq L1 δ d' : ℕ) + t') (off M₂.W.n g' (pb + tb))) :
    ∃ e ∈ F, ∃ (p₁ p₃ : ℕ) (t₁ t₃ : ℝ), SideAttach M.W e p₁ t₁ ∧ SideAttach M.W e p₃ t₃ ∧
      sidePt M.W p₁ t₁ ≠ sidePt M.W p₃ t₃ ∧ Btw (d + t) (d' + t') (off M.W.n g (p₁ + t₁)) ∧
      ¬ Btw (d + t) (d' + t') (off M.W.n g (p₃ + t₃)) := by
  have hn := hC.n_pos
  have hn₂ := hC.n₂_pos
  obtain ⟨hpae, hoa⟩ := hC.decomp₂ hA.1 hA.2.1 hA.2.2.1
  set da := dOf M₂.W.n g' pa with hdadef
  have hbx : ∀ {k : ℕ} {s : ℝ}, k < L1 + L2 → s ∈ Ioo (0 : ℝ) 1 →
      0 < ((dq L1 δ k : ℕ) : ℝ) + s ∧ ((dq L1 δ k : ℕ) : ℝ) + s < L1 + δ + L2 := by
    intro k s hk hs
    refine ⟨by have := hs.1; positivity, ?_⟩
    have : dq L1 δ k + 1 ≤ L1 + δ + L2 := by unfold dq; split_ifs <;> omega
    have : ((dq L1 δ k : ℕ) : ℝ) + 1 ≤ L1 + δ + L2 := by exact_mod_cast this
    linarith [hs.2]
  obtain ⟨hx1, hx2⟩ := hbx hd ht
  obtain ⟨hx1', hx2'⟩ := hbx hd' ht'
  have hoab : 0 < off M₂.W.n g' (pa + ta) ∧ off M₂.W.n g' (pa + ta) < L1 + δ + L2 := by
    rcases hin with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> constructor <;> linarith
  rw [hoa] at hoab hin
  have hbtw := btw_psi (not_inGap_dq ht.1 ht.2) (not_inGap_dq ht'.1 ht'.2) hin
  rw [psi_dq ht.1.le ht.2, psi_dq ht'.1.le ht'.2] at hbtw
  set q := sidePt M₂.W pa ta with hq
  have hqD : q ∉ M₂.D := hC.hM₂.trace _ hA.1 _ hA.2.1 hA.2.2.1.le
  -- the transferred case
  have trans_case : ∀ d₀ : ℕ, d₀ < L1 + L2 → (ta = 0 → d₀ ≠ 0 ∧ d₀ ≠ L1) →
      (g' + dq L1 δ d₀) % M₂.W.n = pa → (d₀ : ℝ) + ta = psi L1 δ (da + ta) →
      ∃ e ∈ F, ∃ (p₁ p₃ : ℕ) (t₁ t₃ : ℝ), SideAttach M.W e p₁ t₁ ∧ SideAttach M.W e p₃ t₃ ∧
        sidePt M.W p₁ t₁ ≠ sidePt M.W p₃ t₃ ∧ Btw (d + t) (d' + t') (off M.W.n g (p₁ + t₁)) ∧
        ¬ Btw (d + t) (d' + t') (off M.W.n g (p₃ + t₃)) := by
    intro d₀ hd₀ hsec hpa hpsi
    have hA' : SideAttach M₂.W c ((g' + dq L1 δ d₀) % M₂.W.n) ta := by rw [hpa]; exact hA
    obtain ⟨e, he, hec, hpte, hAe⟩ := hC.transfer hd₀ hA.2.1 hA.2.2.1 hsec hc hA'
    have hptq : sidePt M.W ((g + d₀) % M.W.n) ta = q := by rw [hC.sidePt_eq hd₀, hpa]
    obtain ⟨p₃, t₃, hA₃, hne₃⟩ := WalkAx.other_attach hC.hM (hC.hF he) hAe
    refine ⟨e, he, _, p₃, ta, t₃, hAe, hA₃, hne₃.symm, ?_, ?_⟩
    · rw [hC.off_M hd₀ hA.2.1 hA.2.2.1, hpsi]; exact hbtw
    · exact hC.other_not_btw hd hd' ht ht' hc hB hout he hec (by rw [← hptq]; exact hpte) hqD
        (Ne.symm hAB) hA₃ (by rw [← hptq]; exact hne₃)
  by_cases hA1 : da < L1
  · have hdq : dq L1 δ da = da := by unfold dq; rw [ite_eq_left hA1]
    refine trans_case da (by omega) (fun h0 => ⟨fun hz => ?_, by omega⟩) (by rw [hdq]; exact hpae)
      ?_
    · have := hoab.1; rw [h0, hz] at this; simp at this
    · have := psi_dq (L1 := L1) (δ := δ) (d := da) hA.2.1 hA.2.2.1
      rw [hdq] at this; exact this.symm
  by_cases hA3 : (L1 : ℝ) + δ < da + ta
  · have hda : L1 + δ ≤ da := by
      by_contra hlt; push Not at hlt
      have : (da : ℝ) + 1 ≤ L1 + δ := by exact_mod_cast hlt
      linarith [hA.2.2.1]
    have hdq : dq L1 δ (da - δ) = da := by unfold dq; rw [ite_eq_right (by omega)]; omega
    have hdan : da < L1 + δ + L2 := by
      have : (da : ℝ) < L1 + δ + L2 := by linarith [hA.2.1, hoab.2]
      exact_mod_cast this
    refine trans_case (da - δ) (by omega) (fun h0 => ?_) (by rw [hdq]; exact hpae) ?_
    · rw [h0, add_zero] at hA3
      have : L1 + δ < da := by exact_mod_cast hA3
      constructor <;> omega
    · have := psi_dq (L1 := L1) (δ := δ) (d := da - δ) hA.2.1 hA.2.2.1
      rw [hdq] at this; exact this.symm
  -- the gap: the chord at the split vertex
  push Not at hA1 hA3
  have hgap : InGap L1 δ ((da : ℝ) + ta) := by
    refine ⟨?_, hA3⟩
    have : (L1 : ℝ) ≤ da := by exact_mod_cast hA1
    linarith [hA.2.1]
  have hδ : 0 < δ := by
    rcases Nat.eq_zero_or_pos δ with h | h
    · have hL2 := hC.hδ h
      rw [h, hL2] at hoab
      push_cast at hoab
      have : (L1 : ℝ) ≤ da := by exact_mod_cast hA1
      linarith [hA.2.1, hoab.2]
    · exact h
  have hpsi : psi L1 δ ((da : ℝ) + ta) = L1 := by
    unfold psi
    by_cases h1 : (da : ℝ) + ta ≤ L1
    · rw [ite_eq_left h1]; linarith [hgap.1]
    · rw [ite_eq_right h1, ite_eq_left hgap.2]
  rw [hpsi] at hbtw
  obtain ⟨e, he, hAe, hother⟩ := hC.box hδ
  obtain ⟨p₃, t₃, hA₃, hne₃⟩ := WalkAx.other_attach hC.hM (hC.hF he) hAe
  have hL2 : 0 < L2 := by
    rcases Nat.eq_zero_or_pos L2 with h | h
    · exfalso
      rw [h] at hd; rw [h] at hd'
      rcases hbtw with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have : (d' : ℝ) + 1 ≤ L1 := by exact_mod_cast (show d' + 1 ≤ L1 by omega)
        linarith [ht'.2]
      · have : (d : ℝ) + 1 ≤ L1 := by exact_mod_cast (show d + 1 ≤ L1 by omega)
        linarith [ht.2]
    · exact h
  refine ⟨e, he, _, p₃, 0, t₃, hAe, hA₃, hne₃.symm, ?_, ?_⟩
  · rw [off_key hC.hg (by have := hC.hL; omega) le_rfl zero_lt_one]
    simpa using hbtw
  · intro hb3
    apply hother p₃ t₃ hA₃ hne₃
    have b1 : (0 : ℝ) < d + t := by have := ht.1; positivity
    have b2 : (0 : ℝ) < d' + t' := by have := ht'.1; positivity
    have b3 : (d : ℝ) + t < L1 + L2 := by
      have : (d : ℝ) + 1 ≤ L1 + L2 := by exact_mod_cast hd
      linarith [ht.2]
    have b4 : (d' : ℝ) + t' < L1 + L2 := by
      have : (d' : ℝ) + 1 ≤ L1 + L2 := by exact_mod_cast hd'
      linarith [ht'.2]
    rcases hb3 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> constructor <;> linarith

end Corr

namespace Corr

variable {M M₂ : Model} {F S : Set (Set Point)} {g g' L1 L2 δ : ℕ}

/-- Keys of walk positions lie in `[0, n)`. -/
theorem key_mem {W : Polygon} {p : ℕ} (hp : p < W.n) {t : ℝ} (ht : 0 ≤ t) (ht1 : t < 1) :
    0 ≤ (p : ℝ) + t ∧ (p : ℝ) + t < W.n := by
  have : (p : ℝ) + 1 ≤ W.n := by exact_mod_cast hp
  exact ⟨by positivity, by linarith⟩

/-- **Lemma (K), generic form.**  Two positions of the stretch of `M` (inside walk edges, not
cuts of `F`) facing the same region of `F` correspond to positions of `M₂` facing the same region
of `S`. -/
theorem label_gen (hC : Corr M M₂ F S g g' L1 L2 δ) {d d' : ℕ} (hd : d < L1 + L2)
    (hd' : d' < L1 + L2) {t t' : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (ht' : t' ∈ Ioo (0 : ℝ) 1)
    (hcut : ¬ M.IsCut F (((g + d) % M.W.n : ℕ) + t))
    (hcut' : ¬ M.IsCut F (((g + d') % M.W.n : ℕ) + t')) {U : Set Point}
    (hU : U ∈ M.regions F) (hf : M.Faces ((g + d) % M.W.n) t U)
    (hf' : M.Faces ((g + d') % M.W.n) t' U) {V V' : Set Point} (hV : V ∈ M₂.regions S)
    (hV' : V' ∈ M₂.regions S) (hfV : M₂.Faces ((g' + dq L1 δ d) % M₂.W.n) t V)
    (hfV' : M₂.Faces ((g' + dq L1 δ d') % M₂.W.n) t' V') : V = V' := by
  have hn := hC.n_pos
  have hn₂ := hC.n₂_pos
  -- the corresponding positions are not cuts
  have hcut₂ : ∀ {k : ℕ} {s : ℝ}, k < L1 + L2 → s ∈ Ioo (0 : ℝ) 1 →
      ¬ M.IsCut F (((g + k) % M.W.n : ℕ) + s) →
      ¬ M₂.IsCut S (((g' + dq L1 δ k) % M₂.W.n : ℕ) + s) := by
    rintro k s hk hs hcutk ⟨c, hc, p, t₀, hA, hkey⟩
    obtain ⟨hp, ht0⟩ := Chazelle.Chain.sideKey_inj hs.1.le hs.2 hA.2.1 hA.2.2.1 hkey
    rw [← hp, ← ht0] at hA
    obtain ⟨e, he, -, -, hAe⟩ := hC.transfer hk hs.1.le hs.2 (fun h => absurd h hs.1.ne') hc hA
    exact hcutk ⟨e, he, _, s, hAe, rfl⟩
  have hc₂ := hcut₂ hd ht hcut
  have hc₂' := hcut₂ hd' ht' hcut'
  refine (hC.hM₂.eq_iff_not_separates hC.hS hC.hSfin hV hV' (Nat.mod_lt _ hn₂)
    (Nat.mod_lt _ hn₂) ht ht' hc₂ hc₂' hfV hfV').2 ?_
  rintro c hc ⟨pa, pb, ta, tb, hA, hB, hAB, hiff⟩
  set kx : ℝ := (((g' + dq L1 δ d) % M₂.W.n : ℕ) : ℝ) + t with hkx
  set kx' : ℝ := (((g' + dq L1 δ d') % M₂.W.n : ℕ) : ℝ) + t' with hkx'
  have hxx : kx ≠ kx' := by
    intro h; rw [h] at hiff; exact iff_not_self hiff
  have hxa : ∀ {p : ℕ} {s : ℝ}, SideAttach M₂.W c p s → kx ≠ p + s ∧ kx' ≠ p + s := by
    intro p s hP
    exact ⟨fun h => hc₂ ⟨c, hc, p, s, hP, h⟩, fun h => hc₂' ⟨c, hc, p, s, hP, h⟩⟩
  have hab := WalkAx.key_ne_of_pt_ne (M := M₂) hA hB hAB
  obtain ⟨k0, k1⟩ := key_mem (Nat.mod_lt (g' + dq L1 δ d) hn₂) ht.1.le ht.2
  obtain ⟨k0', k1'⟩ := key_mem (Nat.mod_lt (g' + dq L1 δ d') hn₂) ht'.1.le ht'.2
  obtain ⟨ka0, ka1⟩ := key_mem hA.1 hA.2.1 hA.2.2.1
  obtain ⟨kb0, kb1⟩ := key_mem hB.1 hB.2.1 hB.2.2.1
  have hg'0 : (0 : ℝ) ≤ g' := Nat.cast_nonneg _
  have hg'n : (g' : ℝ) < M₂.W.n := by exact_mod_cast hC.hg'
  have hsep := (sep_iff_btw hg'0 hg'n ka0 ka1 kb0 kb1 k0 k1 k0' k1' hab hxx (hxa hA).1 (hxa hB).1
    (hxa hA).2 (hxa hB).2).1 hiff
  rw [show off M₂.W.n g' kx = ((dq L1 δ d : ℕ) : ℝ) + t from hC.off_M₂ hd ht.1.le ht.2,
    show off M₂.W.n g' kx' = ((dq L1 δ d' : ℕ) : ℝ) + t' from hC.off_M₂ hd' ht'.1.le ht'.2]
    at hsep
  -- a chord of `F` separates the two positions of `M`
  have hsepM : ∃ e ∈ F, M.Separates e (((g + d) % M.W.n : ℕ) + t)
      (((g + d') % M.W.n : ℕ) + t') := by
    obtain ⟨e, he, p₁, p₃, t₁, t₃, hA₁, hA₃, hne, hb1, hb3⟩ :
        ∃ e ∈ F, ∃ (p₁ p₃ : ℕ) (t₁ t₃ : ℝ), SideAttach M.W e p₁ t₁ ∧ SideAttach M.W e p₃ t₃ ∧
          sidePt M.W p₁ t₁ ≠ sidePt M.W p₃ t₃ ∧ Btw (d + t) (d' + t') (off M.W.n g (p₁ + t₁)) ∧
          ¬ Btw (d + t) (d' + t') (off M.W.n g (p₃ + t₃)) := by
      by_cases h : Btw (((dq L1 δ d : ℕ) : ℝ) + t) (((dq L1 δ d' : ℕ) : ℝ) + t')
          (off M₂.W.n g' (pa + ta))
      · exact hC.mirror hd hd' ht ht' hc hA hB hAB h (hsep.1 h)
      · have h' := by_contra fun hn' => h (hsep.2 hn')
        exact hC.mirror hd hd' ht ht' hc hB hA (Ne.symm hAB) h' h
    refine ⟨e, he, p₁, p₃, t₁, t₃, hA₁, hA₃, hne, ?_⟩
    have hk13 := WalkAx.key_ne_of_pt_ne (M := M) hA₁ hA₃ hne
    obtain ⟨y0, y1⟩ := key_mem (Nat.mod_lt (g + d) hn) ht.1.le ht.2
    obtain ⟨y0', y1'⟩ := key_mem (Nat.mod_lt (g + d') hn) ht'.1.le ht'.2
    obtain ⟨a0, a1⟩ := key_mem hA₁.1 hA₁.2.1 hA₁.2.2.1
    obtain ⟨b0, b1⟩ := key_mem hA₃.1 hA₃.2.1 hA₃.2.2.1
    have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg _
    have hgn : (g : ℝ) < M.W.n := by exact_mod_cast hC.hg
    have hyy : (((g + d) % M.W.n : ℕ) : ℝ) + t ≠ (((g + d') % M.W.n : ℕ) : ℝ) + t' := by
      intro h
      have h2 := congrArg (off M.W.n g) h
      rw [hC.off_M hd ht.1.le ht.2, hC.off_M hd' ht'.1.le ht'.2] at h2
      obtain ⟨e1, e2⟩ := Chazelle.Chain.sideKey_inj ht.1.le ht.2 ht'.1.le ht'.2 h2
      apply hxx
      rw [hkx, hkx', e1, e2]
    have hya : ∀ {p : ℕ} {s : ℝ}, SideAttach M.W e p s →
        (((g + d) % M.W.n : ℕ) : ℝ) + t ≠ p + s ∧ (((g + d') % M.W.n : ℕ) : ℝ) + t' ≠ p + s :=
      fun hP => ⟨fun h => hcut ⟨e, he, _, _, hP, h⟩, fun h => hcut' ⟨e, he, _, _, hP, h⟩⟩
    refine (sep_iff_btw hg0 hgn a0 a1 b0 b1 y0 y1 y0' y1' hk13 hyy (hya hA₁).1 (hya hA₃).1
      (hya hA₁).2 (hya hA₃).2).2 ?_
    rw [hC.off_M hd ht.1.le ht.2, hC.off_M hd' ht'.1.le ht'.2]
    exact ⟨fun _ => hb3, fun _ => hb1⟩
  obtain ⟨e, he, hs⟩ := hsepM
  exact (hC.hM.eq_iff_not_separates hC.hF hC.hfin hU hU (Nat.mod_lt _ hn) (Nat.mod_lt _ hn) ht ht'
    hcut hcut' hf hf').1 rfl e he hs

end Corr

end Sweep

end

end Chazelle.Core
