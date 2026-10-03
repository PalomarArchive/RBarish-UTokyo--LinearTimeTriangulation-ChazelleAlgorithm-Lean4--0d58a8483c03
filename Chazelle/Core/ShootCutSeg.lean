module

public import Chazelle.Core.ShootCutTile
public import Chazelle.Core.SweepHit

/-!
# WP-G, part 5: first hits on walk edges

The ray-shooter answers kind-0 pieces edge by edge.

* `wset_edge`: an unwrapped key range inside one walk edge `p` is the sub-segment of that edge
  between the two parameters;
* `wset_edges`: an unwrapped key range from `p + s₀` to `q + s₁` (`p < q`) is the union of the
  sub-segment of edge `p` from `s₀`, the whole edges `p + 1, …, q - 1` and the sub-segment of
  edge `q` up to `s₁` (edges taken modulo `n`);
* `firstHit_of_single`: a set meeting the ray (at positive parameters) exactly at `t*`;
* `seg_single`: a non-horizontal segment meets the horizontal line through `z` in at most one
  point, the point at the height of `z`;
* `hseg_firstHit`, `hseg_noHit`: a horizontal segment on the line of the ray.
-/

namespace Chazelle.Core

@[expose] public section

open Set
open Chazelle.Chain (sideInArc)
open Chazelle.Geometry (lerp lerp_fst lerp_snd)
open Chazelle.Visibility (rayPt rayPt_fst rayPt_snd)

namespace ShootCut

/-! ## Sub-segments of a walk edge -/

/-- The points of the walk edge `p` with parameters in `[s₀, s₁]`. -/
def subSeg (M : Model) (p : ℕ) (s₀ s₁ : ℝ) : Set Point :=
  {x | ∃ s, s₀ ≤ s ∧ s ≤ s₁ ∧ x = lerp (M.wa p) (M.wb p) s}

theorem wa_succ (M : Model) {p : ℕ} (hp : p + 1 < M.W.n) : M.wa (p + 1) = M.wb p := by
  unfold Model.wa Model.wb; rw [Nat.mod_eq_of_lt hp]

theorem lerp_zero' (a b : Point) : lerp a b 0 = a := by simp [lerp]
theorem lerp_one' (a b : Point) : lerp a b 1 = b := by
  ext <;> simp [lerp]

/-- **An unwrapped key range inside one walk edge.** -/
theorem wset_edge (M : Model) {p : ℕ} (hp : p < M.W.n) {s₀ s₁ : ℝ} (h0 : 0 ≤ s₀) (h01 : s₀ ≤ s₁)
    (h1 : s₁ ≤ 1) (i : ℤ) :
    wset M (p + s₀ + i * M.W.n) (p + s₁ + i * M.W.n) = subSeg M p s₀ s₁ := by
  rw [wset_shift]
  have hn' : 0 < M.W.n := by omega
  have hn : (0 : ℝ) < M.W.n := by exact_mod_cast hn'
  have hpn : (p : ℝ) + 1 ≤ M.W.n := by exact_mod_cast hp
  ext x
  constructor
  · rintro ⟨p', t, hp', ht0, ht1, ⟨X, hX1, hX2, j, hj⟩, rfl⟩
    have hp'n : (p' : ℝ) + 1 ≤ M.W.n := by exact_mod_cast hp'
    have hy0 : 0 ≤ (p' : ℝ) + t := by positivity
    rcases int_range hn hy0 (by linarith) (by linarith [(Nat.cast_nonneg p : (0:ℝ) ≤ p)]) (by linarith) hj with rfl | rfl | rfl
    · -- `j = -1`: `X = n`, so `p = n - 1`, `s₁ = 1`, and the position is the vertex `0`
      push_cast at hj
      have hX : X = M.W.n := by linarith
      have hpp : (p : ℝ) = M.W.n - 1 := by linarith
      have hs1 : s₁ = 1 := by linarith
      have hp'0 : (p' : ℝ) = 0 ∧ t = 0 := by constructor <;> linarith
      have hp'0' : p' = 0 := by exact_mod_cast hp'0.1
      have hpn1 : p = M.W.n - 1 := by
        have : ((p + 1 : ℕ) : ℝ) = M.W.n := by push_cast; linarith
        have := (Nat.cast_inj (R := ℝ)).1 this; omega
      refine ⟨1, by linarith, by linarith, ?_⟩
      rw [hp'0', hp'0.2, lerp_zero', lerp_one', hpn1, wb_last M hn']
    · simp only [Int.cast_zero, zero_mul, add_zero] at hj
      -- `p' + t ∈ [p, p + 1]`
      have hlo : (p : ℝ) ≤ p' + t := by linarith
      have hhi : (p' : ℝ) + t ≤ p + 1 := by linarith
      have hp'1 : p' ≤ p + 1 := by
        have : (p' : ℝ) ≤ p + 1 := by linarith
        exact_mod_cast this
      have hp'2 : p ≤ p' + 1 := by
        have : (p : ℝ) ≤ p' + 1 := by linarith
        exact_mod_cast this
      rcases (show p' = p ∨ p' = p + 1 ∨ p' + 1 = p by omega) with rfl | rfl | h
      · exact ⟨t, by linarith, by linarith, rfl⟩
      · push_cast at hhi
        have ht : t = 0 := by linarith
        refine ⟨1, by linarith, by push_cast at hj; linarith, ?_⟩
        rw [ht, lerp_zero', lerp_one', wa_succ M hp']
      · have hpR : (p : ℝ) = p' + 1 := by exact_mod_cast h.symm
        have ht : t = 1 := by linarith
        refine ⟨0, by linarith, by linarith, ?_⟩
        rw [ht, lerp_zero', lerp_one', ← h, wa_succ M (by omega)]
    · -- `j = 1`: `X = 0`, so `p = 0`, `s₀ = 0`, and the position is the end of the last edge
      push_cast at hj
      have hX : X = 0 := by linarith
      have hp0 : (p : ℝ) = 0 := by linarith [(Nat.cast_nonneg p : (0 : ℝ) ≤ p)]
      have hp0' : p = 0 := by exact_mod_cast hp0
      have hs0 : s₀ = 0 := by linarith
      have ht : t = 1 := by
        by_contra hne
        have := lt_of_le_of_ne ht1 hne
        linarith
      have hp'n1 : p' = M.W.n - 1 := by
        have : ((p' + 1 : ℕ) : ℝ) = M.W.n := by push_cast; linarith
        have := (Nat.cast_inj (R := ℝ)).1 this; omega
      refine ⟨0, by linarith, by linarith, ?_⟩
      rw [ht, lerp_zero', lerp_one', hp'n1, wb_last M hn', hp0']
  · rintro ⟨s, hs0, hs1, rfl⟩
    exact ⟨p, s, hp, by linarith, by linarith, ⟨p + s, by linarith, by linarith, 0, by simp⟩, rfl⟩

/-! ## First hits on simple sets -/

/-- **A set meeting the ray exactly once** (at positive parameters). -/
theorem firstHit_of_single {S : Set Point} {z : Point} {σ t₀ : ℝ}
    (h : ∀ t, 0 < t → (rayPt z σ t ∈ S ↔ t = t₀)) (ht : 0 < t₀) : FirstHit S z σ t₀ :=
  ⟨ht, (h t₀ ht).2 rfl, fun t' h1 h2 hS => by have := (h t' h1).1 hS; linarith⟩

theorem noHit_of_single {S : Set Point} {z : Point} {σ t₀ : ℝ}
    (h : ∀ t, 0 < t → (rayPt z σ t ∈ S ↔ t = t₀)) (ht : t₀ ≤ 0) : NoHit S z σ :=
  fun t h1 hS => by have := (h t h1).1 hS; linarith

theorem noHit_of_height {S : Set Point} {z : Point} {σ : ℝ} (h : ∀ x ∈ S, x.2 ≠ z.2) :
    NoHit S z σ := fun _ _ hS => h _ hS rfl

/-- The parameter of the point at height `y` of the segment `[u, v]`. -/
noncomputable def hpar (u v : Point) (y : ℝ) : ℝ := (y - u.2) / (v.2 - u.2)

theorem hpar_snd {u v : Point} (huv : u.2 ≠ v.2) (y : ℝ) : (lerp u v (hpar u v y)).2 = y := by
  unfold hpar
  simp only [lerp_snd]
  have : v.2 - u.2 ≠ 0 := sub_ne_zero.2 (Ne.symm huv)
  field_simp
  ring

theorem hpar_unique {u v : Point} (huv : u.2 ≠ v.2) {s y : ℝ} (h : (lerp u v s).2 = y) :
    s = hpar u v y := by
  unfold hpar
  simp only [lerp_snd] at h
  have : v.2 - u.2 ≠ 0 := sub_ne_zero.2 (Ne.symm huv)
  rw [eq_div_iff this]
  linarith

/-- **A sub-segment of a non-horizontal edge**: the ray meets it (at positive parameters) at most
at its point at the height of `z`, and exactly there if that point is in the range. -/
theorem subSeg_single (M : Model) (p : ℕ) {s₀ s₁ : ℝ} (hnh : (M.wa p).2 ≠ (M.wb p).2)
    (z : Point) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hin : s₀ ≤ hpar (M.wa p) (M.wb p) z.2 ∧ hpar (M.wa p) (M.wb p) z.2 ≤ s₁) :
    ∀ t, 0 < t → (rayPt z σ t ∈ subSeg M p s₀ s₁ ↔
      t = σ * ((lerp (M.wa p) (M.wb p) (hpar (M.wa p) (M.wb p) z.2)).1 - z.1)) := by
  intro t _
  set X := lerp (M.wa p) (M.wb p) (hpar (M.wa p) (M.wb p) z.2) with hX
  have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  constructor
  · rintro ⟨s, hs0, hs1, he⟩
    have hy : (lerp (M.wa p) (M.wb p) s).2 = z.2 := by rw [← he]; rfl
    have := hpar_unique hnh hy
    rw [← this] at hX
    have hx : (rayPt z σ t).1 = X.1 := by rw [he, hX]
    simp only [rayPt_fst] at hx
    have : σ * (σ * t) = σ * (X.1 - z.1) := by rw [← hx]; ring
    rw [← mul_assoc, hσ2, one_mul] at this
    exact this
  · intro ht
    refine ⟨hpar (M.wa p) (M.wb p) z.2, hin.1, hin.2, ?_⟩
    rw [← hX]
    ext
    · simp only [rayPt_fst]; rw [ht, ← mul_assoc, hσ2, one_mul]; ring
    · simp only [rayPt_snd]; rw [hX, hpar_snd hnh]

/-- **A sub-segment missing the height of `z`.** -/
theorem subSeg_noHit (M : Model) (p : ℕ) {s₀ s₁ : ℝ} (hnh : (M.wa p).2 ≠ (M.wb p).2)
    (z : Point) (σ : ℝ)
    (hout : ¬ (s₀ ≤ hpar (M.wa p) (M.wb p) z.2 ∧ hpar (M.wa p) (M.wb p) z.2 ≤ s₁)) :
    NoHit (subSeg M p s₀ s₁) z σ := by
  intro t _ ⟨s, hs0, hs1, he⟩
  have hy : (lerp (M.wa p) (M.wb p) s).2 = z.2 := by rw [← he]; rfl
  have := hpar_unique hnh hy
  exact hout ⟨this ▸ hs0, this ▸ hs1⟩

/-! ## Horizontal segments on the line of the ray -/

/-- The abscissae of the points of a horizontal sub-segment. -/
theorem subSeg_horiz_mem (M : Model) (p : ℕ) {s₀ s₁ : ℝ} (hs : s₀ ≤ s₁)
    (hh : (M.wa p).2 = (M.wb p).2) (x : Point) :
    x ∈ subSeg M p s₀ s₁ ↔ x.2 = (M.wa p).2 ∧
      min ((lerp (M.wa p) (M.wb p) s₀).1) ((lerp (M.wa p) (M.wb p) s₁).1) ≤ x.1 ∧
      x.1 ≤ max ((lerp (M.wa p) (M.wb p) s₀).1) ((lerp (M.wa p) (M.wb p) s₁).1) := by
  set a := M.wa p
  set b := M.wb p
  constructor
  · rintro ⟨s, h0, h1, rfl⟩
    simp only [lerp_fst, lerp_snd]
    refine ⟨by rw [hh]; ring, ?_, ?_⟩
    · rcases le_total a.1 b.1 with hab | hab
      · exact (min_le_left _ _).trans (by nlinarith)
      · exact (min_le_right _ _).trans (by nlinarith)
    · rcases le_total a.1 b.1 with hab | hab
      · exact le_trans (by nlinarith) (le_max_right _ _)
      · exact le_trans (by nlinarith) (le_max_left _ _)
  · rintro ⟨hy, hlo, hhi⟩
    simp only [lerp_fst] at hlo hhi
    by_cases hab : a.1 = b.1
    · refine ⟨s₀, le_rfl, hs, ?_⟩
      ext
      · simp only [lerp_fst]; rw [hab] at hlo hhi ⊢; simp at hlo hhi ⊢; linarith
      · simp only [lerp_snd]; rw [hy, ← hh]; ring
    · have hd : b.1 - a.1 ≠ 0 := sub_ne_zero.2 (Ne.symm hab)
      refine ⟨(x.1 - a.1) / (b.1 - a.1), ?_, ?_, ?_⟩
      · rcases lt_or_gt_of_ne hab with h | h
        · have hd' : 0 < b.1 - a.1 := by linarith
          rw [le_div_iff₀ hd']
          have := min_le_iff.1 hlo
          rcases this with h' | h' <;> nlinarith
        · have hd' : b.1 - a.1 < 0 := by linarith
          rw [le_div_iff_of_neg hd']
          have := le_max_iff.1 hhi
          rcases this with h' | h' <;> nlinarith
      · rcases lt_or_gt_of_ne hab with h | h
        · have hd' : 0 < b.1 - a.1 := by linarith
          rw [div_le_iff₀ hd']
          have := le_max_iff.1 hhi
          rcases this with h' | h' <;> nlinarith
        · have hd' : b.1 - a.1 < 0 := by linarith
          rw [div_le_iff_of_neg hd']
          have := min_le_iff.1 hlo
          rcases this with h' | h' <;> nlinarith
      · ext
        · simp only [lerp_fst]; field_simp; ring
        · simp only [lerp_snd]; rw [hy, ← hh]; ring

end ShootCut

end

end Chazelle.Core
