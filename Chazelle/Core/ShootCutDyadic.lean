module

public import Mathlib.Data.Nat.Log
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

/-!
# WP-G, part 7: the dyadic cover of an interval, in two sweeps

The arc-cutter covers an interval `[x, y)` of edge indices of `Q` by aligned blocks
`[q 2^g, (q + 1) 2^g)` (the grade chains of the up phase), in `O(log (y - x))` steps, without
division: it keeps `q = x / 2^g` up to date (`q + 1` after a block, `q / 2` when `g` grows (a
table lookup), `2 q` when `g` shrinks).

* Upward (`upA`, then `upB`): blocks in increasing order (`Tiles x bs y`).
* Downward (`dnA`, then `dnB`): blocks in decreasing order from `y` (`TilesDn y bs x`), for the
  stretches where the walk descends through the vertices of `Q`.

Each block has `2^g ≤ y - x` (`upCover_blocks`, `dnCover_blocks`), and there are at most
`2 (log₂ (y - x) + 1)` of them.
-/

namespace Chazelle.Core

@[expose] public section

namespace ShootCut

/-- The blocks `bs` tile `[x, y)` in increasing order. -/
def Tiles : ℕ → List (ℕ × ℕ) → ℕ → Prop
  | x, [], y => x = y
  | x, b :: bs, y => b.2 * 2 ^ b.1 = x ∧ Tiles ((b.2 + 1) * 2 ^ b.1) bs y

/-- The blocks `bs` tile `[x, y)` in decreasing order (from `y`). -/
def TilesDn : ℕ → List (ℕ × ℕ) → ℕ → Prop
  | y, [], x => y = x
  | y, b :: bs, x => (b.2 + 1) * 2 ^ b.1 = y ∧ TilesDn (b.2 * 2 ^ b.1) bs x

theorem Tiles.append {x y z : ℕ} : ∀ {bs cs : List (ℕ × ℕ)}, Tiles x bs y → Tiles y cs z →
    Tiles x (bs ++ cs) z
  | [], _, h1, h2 => by simp only [Tiles] at h1; subst h1; simpa using h2
  | b :: bs, cs, h1, h2 => ⟨h1.1, Tiles.append h1.2 h2⟩

theorem TilesDn.append {x y z : ℕ} : ∀ {bs cs : List (ℕ × ℕ)}, TilesDn x bs y → TilesDn y cs z →
    TilesDn x (bs ++ cs) z
  | [], _, h1, h2 => by simp only [TilesDn] at h1; subst h1; simpa using h2
  | b :: bs, cs, h1, h2 => ⟨h1.1, TilesDn.append h1.2 h2⟩

/-! ## Upward -/

/-- The ascending sweep: while `x + 2^g ≤ y`, take the block at `x` if `x / 2^g` is odd, then
double the block size. Returns the blocks and the final `x`, `g`, `q`. -/
def upA (y : ℕ) (x g q : ℕ) : List (ℕ × ℕ) × ℕ × ℕ × ℕ :=
  if h : x + 2 ^ g ≤ y then
    if q % 2 = 1 then
      let r := upA y (x + 2 ^ g) (g + 1) ((q + 1) / 2)
      ((g, q) :: r.1, r.2)
    else upA y x (g + 1) (q / 2)
  else ([], x, g, q)
termination_by y + 1 - 2 ^ g
decreasing_by
  all_goals
    have : 2 ^ g < 2 ^ (g + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
    omega

/-- The descending sweep: halve the block size; take the block at `x` if it fits. -/
def upB (y : ℕ) : ℕ → ℕ → ℕ → List (ℕ × ℕ)
  | _, 0, _ => []
  | x, g + 1, q =>
    if x + 2 ^ g ≤ y then (g, 2 * q) :: upB y (x + 2 ^ g) g (2 * q + 1)
    else upB y x g (2 * q)

theorem pow_succ' (g : ℕ) : 2 ^ (g + 1) = 2 * 2 ^ g := by rw [pow_succ]; ring

/-- **The ascending sweep.** -/
theorem upA_spec (y : ℕ) : ∀ (x g q : ℕ), x = q * 2 ^ g → x ≤ y →
    let r := upA y x g q
    Tiles x r.1 r.2.1 ∧ r.2.1 = r.2.2.2 * 2 ^ r.2.2.1 ∧ x ≤ r.2.1 ∧ r.2.1 ≤ y ∧
      y < r.2.1 + 2 ^ r.2.2.1 ∧
      g ≤ r.2.2.1 ∧ (∀ b ∈ r.1, g ≤ b.1 ∧ b.1 < r.2.2.1 ∧ 2 ^ b.1 ≤ y - x) ∧
      r.1.length ≤ r.2.2.1 - g ∧ (r.2.2.1 = g ∨ 2 ^ (r.2.2.1 - 1) ≤ y - x) := by
  intro x g q
  induction x, g, q using upA.induct y with
  | case1 x g q h hq ih =>
    intro hx hxy
    have p0 := Nat.two_pow_pos g
    rw [upA, dite_eq_left h, ite_eq_left hq]
    dsimp only
    have hq2 : x + 2 ^ g = (q + 1) / 2 * 2 ^ (g + 1) := by
      have : (q + 1) / 2 * 2 = q + 1 := by omega
      rw [pow_succ', hx]
      nlinarith [this]
    obtain ⟨t, e1, e0, e2, e3, e4, e5, e6, e7⟩ := ih hq2 h
    have p1 := Nat.two_pow_pos (upA y (x + 2 ^ g) (g + 1) ((q + 1) / 2)).2.2.1
    have c1 : q * 2 ^ g = x := hx.symm
    have c2 : Tiles ((q + 1) * 2 ^ g) (upA y (x + 2 ^ g) (g + 1) ((q + 1) / 2)).1
        (upA y (x + 2 ^ g) (g + 1) ((q + 1) / 2)).2.1 := by
      rw [Nat.add_mul, one_mul, c1]; exact t
    clear hx hq2 t
    refine ⟨⟨c1, c2⟩, e1, by omega, e2, e3, by omega, ?_, ?_, ?_⟩
    · intro b hb
      rcases List.mem_cons.1 hb with rfl | hb
      · exact ⟨le_rfl, by omega, by simp; omega⟩
      · have hb5 := e5 b hb; have := Nat.two_pow_pos b.1; exact ⟨by omega, hb5.2.1, by omega⟩
    · simp only [List.length_cons]; omega
    · right
      rcases e7 with e7 | e7
      · rw [e7]; simp; omega
      · omega
  | case2 x g q h hq ih =>
    intro hx hxy
    have p0 := Nat.two_pow_pos g
    rw [upA, dite_eq_left h, ite_eq_right hq]
    have hq2 : x = q / 2 * 2 ^ (g + 1) := by
      have : q / 2 * 2 = q := by omega
      rw [pow_succ', hx]
      nlinarith [this]
    obtain ⟨t, e1, e0, e2, e3, e4, e5, e6, e7⟩ := ih hq2 hxy
    have p1 := Nat.two_pow_pos (upA y x (g + 1) (q / 2)).2.2.1
    clear hx hq2
    refine ⟨t, e1, e0, e2, e3, by omega, fun b hb => ?_, by omega, ?_⟩
    · have := e5 b hb; exact ⟨by omega, this.2.1, this.2.2⟩
    · right
      rcases e7 with e7 | e7
      · rw [e7]; simp; omega
      · exact e7
  | case3 x g q h =>
    intro hx hxy
    have p0 := Nat.two_pow_pos g
    rw [upA, dite_eq_right h]
    dsimp only
    refine ⟨rfl, hx, le_rfl, hxy, by omega, le_rfl, by simp, by simp, Or.inl rfl⟩

/-- **The descending sweep.** -/
theorem upB_spec (y : ℕ) : ∀ (g x q : ℕ), x = q * 2 ^ g → x ≤ y → y < x + 2 ^ g →
    Tiles x (upB y x g q) y ∧ (∀ b ∈ upB y x g q, b.1 < g ∧ 2 ^ b.1 ≤ y - x) ∧
      (upB y x g q).length ≤ g
  | 0, x, q, hx, hxy, hy => by
    refine ⟨?_, by simp [upB], by simp [upB]⟩
    show x = y
    simp at hy; omega
  | g + 1, x, q, hx, hxy, hy => by
    rw [pow_succ'] at hy
    by_cases h : x + 2 ^ g ≤ y
    · simp only [upB, ite_eq_left h]
      have hx' : x + 2 ^ g = (2 * q + 1) * 2 ^ g := by rw [hx, pow_succ']; ring
      obtain ⟨t, e1, e2⟩ := upB_spec y g (x + 2 ^ g) (2 * q + 1) hx' h (by omega)
      have t' : Tiles ((2 * q + 1) * 2 ^ g) (upB y (x + 2 ^ g) g (2 * q + 1)) y := by
        rw [← hx']; exact t
      refine ⟨⟨by rw [hx, pow_succ']; ring, t'⟩, ?_, by simp; omega⟩
      intro b hb
      rcases List.mem_cons.1 hb with rfl | hb
      · exact ⟨by simp, by simp; omega⟩
      · have := e1 b hb; exact ⟨by omega, by omega⟩
    · simp only [upB, ite_eq_right h]
      have hx' : x = 2 * q * 2 ^ g := by rw [hx, pow_succ']; ring
      obtain ⟨t, e1, e2⟩ := upB_spec y g x (2 * q) hx' hxy (by omega)
      exact ⟨t, fun b hb => by have := e1 b hb; exact ⟨by omega, this.2⟩, by omega⟩

/-- The upward cover of `[x, y)`. -/
def upCover (x y : ℕ) : List (ℕ × ℕ) :=
  (upA y x 0 x).1 ++ upB y (upA y x 0 x).2.1 (upA y x 0 x).2.2.1 (upA y x 0 x).2.2.2

theorem log_bound {g d : ℕ} (h : 2 ^ (g - 1) ≤ d) (_hd : 1 ≤ d) : g ≤ Nat.log 2 d + 1 := by
  have := Nat.le_log_of_pow_le (by norm_num) h
  omega

/-- **The upward cover**: it tiles `[x, y)`, its blocks have `2^g ≤ y - x`, and it has at most
`2 (log₂ (y - x) + 1)` blocks. -/
theorem upCover_spec {x y : ℕ} (hxy : x ≤ y) :
    Tiles x (upCover x y) y ∧ (∀ b ∈ upCover x y, 2 ^ b.1 ≤ y - x) ∧
      (upCover x y).length ≤ 2 * (Nat.log 2 (y - x) + 1) := by
  obtain ⟨t, e1, e0, e2, e3, e4, e5, e6, e7⟩ := upA_spec y x 0 x (by simp) hxy
  obtain ⟨t', f1, f2⟩ := upB_spec y _ _ _ e1 e2 e3
  refine ⟨t.append t', fun b hb => ?_, ?_⟩
  · rcases List.mem_append.1 hb with hb | hb
    · exact (e5 b hb).2.2
    · have := f1 b hb; omega
  · unfold upCover
    rw [List.length_append]
    have hg : (upA y x 0 x).2.2.1 ≤ Nat.log 2 (y - x) + 1 := by
      rcases e7 with e7 | e7
      · omega
      · by_cases _hd : y - x = 0
        · have : 1 ≤ 2 ^ ((upA y x 0 x).2.2.1 - 1) := Nat.one_le_two_pow
          omega
        · exact log_bound e7 (by omega)
    omega

/-! ## Downward -/

/-- The ascending sweep from the top `y` down to `x`. -/
def dnA (x : ℕ) (y g q : ℕ) : List (ℕ × ℕ) × ℕ × ℕ × ℕ :=
  if h : x + 2 ^ g ≤ y then
    if q % 2 = 1 then
      let r := dnA x (y - 2 ^ g) (g + 1) ((q - 1) / 2)
      ((g, q - 1) :: r.1, r.2)
    else dnA x y (g + 1) (q / 2)
  else ([], y, g, q)
termination_by y + 1 - x - 2 ^ g
decreasing_by
  all_goals
    have : 2 ^ g < 2 ^ (g + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
    omega

/-- The descending sweep from the top. -/
def dnB (x : ℕ) : ℕ → ℕ → ℕ → List (ℕ × ℕ)
  | _, 0, _ => []
  | y, g + 1, q =>
    if x + 2 ^ g ≤ y then (g, 2 * q - 1) :: dnB x (y - 2 ^ g) g (2 * q - 1)
    else dnB x y g (2 * q)

theorem dnA_spec (x : ℕ) : ∀ (y g q : ℕ), y = q * 2 ^ g → x ≤ y →
    let r := dnA x y g q
    TilesDn y r.1 r.2.1 ∧ r.2.1 = r.2.2.2 * 2 ^ r.2.2.1 ∧ r.2.1 ≤ y ∧ x ≤ r.2.1 ∧
      r.2.1 < x + 2 ^ r.2.2.1 ∧
      g ≤ r.2.2.1 ∧ (∀ b ∈ r.1, g ≤ b.1 ∧ b.1 < r.2.2.1 ∧ 2 ^ b.1 ≤ y - x) ∧
      r.1.length ≤ r.2.2.1 - g ∧ (r.2.2.1 = g ∨ 2 ^ (r.2.2.1 - 1) ≤ y - x) := by
  intro y g q
  induction y, g, q using dnA.induct x with
  | case1 y g q h hq ih =>
    intro hy hxy
    have p0 := Nat.two_pow_pos g
    rw [dnA, dite_eq_left h, ite_eq_left hq]
    dsimp only
    have hq1 : 1 ≤ q := by omega
    have hq2 : y - 2 ^ g = (q - 1) / 2 * 2 ^ (g + 1) := by
      have : (q - 1) / 2 * 2 = q - 1 := by omega
      rw [pow_succ', hy]
      have e : q * 2 ^ g - 2 ^ g = (q - 1) * 2 ^ g := by
        rw [Nat.sub_mul, one_mul]
      rw [e]
      nlinarith [this]
    obtain ⟨t, e1, e0, e2, e3, e4, e5, e6, e7⟩ := ih hq2 (by omega)
    have p1 := Nat.two_pow_pos (dnA x (y - 2 ^ g) (g + 1) ((q - 1) / 2)).2.2.1
    have c1 : (q - 1 + 1) * 2 ^ g = y := by rw [Nat.sub_add_cancel hq1, hy]
    have c2 : TilesDn ((q - 1) * 2 ^ g) (dnA x (y - 2 ^ g) (g + 1) ((q - 1) / 2)).1
        (dnA x (y - 2 ^ g) (g + 1) ((q - 1) / 2)).2.1 := by
      have e : (q - 1) * 2 ^ g = y - 2 ^ g := by
        rw [hy, Nat.sub_mul, one_mul]
      rw [e]; exact t
    clear hy hq2 t
    refine ⟨⟨c1, c2⟩, e1, by omega, e2, e3, by omega, ?_, ?_, ?_⟩
    · intro b hb
      rcases List.mem_cons.1 hb with rfl | hb
      · exact ⟨le_rfl, by omega, by simp; omega⟩
      · have hb5 := e5 b hb; have := Nat.two_pow_pos b.1; exact ⟨by omega, hb5.2.1, by omega⟩
    · simp only [List.length_cons]; omega
    · right
      rcases e7 with e7 | e7
      · rw [e7]; simp; omega
      · omega
  | case2 y g q h hq ih =>
    intro hy hxy
    have p0 := Nat.two_pow_pos g
    rw [dnA, dite_eq_left h, ite_eq_right hq]
    have hq2 : y = q / 2 * 2 ^ (g + 1) := by
      have : q / 2 * 2 = q := by omega
      rw [pow_succ', hy]
      nlinarith [this]
    obtain ⟨t, e1, e0, e2, e3, e4, e5, e6, e7⟩ := ih hq2 hxy
    have p1 := Nat.two_pow_pos (dnA x y (g + 1) (q / 2)).2.2.1
    clear hy hq2
    refine ⟨t, e1, e0, e2, e3, by omega, fun b hb => ?_, by omega, ?_⟩
    · have := e5 b hb; exact ⟨by omega, this.2.1, this.2.2⟩
    · right
      rcases e7 with e7 | e7
      · rw [e7]; simp; omega
      · exact e7
  | case3 y g q h =>
    intro hy hxy
    have p0 := Nat.two_pow_pos g
    rw [dnA, dite_eq_right h]
    dsimp only
    refine ⟨rfl, hy, le_rfl, hxy, by omega, le_rfl, by simp, by simp, Or.inl rfl⟩

theorem dnB_spec (x : ℕ) : ∀ (g y q : ℕ), y = q * 2 ^ g → x ≤ y → y < x + 2 ^ g →
    TilesDn y (dnB x y g q) x ∧ (∀ b ∈ dnB x y g q, b.1 < g ∧ 2 ^ b.1 ≤ y - x) ∧
      (dnB x y g q).length ≤ g
  | 0, y, q, hy, hxy, h => by
    refine ⟨?_, by simp [dnB], by simp [dnB]⟩
    show y = x
    simp at h; omega
  | g + 1, y, q, hy, hxy, hlt => by
    rw [pow_succ'] at hlt
    by_cases h : x + 2 ^ g ≤ y
    · simp only [dnB, ite_eq_left h]
      have hq : 1 ≤ q := by
        rcases Nat.eq_zero_or_pos q with h0 | h0
        · subst h0; simp at hy; omega
        · exact h0
      have hy' : y - 2 ^ g = (2 * q - 1) * 2 ^ g := by
        rw [Nat.sub_mul, one_mul, hy, pow_succ', show q * (2 * 2 ^ g) = 2 * q * 2 ^ g by ring]
      obtain ⟨t, e1, e2⟩ := dnB_spec x g (y - 2 ^ g) (2 * q - 1) hy' (by omega) (by omega)
      refine ⟨⟨?_, by rw [← hy']; exact t⟩, ?_, by simp; omega⟩
      · rw [show 2 * q - 1 + 1 = 2 * q by omega, hy, pow_succ']; ring
      intro b hb
      rcases List.mem_cons.1 hb with rfl | hb
      · exact ⟨by simp, by simp; omega⟩
      · have := e1 b hb; exact ⟨by omega, by omega⟩
    · simp only [dnB, ite_eq_right h]
      have hy' : y = 2 * q * 2 ^ g := by rw [hy, pow_succ']; ring
      obtain ⟨t, e1, e2⟩ := dnB_spec x g y (2 * q) hy' hxy (by omega)
      exact ⟨t, fun b hb => by have := e1 b hb; exact ⟨by omega, this.2⟩, by omega⟩

/-- The downward cover of `[x, y)` (from `y`). -/
def dnCover (x y : ℕ) : List (ℕ × ℕ) :=
  (dnA x y 0 y).1 ++ dnB x (dnA x y 0 y).2.1 (dnA x y 0 y).2.2.1 (dnA x y 0 y).2.2.2

theorem dnCover_spec {x y : ℕ} (hxy : x ≤ y) :
    TilesDn y (dnCover x y) x ∧ (∀ b ∈ dnCover x y, 2 ^ b.1 ≤ y - x) ∧
      (dnCover x y).length ≤ 2 * (Nat.log 2 (y - x) + 1) := by
  obtain ⟨t, e1, e0, e2, e3, e4, e5, e6, e7⟩ := dnA_spec x y 0 y (by simp) hxy
  obtain ⟨t', f1, f2⟩ := dnB_spec x _ _ _ e1 e2 e3
  refine ⟨t.append t', fun b hb => ?_, ?_⟩
  · rcases List.mem_append.1 hb with hb | hb
    · exact (e5 b hb).2.2
    · have := f1 b hb; omega
  · unfold dnCover
    rw [List.length_append]
    have hg : (dnA x y 0 y).2.2.1 ≤ Nat.log 2 (y - x) + 1 := by
      rcases e7 with e7 | e7
      · omega
      · by_cases _hd : y - x = 0
        · have : 1 ≤ 2 ^ ((dnA x y 0 y).2.2.1 - 1) := Nat.one_le_two_pow
          omega
        · exact log_bound e7 (by omega)
    omega

/-! ## Blocks of a tiling lie in the interval -/

theorem Tiles.le {x y : ℕ} : ∀ {bs : List (ℕ × ℕ)}, Tiles x bs y → x ≤ y
  | [], h => by simp only [Tiles] at h; omega
  | b :: bs, h => by
    have h1 : b.2 * 2 ^ b.1 = x := h.1
    have := Tiles.le h.2
    have hp := Nat.two_pow_pos b.1
    have e : (b.2 + 1) * 2 ^ b.1 = b.2 * 2 ^ b.1 + 2 ^ b.1 := by ring
    omega

theorem Tiles.mem {x y : ℕ} : ∀ {bs : List (ℕ × ℕ)}, Tiles x bs y → ∀ b ∈ bs,
    x ≤ b.2 * 2 ^ b.1 ∧ (b.2 + 1) * 2 ^ b.1 ≤ y
  | [], _, b, hb => by simp at hb
  | c :: bs, h, b, hb => by
    rcases List.mem_cons.1 hb with rfl | hb
    · exact ⟨h.1.ge, Tiles.le h.2⟩
    · have := Tiles.mem h.2 b hb
      have h1 : c.2 * 2 ^ c.1 = x := h.1
      have hp := Nat.two_pow_pos c.1
      have e : (c.2 + 1) * 2 ^ c.1 = c.2 * 2 ^ c.1 + 2 ^ c.1 := by ring
      omega

theorem TilesDn.le {x y : ℕ} : ∀ {bs : List (ℕ × ℕ)}, TilesDn y bs x → x ≤ y
  | [], h => by simp only [TilesDn] at h; omega
  | b :: bs, h => by
    have h1 : (b.2 + 1) * 2 ^ b.1 = y := h.1
    have := TilesDn.le h.2
    have hp := Nat.two_pow_pos b.1
    have e : (b.2 + 1) * 2 ^ b.1 = b.2 * 2 ^ b.1 + 2 ^ b.1 := by ring
    omega

theorem TilesDn.mem {x y : ℕ} : ∀ {bs : List (ℕ × ℕ)}, TilesDn y bs x → ∀ b ∈ bs,
    x ≤ b.2 * 2 ^ b.1 ∧ (b.2 + 1) * 2 ^ b.1 ≤ y
  | [], _, b, hb => by simp at hb
  | c :: bs, h, b, hb => by
    rcases List.mem_cons.1 hb with rfl | hb
    · exact ⟨TilesDn.le h.2, h.1.le⟩
    · have := TilesDn.mem h.2 b hb
      have h1 : (c.2 + 1) * 2 ^ c.1 = y := h.1
      have hp := Nat.two_pow_pos c.1
      have e : (c.2 + 1) * 2 ^ c.1 = c.2 * 2 ^ c.1 + 2 ^ c.1 := by ring
      omega

end ShootCut

end

end Chazelle.Core
