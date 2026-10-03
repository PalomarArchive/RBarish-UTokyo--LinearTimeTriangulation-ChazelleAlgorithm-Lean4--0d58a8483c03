module

public import Chazelle.Core.SweepPrimJun
public import Chazelle.Core.SweepLabelJG
public import Chazelle.Core.SweepLabelJL0

/-!
# Sweep RAM primitives (WP-D2), part 12: index conversions along a junction

With the constants of `junConst`, the conversions of design-merge-v2 §9.1 are index arithmetic
(design §9.6 item 5):

* `corrR`/`corrL` (offset `d` of a stretch of `M` to the walk index of `M₂`/`M₁`):
  `(g' + dq L1 δ d) mod n'` — `dqP`, then `modAdd`;
* `wholePos` (offset `d` to the walk index of `M`): `(g + d) mod n` — `modAdd`;
* the inverse direction (a walk index `p'` of `M₂`/`M₁` to its offset, and back to `M`):
  `(p' + n' - g') mod n'` — `modSub`, then `dqInv` (which also detects the box gap `δ > 0`).

Each is a standalone procedure writing only band `bLocate` (inputs `50201 … 50203`, outputs
`50210`, `50211`), with a `Meets` contract whose postcondition is the arithmetic value.  The
geometric meaning is `Sweep.Corr.sidePt_eq`, `attach_iff`, `faces_iff`, `off_M`, `off_M₂` of the
correspondences `Sweep.corr_right` and `Sweep.corr_left` (`corrR_sidePt`, `corrL_sidePt` restate
the first for the junction).  `boxTwin`: a position on a vertical side of the box is the same
position in both chain models (`boxTwin_pos`: equal radii give equal walks there).
-/

namespace Chazelle.Core

namespace SweepPrim

open Machine Machine.Stmt Programs SignK
open Chazelle.Chain (sidePt)

@[expose] public section

/-- The registers the index procedures write. -/
def Bidx (r : ℕ) : Bool := decide (50100 ≤ r ∧ r < 50110) || decide (50210 ≤ r ∧ r < 50212)

theorem Bidx_frame {c c' : Config} (h : FrameB Bidx c c') (k : ℕ) : Frame {bLocate} c c' k :=
  NFLoc.frame_of_frameB h (fun r hr => by
    simp only [Bidx, Bool.or_eq_true, decide_eq_true_eq] at hr
    refine ⟨?_, by unfold ALLOC; omega⟩
    simp only [bandOf, bLocate, Finset.mem_singleton]; omega) k

/-! ## `(a + b) mod n` -/

/-- `50210 := (a + b) mod n` for `a = 50201 < n`, `b = 50202 < n`, `n = 50203`. -/
def modAdd : Stmt :=
  .seq (.instr (.subN 50100 50203 50202))
    (.ifLtN 50201 50100 (.instr (.addN 50210 50201 50202)) (.instr (.subN 50210 50201 50100)))

theorem wr_modAdd : wr Bidx modAdd = true := by decide

/-- **Contract of `modAdd`** (at most `4` steps). -/
theorem modAdd_meets : Meets modAdd {bLocate}
    (fun _ _ c => c.nreg 50201 < c.nreg 50203 ∧ c.nreg 50202 < c.nreg 50203)
    (fun _ c c' => c'.nreg 50210 = (c.nreg 50201 + c.nreg 50202) % c.nreg 50203)
    (fun _ _ => 4) := by
  intro P W c hw ⟨ha, hb⟩ _
  have e₁ := Exec.subN (P := P) hw 50100 50203 50202
  set c₁ : Config := { c with nreg := upd c.nreg 50100 (c.nreg 50203 - c.nreg 50202) } with hc₁
  have w₁ := e₁.wb_right
  have q00 : c₁.nreg 50100 = c.nreg 50203 - c.nreg 50202 := by rw [hc₁]; simp
  have q : ∀ r, r ≠ 50100 → c₁.nreg r = c.nreg r := fun r hr => by rw [hc₁]; simp [hr]
  by_cases h : c.nreg 50201 < c.nreg 50203 - c.nreg 50202
  · have e₂ := Exec.addN (P := P) w₁ 50210 50201 50202 (by
      rw [q _ (by decide), q _ (by decide)]; have := hw.1 50203; omega)
    have ex : Exec P W modAdd c _ (1 + (1 + 1)) :=
      .seq e₁ (.ifLtN_true (by rw [q _ (by decide), q00]; exact h) e₂)
    refine ⟨_, _, ex, by show _ ≤ 4; omega, ?_, Bidx_frame (exec_frameB ex wr_modAdd) _⟩
    simp only [upd_same]
    rw [q _ (by decide), q _ (by decide), Nat.mod_eq_of_lt (by omega)]
  · have e₂ := Exec.subN (P := P) w₁ 50210 50201 50100
    have ex : Exec P W modAdd c _ (1 + (1 + 2)) :=
      .seq e₁ (.ifLtN_false (by rw [q _ (by decide), q00]; exact h) e₂)
    refine ⟨_, _, ex, by show _ ≤ 4; omega, ?_, Bidx_frame (exec_frameB ex wr_modAdd) _⟩
    simp only [upd_same]
    rw [q _ (by decide), q00, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    omega

/-! ## `(p + n - g) mod n` -/

/-- `50210 := (p + n - g) mod n` for `p = 50201 < n`, `g = 50202 < n`, `n = 50203`. -/
def modSub : Stmt :=
  .seq (.instr (.subN 50100 50203 50202))
    (.ifLtN 50201 50202 (.instr (.addN 50210 50201 50100)) (.instr (.subN 50210 50201 50202)))

theorem wr_modSub : wr Bidx modSub = true := by decide

/-- **Contract of `modSub`** (at most `4` steps). -/
theorem modSub_meets : Meets modSub {bLocate}
    (fun _ _ c => c.nreg 50201 < c.nreg 50203 ∧ c.nreg 50202 < c.nreg 50203)
    (fun _ c c' => c'.nreg 50210 =
      (c.nreg 50201 + c.nreg 50203 - c.nreg 50202) % c.nreg 50203)
    (fun _ _ => 4) := by
  intro P W c hw ⟨hp, hg⟩ _
  have e₁ := Exec.subN (P := P) hw 50100 50203 50202
  set c₁ : Config := { c with nreg := upd c.nreg 50100 (c.nreg 50203 - c.nreg 50202) } with hc₁
  have w₁ := e₁.wb_right
  have q00 : c₁.nreg 50100 = c.nreg 50203 - c.nreg 50202 := by rw [hc₁]; simp
  have q : ∀ r, r ≠ 50100 → c₁.nreg r = c.nreg r := fun r hr => by rw [hc₁]; simp [hr]
  by_cases h : c.nreg 50201 < c.nreg 50202
  · have e₂ := Exec.addN (P := P) w₁ 50210 50201 50100 (by
      rw [q _ (by decide), q00]; have := hw.1 50203; omega)
    have ex : Exec P W modSub c _ (1 + (1 + 1)) :=
      .seq e₁ (.ifLtN_true (by rw [q _ (by decide), q _ (by decide)]; exact h) e₂)
    refine ⟨_, _, ex, by show _ ≤ 4; omega, ?_, Bidx_frame (exec_frameB ex wr_modSub) _⟩
    simp only [upd_same]
    rw [q _ (by decide), q00, Nat.mod_eq_of_lt (by omega)]
    omega
  · have e₂ := Exec.subN (P := P) w₁ 50210 50201 50202
    have ex : Exec P W modSub c _ (1 + (1 + 2)) :=
      .seq e₁ (.ifLtN_false (by rw [q _ (by decide), q _ (by decide)]; exact h) e₂)
    refine ⟨_, _, ex, by show _ ≤ 4; omega, ?_, Bidx_frame (exec_frameB ex wr_modSub) _⟩
    simp only [upd_same]
    rw [q _ (by decide), q _ (by decide),
      show c.nreg 50201 + c.nreg 50203 - c.nreg 50202 =
        (c.nreg 50201 - c.nreg 50202) + c.nreg 50203 by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

/-! ## The offset of the other walk: `dq` and its inverse -/

/-- `50210 := dq L1 δ d` for `d = 50201`, `L1 = 50202`, `δ = 50203`. -/
def dqP : Stmt :=
  .ifLtN 50201 50202 (.instr (.copyN 50210 50201)) (.instr (.addN 50210 50201 50203))

theorem wr_dqP : wr Bidx dqP = true := by decide

/-- **Contract of `dqP`** (at most `3` steps). -/
theorem dqP_meets : Meets dqP {bLocate}
    (fun _ W c => c.nreg 50201 + c.nreg 50203 ≤ W)
    (fun _ c c' => c'.nreg 50210 = Sweep.dq (c.nreg 50202) (c.nreg 50203) (c.nreg 50201))
    (fun _ _ => 3) := by
  intro P W c hw hW _
  unfold Sweep.dq
  by_cases h : c.nreg 50201 < c.nreg 50202
  · have e := Exec.copyN (P := P) hw 50210 50201
    have ex : Exec P W dqP c _ (1 + 1) := .ifLtN_true h e
    exact ⟨_, _, ex, by show _ ≤ 3; omega, by simp [h], Bidx_frame (exec_frameB ex wr_dqP) _⟩
  · have e := Exec.addN (P := P) hw 50210 50201 50203 hW
    have ex : Exec P W dqP c _ (1 + 2) := .ifLtN_false h e
    exact ⟨_, _, ex, by show _ ≤ 3; omega, by simp [h], Bidx_frame (exec_frameB ex wr_dqP) _⟩

/-- The inverse of `dq`: `50210 = 1` if `o = 50201` lies in the gap `[L1, L1 + δ)` (`L1 = 50202`,
`δ = 50203`), else `50210 = 0` and `50211 = d` with `dq L1 δ d = o`. -/
def dqInv : Stmt :=
  .ifLtN 50201 50202 (block [.constN 50210 0, .copyN 50211 50201])
    (.seq (.instr (.subN 50100 50201 50202))
      (.ifLtN 50100 50203 (block [.constN 50210 1, .constN 50211 0])
        (block [.constN 50210 0, .subN 50211 50201 50203])))

theorem wr_dqInv : wr Bidx dqInv = true := by decide

theorem dqInv_exec {P : Polygon} {W : ℕ} (c : Config) (hw : WordsBounded W c) (hW : 1 ≤ W) :
    ∃ c' k, Exec P W dqInv c c' k ∧ k ≤ 7 ∧ c'.nreg 50210 ≤ 1 ∧
      (c'.nreg 50210 = 1 ↔ (c.nreg 50202 ≤ c.nreg 50201 ∧
        c.nreg 50201 < c.nreg 50202 + c.nreg 50203)) ∧
      (c'.nreg 50210 = 0 →
        Sweep.dq (c.nreg 50202) (c.nreg 50203) (c'.nreg 50211) = c.nreg 50201) := by
  unfold dqInv Sweep.dq
  by_cases h : c.nreg 50201 < c.nreg 50202
  · refine spec_ifLtN_true h ?_
    exec_block
    all_goals try omega
    refine ⟨by omega, by config_simp; omega, ⟨fun h' => by config_simp at h', fun h' => by omega⟩,
      fun _ => ?_⟩
    config_simp; simp [h]
  · refine spec_ifLtN_false h (spec_seq ⟨_, 1, Exec.subN hw 50100 50201 50202, ?_⟩)
    have hw₁ := (Exec.subN (P := P) hw 50100 50201 50202).wb_right
    by_cases h2 : c.nreg 50201 - c.nreg 50202 < c.nreg 50203
    · refine spec_ifLtN_true (by simp [h2]) ?_
      exec_block
      all_goals try omega
      refine ⟨by omega, by config_simp; omega, ⟨fun _ => by omega, fun _ => by config_simp⟩,
        fun h' => by config_simp at h'⟩
    · refine spec_ifLtN_false (by simp [h2]) ?_
      exec_block
      all_goals try omega
      refine ⟨by omega, by config_simp; omega, ⟨fun h' => by config_simp at h', fun h' => by omega⟩,
        fun _ => ?_⟩
      config_simp
      rw [ite_eq_right (by omega)]
      omega

/-- **Contract of `dqInv`** (at most `7` steps). -/
theorem dqInv_meets : Meets dqInv {bLocate} (fun _ W _ => 1 ≤ W)
    (fun _ c c' => c'.nreg 50210 ≤ 1 ∧
      (c'.nreg 50210 = 1 ↔ (c.nreg 50202 ≤ c.nreg 50201 ∧
        c.nreg 50201 < c.nreg 50202 + c.nreg 50203)) ∧
      (c'.nreg 50210 = 0 →
        Sweep.dq (c.nreg 50202) (c.nreg 50203) (c'.nreg 50211) = c.nreg 50201))
    (fun _ _ => 7) := by
  intro P W c hw hW _
  obtain ⟨c', k, ex, hk, h⟩ := dqInv_exec (P := P) c hw hW
  exact ⟨c', k, ex, hk, h, Bidx_frame (exec_frameB ex wr_dqInv) _⟩


/-! ## The geometric meaning -/

/-- **`corrR`**: the walk point at offset `d` of the right stretch of `M` is the walk point of
`M₂` at `dq rL1 rδ d` from its base. -/
theorem corrR_sidePt (J : Merge.Junction) (hP : J.P.Simple)
    {d : ℕ} (hd : d < Sweep.rL1 J + Sweep.rL2 J) (t : ℝ) :
    sidePt (chainModel J.whole).W ((6 + WalkEmbed.tpos J.whole J.m₁ + d) %
        (chainModel J.whole).W.n) t =
      sidePt (chainModel J.right).W ((6 + WalkEmbed.tpos J.right 0 +
        Sweep.dq (Sweep.rL1 J) (Sweep.rδ J) d) % (chainModel J.right).W.n) t :=
  (Sweep.corr_right0 J hP (S₂ := ∅) (Set.empty_subset _) Set.finite_empty).sidePt_eq hd t

/-- **`corrL`**: the walk point at offset `d` of the left stretch of `M` is the walk point of
`M₁` at `dq lL1 lδ d` from its base. -/
theorem corrL_sidePt (J : Merge.Junction) (hP : J.P.Simple) 
    {d : ℕ} (hd : d < Sweep.lL1 J + Sweep.lL2 J) (t : ℝ) :
    sidePt (chainModel J.whole).W ((6 + WalkEmbed.tpos J.whole (J.m₁ + 2 * J.m₂) + d) %
        (chainModel J.whole).W.n) t =
      sidePt (chainModel J.left).W ((6 + WalkEmbed.tpos J.left J.m₁ +
        Sweep.dq (Sweep.lL1 J) (Sweep.lδ J) d) % (chainModel J.left).W.n) t :=
  (Sweep.corr_left0 J hP (S₁ := ∅) (Set.empty_subset _) Set.finite_empty).sidePt_eq hd t

/-- **`boxTwin`**: on the vertical sides of the box (walk edges `1` and `3`) two chain models with
the same box have the same positions. -/
theorem boxTwin_pos {C₁ C₂ : Chain} (hR : C₁.radius = C₂.radius) {e : ℕ} (he : e = 1 ∨ e = 3)
    (Q : Polygon) (h : ℕ) :
    (chainModel C₁).wa e = (chainModel C₂).wa e ∧ (chainModel C₁).wb e = (chainModel C₂).wb e ∧
      (chainModel C₁).param Q ⟨e, h⟩ = (chainModel C₂).param Q ⟨e, h⟩ ∧
      (chainModel C₁).pos Q ⟨e, h⟩ = (chainModel C₂).pos Q ⟨e, h⟩ := by
  have ha : (chainModel C₁).wa e = (chainModel C₂).wa e := by
    simp only [Model.wa]
    rcases he with rfl | rfl
    · rw [show (chainModel C₁).W = C₁.sideWalk C₁.sideBeta from rfl,
        show (chainModel C₂).W = C₂.sideWalk C₂.sideBeta from rfl, C₁.sideWalk_vtx_one,
        C₂.sideWalk_vtx_one, hR]
    · rw [show (chainModel C₁).W = C₁.sideWalk C₁.sideBeta from rfl,
        show (chainModel C₂).W = C₂.sideWalk C₂.sideBeta from rfl, C₁.sideWalk_vtx_three,
        C₂.sideWalk_vtx_three, hR]
  have hb : (chainModel C₁).wb e = (chainModel C₂).wb e := by
    simp only [Model.wb]
    rw [show (chainModel C₁).W = C₁.sideWalk C₁.sideBeta from rfl,
      show (chainModel C₂).W = C₂.sideWalk C₂.sideBeta from rfl,
      C₁.sideWalk_mod_small _ (by rcases he with rfl | rfl <;> norm_num),
      C₂.sideWalk_mod_small _ (by rcases he with rfl | rfl <;> norm_num)]
    rcases he with rfl | rfl
    · rw [C₁.sideWalk_vtx_two, C₂.sideWalk_vtx_two, hR]
    · rw [C₁.sideWalk_vtx_four, C₂.sideWalk_vtx_four, hR]
  have hp : (chainModel C₁).param Q ⟨e, h⟩ = (chainModel C₂).param Q ⟨e, h⟩ := by
    unfold Model.param; simp only; rw [ha, hb]
  refine ⟨ha, hb, hp, ?_⟩
  unfold Model.pos; rw [ha, hb, hp]

end

end SweepPrim

end Chazelle.Core
