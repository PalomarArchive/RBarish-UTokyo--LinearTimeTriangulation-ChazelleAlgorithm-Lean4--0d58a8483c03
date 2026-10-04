module

public import Chazelle.Core.SweepEvFace2

/-!
# The sweep (WP-D), stages 2–3: the region faced at a walk vertex of `C₂` (task D1, RAM part 2)

`face`: the prefix `faceLoc` (spine answer `j`, the regions of the arcs at `j - 1`, `j`, `j + 1`,
the ends of the arc at `j`), the normalisation of both ends (`normS`), and the selection
`faceSel`: `fR := ` the region of the arc at `j`, replaced (before, `fA = 0`) by the region of the
arc at `j - 1` when the arc at `j` starts at the vertex `(fE, 0)`, or (after, `fA = 1`) by the
region of the arc at `j + 1` when it ends there (`face_before_eq`, `face_after_eq`, …).

**`faceTask : FaceTask`**, cost `30000 (TLR + 1)`.
-/

namespace Chazelle.Core

namespace SweepEv

open Set
open Machine Machine.Stmt Programs SweepIo SweepPrim WalkEmbed SweepRam Sweep
open Chazelle.Chain (sideInArc)
open OracleQ (sj sk ek succP predP)

@[expose] public section

/-! ## The selection -/

/-- `fR := src` if the position `(xe, xh)` (normalised) is the vertex `(fE, 0)`. -/
def faceChk (xe xh src : ℕ) : Stmt :=
  .ifLtN xe fE .skip (.ifLtN fE xe .skip (.ifLtN K0 xh .skip (block [.copyN fR src])))

/-- The selection of the answer. -/
def faceSel : Stmt :=
  .seq (block [.copyN fR lR1]) (.ifLtN fA K1 (faceChk fSE fSH lR0) (faceChk fEE fEH lR2))

/-- **The procedure `face`.** -/
def face : Stmt :=
  .seq faceLoc (.seq (normS (sw 21) fSE fSH fO) (.seq (normS (sw 21) fEE fEH fO) faceSel))

variable {P : Polygon} {W : ℕ} {c₀ c : Config}

theorem iscr_fR : IScr fR := iscr_sw (by unfold fR sw; norm_num) (by unfold fR sw; norm_num)

theorem faceChk_irs {xe xh src : ℕ} (hI : IInv W c₀ c) (hk0 : c.nreg K0 = 0) :
    IRS P W c₀ (faceChk xe xh src) c 7 (fun c' =>
      c'.nreg fR = (if c.nreg xe = c.nreg fE ∧ c.nreg xh = 0 then c.nreg src else c.nreg fR) ∧
      (∀ r, r ≠ fR → c'.nreg r = c.nreg r) ∧ c'.nmem = c.nmem) := by
  unfold faceChk
  by_cases h1 : c.nreg xe < c.nreg fE
  · refine (IRS.ifT h1 (IRS.skip (K := 0) hI ⟨?_, fun _ _ => rfl, rfl⟩)).mono (by omega)
      (fun _ h => h)
    rw [ite_eq_right (by omega)]
  by_cases h2 : c.nreg fE < c.nreg xe
  · refine (IRS.ifF h1 (IRS.ifT h2 (IRS.skip (K := 0) hI ⟨?_, fun _ _ => rfl, rfl⟩))).mono
      (by omega) (fun _ h => h)
    rw [ite_eq_right (by omega)]
  by_cases h3 : c.nreg K0 < c.nreg xh
  · refine (IRS.ifF h1 (IRS.ifF h2 (IRS.ifT h3 (IRS.skip (K := 0) hI ⟨?_, fun _ _ => rfl, rfl⟩))))
      |>.mono (by omega) (fun _ h => h)
    rw [ite_eq_right (by omega)]
  · refine (IRS.ifF h1 (IRS.ifF h2 (IRS.ifF h3 (IRS.block [.copyN fR src] hI
      ⟨iscr_fR, trivial⟩)))).mono (by simp) ?_
    rintro c' rfl
    refine ⟨?_, fun r hr => ?_, rfl⟩
    · simp only [regB, regI, upd, ite_true]
      rw [ite_eq_left ⟨by omega, by omega⟩]
    · simp only [regB, regI, upd, ite_eq_right hr]

theorem faceSel_irs (hI : IInv W c₀ c) (hk0 : c.nreg K0 = 0) :
    IRS P W c₀ faceSel c 10 (fun c' =>
      c'.nreg fR = (if c.nreg fA < c.nreg K1 then
          (if c.nreg fSE = c.nreg fE ∧ c.nreg fSH = 0 then c.nreg lR0 else c.nreg lR1)
        else (if c.nreg fEE = c.nreg fE ∧ c.nreg fEH = 0 then c.nreg lR2 else c.nreg lR1)) ∧
      (∀ r, r ≠ fR → c'.nreg r = c.nreg r) ∧ c'.nmem = c.nmem) := by
  unfold faceSel
  refine (IRS.seq (IRS.block [.copyN fR lR1] hI ⟨iscr_fR, trivial⟩) ?_).mono (K := 1 + (7 + 2))
    (by norm_num) (fun _ h => h)
  rintro c₁ hI₁ - - hc1
  have v1 : c₁.nreg fR = c.nreg lR1 := by
    rw [hc1]; simp only [regB, regI, upd, ite_true]
  have o1 : ∀ r, r ≠ fR → c₁.nreg r = c.nreg r := by
    intro r hr; rw [hc1]; simp only [regB, regI, upd, ite_eq_right hr]
  have hm1 : c₁.nmem = c.nmem := by rw [hc1]
  have n : ∀ q, (q = fA ∨ q = K1 ∨ q = K0 ∨ q = fSE ∨ q = fSH ∨ q = fEE ∨ q = fEH ∨ q = fE ∨
      q = lR0 ∨ q = lR1 ∨ q = lR2) → c₁.nreg q = c.nreg q := by
    intro q hq
    apply o1
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [fR, fA, K1, K0, fSE, fSH, fEE, fEH, fE, lR0, lR1, lR2, sw]
  have hk0' : c₁.nreg K0 = 0 := by rw [n K0 (by simp)]; exact hk0
  by_cases hA : c₁.nreg fA < c₁.nreg K1
  · refine (IRS.ifT hA (faceChk_irs hI₁ hk0')).mono le_rfl ?_
    rintro c' ⟨h1, h2, h3⟩
    rw [n fA (by simp), n K1 (by simp)] at hA
    refine ⟨?_, fun r hr => (h2 r hr).trans (o1 r hr), h3.trans hm1⟩
    rw [h1, ite_eq_left hA, v1, n fSE (by simp), n fSH (by simp), n fE (by simp), n lR0 (by simp)]
  · refine (IRS.ifF hA (faceChk_irs hI₁ hk0')).mono le_rfl ?_
    rintro c' ⟨h1, h2, h3⟩
    rw [n fA (by simp), n K1 (by simp)] at hA
    refine ⟨?_, fun r hr => (h2 r hr).trans (o1 r hr), h3.trans hm1⟩
    rw [h1, ite_eq_right hA, v1, n fEE (by simp), n fEH (by simp), n fE (by simp), n lR2 (by simp)]

/-! ## The task -/

set_option maxRecDepth 20000 in
theorem face_cost (L : ℕ) : faceLocK L + (11015 + (11015 + 10)) ≤ 30000 * (L + 1) := by
  unfold faceLocK; omega

set_option maxRecDepth 20000 in
theorem face_room1 {a L W : ℕ} (h : a + 30000 * (L + 1) ≤ W) : a + faceLocK L ≤ W := by
  unfold faceLocK; omega

set_option maxRecDepth 20000 in
theorem face_room2 {a L W : ℕ} (h : a + 30000 * (L + 1) ≤ W) : a + 11015 ≤ W := by
  have h1 : 30000 ≤ 30000 * (L + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos L)
  generalize 30000 * (L + 1) = X at h h1
  omega

set_option maxRecDepth 20000 in
theorem face_room3 {a b L W : ℕ} (h : a + 30000 * (L + 1) ≤ W) (hb : b ≤ a + 11015) :
    b + 11015 ≤ W := by
  have h1 : 30000 ≤ 30000 * (L + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos L)
  generalize 30000 * (L + 1) = X at h h1
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
/-- **Task D1: the region of `N₂` faced just before / just after a walk vertex of `C₂`.** -/
theorem faceTask : FaceTask := by
  refine ⟨face, fun _ => 30000, ?_⟩
  intro sh Bs F X Ok P W c₀ c J N₁ N₂ E hI hfe hfa hroom
  show IRS P W c₀ face c (30000 * (c₀.nreg TLR + 1)) (FaceOut P J N₂ c)
  replace hroom : c.nreg ALLOC + 30000 * (c₀.nreg TLR + 1) ≤ W := hroom
  have hP₂ : J.right.P.Simple := E.hP
  have hNF := E.hNF₂
  unfold face
  refine IRS.mono (K := faceLocK (c₀.nreg TLR) + (11015 + (11015 + 10))) ?_
    (face_cost _) (fun _ h => h)
  -- 1. the prefix
  refine IRS.seq (faceLoc_irs E hI hfe (face_room1 hroom)) ?_
  rintro c₁ hI₁ - - ⟨j, hj, hl1, hl2, r0, r1, r2, vSE, vSH, vEE, vEH, hm1, hAl1, hk1⟩
  have hK₁ := E.hK.fix hI₁
  have hfe1 : c₁.nreg fE = c.nreg fE :=
    hk1 _ (not_oracle_sw (by unfold fE sw; norm_num) (by unfold fE sw; norm_num))
      (Or.inr (by unfold fE sw; norm_num))
  have hfa1 : c₁.nreg fA = c.nreg fA :=
    hk1 _ (not_oracle_sw (by unfold fA sw; norm_num) (by unfold fA sw; norm_num))
      (Or.inr (by unfold fA sw; norm_num))
  have hsj := NFLoc.seq_lt hNF hj
  obtain ⟨⟨pps, hse, hsy⟩, ⟨ppe, hee, hey⟩⟩ := arc_end_facts hP₂ hNF hsj
  have hQn : (Qof P).n = P.n := shear_n _ _
  -- 2. normalise the start of the arc
  refine IRS.seq (normS_irs (dsc := sw 21) (pe := fSE) (ph := fSH) (o := fO) (C := J.right) hI₁ hK₁
    (E.ctx2' hI₁) ⟨by unfold sw; norm_num, by unfold sw; norm_num, by unfold fSE sw; norm_num,
      by unfold fSE sw; norm_num, by unfold fSH sw; norm_num, by unfold fSH sw; norm_num⟩
    ⟨by unfold fO sw; norm_num, by unfold fO sw; norm_num, by unfold fO fSE sw; norm_num,
      by unfold fO fSH sw; norm_num, by unfold fO fSE sw; norm_num, by unfold fO fSH sw; norm_num,
      by unfold fSE fSH sw; norm_num⟩
    (by rw [vSE]; exact hse) (by rw [vSE, vSH]; exact pps) (by rw [vSE, vSH]; exact hsy)
    (by rw [hAl1]; exact face_room2 hroom)) ?_
  rintro c₂ hI₂ hA₂ hA₂' ⟨v2SE, v2SH, k2, hA2, hm2⟩
  have hK₂ := E.hK.fix hI₂
  have n2 : ∀ q, bandOf q ∉ oracleBands → q ≠ fSH → q ≠ fO → q ≠ fO + 1 → q ≠ ALLOC →
      c₂.nreg q = c₁.nreg q := k2
  have n2' : ∀ q, (q = fEE ∨ q = fEH ∨ q = fE ∨ q = fA ∨ q = lR0 ∨ q = lR1 ∨ q = lR2) →
      c₂.nreg q = c₁.nreg q := by
    intro q hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact n2 _ (not_oracle_sw (by simp [fEE, fEH, fE, fA, lR0, lR1, lR2, sw])
        (by simp [fEE, fEH, fE, fA, lR0, lR1, lR2, sw]))
        (by simp [fEE, fEH, fE, fA, lR0, lR1, lR2, fSH, sw])
        (by simp [fEE, fEH, fE, fA, lR0, lR1, lR2, fO, sw])
        (by simp [fEE, fEH, fE, fA, lR0, lR1, lR2, fO, sw])
        (by simp [fEE, fEH, fE, fA, lR0, lR1, lR2, ALLOC, sw])
  -- 3. normalise the end of the arc
  refine IRS.seq (normS_irs (dsc := sw 21) (pe := fEE) (ph := fEH) (o := fO) (C := J.right) hI₂ hK₂
    (E.ctx2' hI₂) ⟨by unfold sw; norm_num, by unfold sw; norm_num, by unfold fEE sw; norm_num,
      by unfold fEE sw; norm_num, by unfold fEH sw; norm_num, by unfold fEH sw; norm_num⟩
    ⟨by unfold fO sw; norm_num, by unfold fO sw; norm_num, by unfold fO fEE sw; norm_num,
      by unfold fO fEH sw; norm_num, by unfold fO fEE sw; norm_num, by unfold fO fEH sw; norm_num,
      by unfold fEE fEH sw; norm_num⟩
    (by rw [n2' fEE (by simp), vEE]; exact hee)
    (by rw [n2' fEE (by simp), n2' fEH (by simp), vEE, vEH]; exact ppe)
    (by rw [n2' fEE (by simp), n2' fEH (by simp), vEE, vEH]; exact hey)
    (by have := hA₂'; rw [hAl1] at this; exact face_room3 hroom this)) ?_
  rintro c₃ hI₃ hA₃ hA₃' ⟨v3EE, v3EH, k3, hA3, hm3⟩
  have n3 : ∀ q, bandOf q ∉ oracleBands → q ≠ fEH → q ≠ fO → q ≠ fO + 1 → q ≠ ALLOC →
      c₃.nreg q = c₂.nreg q := k3
  have n3' : ∀ q, (q = fSE ∨ q = fSH ∨ q = fE ∨ q = fA ∨ q = lR0 ∨ q = lR1 ∨ q = lR2 ∨
      q = K0 ∨ q = K1) → c₃.nreg q = c₂.nreg q := by
    intro q hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact n3 _ (not_oracle_sw (by simp [fSE, fSH, fE, fA, lR0, lR1, lR2, K0, K1, sw])
        (by simp [fSE, fSH, fE, fA, lR0, lR1, lR2, K0, K1, sw]))
        (by simp [fSE, fSH, fE, fA, lR0, lR1, lR2, K0, K1, fEH, sw])
        (by simp [fSE, fSH, fE, fA, lR0, lR1, lR2, K0, K1, fO, sw])
        (by simp [fSE, fSH, fE, fA, lR0, lR1, lR2, K0, K1, fO, sw])
        (by simp [fSE, fSH, fE, fA, lR0, lR1, lR2, K0, K1, ALLOC, sw])
  have hK₃ := E.hK.fix hI₃
  -- 4. the selection
  refine (faceSel_irs hI₃ hK₃.1).mono le_rfl ?_
  rintro c₄ ⟨v4R, k4, hm4⟩
  -- the values at the selection
  have eA : c₃.nreg fA = c.nreg fA := by rw [n3' fA (by simp), n2' fA (by simp), hfa1]
  have eE : c₃.nreg fE = c.nreg fE := by rw [n3' fE (by simp), n2' fE (by simp), hfe1]
  have eK1 : c₃.nreg K1 = 1 := hK₃.2.1
  have eSE : c₃.nreg fSE = (N₂.arc (sj N₂ j)).s.edge := by rw [n3' fSE (by simp), v2SE, vSE]
  have eSH : c₃.nreg fSH = nhgt (chainModel J.right) (Qof P) (N₂.arc (sj N₂ j)).s := by
    rw [n3' fSH (by simp), v2SH, vSE, vSH]
  have eEE : c₃.nreg fEE = (N₂.arc (sj N₂ j)).e.edge := by rw [v3EE, n2' fEE (by simp), vEE]
  have eEH : c₃.nreg fEH = nhgt (chainModel J.right) (Qof P) (N₂.arc (sj N₂ j)).e := by
    rw [v3EH, n2' fEE (by simp), n2' fEH (by simp), vEE, vEH]
  have eR0 : c₃.nreg lR0 = (N₂.arc (sj N₂ (predP N₂.arcs.length j))).reg := by
    rw [n3' lR0 (by simp), n2' lR0 (by simp), r0]
  have eR1 : c₃.nreg lR1 = (N₂.arc (sj N₂ j)).reg := by
    rw [n3' lR1 (by simp), n2' lR1 (by simp), r1]
  have eR2 : c₃.nreg lR2 = (N₂.arc (sj N₂ (succP N₂.arcs.length j))).reg := by
    rw [n3' lR2 (by simp), n2' lR2 (by simp), r2]
  rw [eA, eE, eK1, eSE, eSH, eEE, eEH, eR0, eR1, eR2] at v4R
  -- the key tests
  have hS : (N₂.arc (sj N₂ j)).s.edge = c.nreg fE ∧
      nhgt (chainModel J.right) (Qof P) (N₂.arc (sj N₂ j)).s = 0 ↔
      sk (chainModel J.right) (Qof P) N₂ j = c.nreg fE :=
    (key_eq_nat_iff pps (c.nreg fE)).symm
  have hE : (N₂.arc (sj N₂ j)).e.edge = c.nreg fE ∧
      nhgt (chainModel J.right) (Qof P) (N₂.arc (sj N₂ j)).e = 0 ↔
      ek (chainModel J.right) (Qof P) N₂ j = c.nreg fE :=
    (key_eq_nat_iff ppe (c.nreg fE)).symm
  have hjP := OracleQ.predP_lt hj
  have hjN := OracleQ.succP_lt hj
  refine ⟨?_, fun h0 => ?_, fun h1 => ?_, ?_, ?_, ?_⟩
  · rw [v4R]
    split_ifs
    · exact (arc_regOf hNF hjP).1
    · exact (arc_regOf hNF hj).1
    · exact (arc_regOf hNF hjN).1
    · exact (arc_regOf hNF hj).1
  · rw [v4R, ite_eq_left (by omega)]
    split_ifs with h
    · exact face_before_eq hP₂ hNF hfe hj (hS.1 h)
    · exact face_before_ne hP₂ hNF hfe hj hl1 hl2 (fun h' => h (hS.2 h'))
  · rw [v4R, ite_eq_right (by omega)]
    split_ifs with h
    · exact face_after_eq hP₂ hNF hfe hj (hE.1 h)
    · exact face_after_ne hP₂ hNF hfe hj hl1 hl2 (fun h' => h (hE.2 h'))
  · intro a ha
    rw [hm4, hm3 a (by omega), hm2 a (by omega), hm1]
  · rw [k4 ALLOC (by unfold ALLOC fR sw; norm_num)]; omega
  · intro r hr hFR hra
    have hout' : ¬ (sw 700 ≤ r ∧ r < sw 2200) := fun h => hFR (Or.inl h)
    unfold sw at hout'
    have hout : r < sw 1102 ∨ sw 1203 < r := by unfold sw; omega
    have hrR : r ≠ fR := fun h => hFR (Or.inr (Or.inl h))
    have h1 : r ≠ fEH := fun h => by subst h; unfold fEH sw at hout'; omega
    have h2 : r ≠ fSH := fun h => by subst h; unfold fSH sw at hout'; omega
    have h3 : r ≠ fO := fun h => by subst h; unfold fO sw at hout'; omega
    have h4 : r ≠ fO + 1 := fun h => by subst h; unfold fO sw at hout'; omega
    rw [k4 r hrR, n3 r hr h1 h3 h4 hra, n2 r hr h2 h3 h4 hra]
    exact hk1 r hr hout

end

end SweepEv

end Chazelle.Core
