module

public import Chazelle.Core.SignKernelRam

/-!
# The sign kernel (WP-A): `SignKernelSpec`

The kernel `SignK.signProg` (at most `230` steps, writing only band `bSign`):

1. `prelude`: constants;
2. `loadPt` three times: the homogeneous representation `symRep P sᵢ` of each symbolic point
   (`x = (x₀ + ε x₁) / (d₀ + ε d₁)` with eventually positive denominator, `y = y₀ + ε y₁`),
   read from the input `P` by `readX`/`readY`;
3. `polyStmt`: the coefficient lists `xPoly`, `yPoly`, `dPoly` (at most degree `4` in `ε`);
4. `selStmt`: the list of the requested test;
5. `lexStmt`: its lexicographic sign (lowest nonzero coefficient);
6. `finStmt`: the positivity bit for tests `0, 1, 2`, the zero bit for test `3`.

Correctness (`SignK.signTest_iff_lex`): by stability (`StableAt`, from `GoodShear` at
`epsOf P`) the truth value of a test in `Qof P` equals its value for all smaller `ε > 0`, which
for small `ε` is the lexicographic sign of the coefficient list.
-/

namespace Chazelle.Core

namespace SignK

open Machine Machine.Stmt Programs

@[expose] public section

/-! ## Write sets of the stages -/

/-- Registers written by `prelude`. -/
def Bpre (r : ℕ) : Bool := decide (10020 ≤ r ∧ r < 10024)
/-- Registers written by `loadPt _ ob`. -/
def Bload (ob r : ℕ) : Bool := decide (10040 ≤ r ∧ r < 10051) || decide (ob ≤ r ∧ r < ob + 6)
/-- Registers written by `polyStmt`. -/
def Bpoly (r : ℕ) : Bool := decide (10200 ≤ r ∧ r < 10302)
/-- Registers written by `selStmt`. -/
def Bsel (r : ℕ) : Bool := decide (10400 ≤ r ∧ r < 10405)
/-- Registers written by `lexStmt`. -/
def Blex (r : ℕ) : Bool := decide (10410 ≤ r ∧ r < 10412)
/-- Band `1` (`bSign`). -/
def Bband (r : ℕ) : Bool := decide (r / 10000 = 1)

/-- **The sign kernel.** -/
def signProg : Stmt :=
  .seq prelude (.seq (loadPt 10000 10100) (.seq (loadPt 10003 10110) (.seq (loadPt 10006 10120)
    (.seq polyStmt (.seq selStmt
      (.seq (lexStmt 10020 10410 10411 [10400, 10401, 10402, 10403, 10404]) finStmt))))))

/-- A symbolic point is determined by its registers. -/
theorem symPtIn_unique {c : Config} {r : ℕ} {s s' : SymPt} (h : SymPtIn c r s)
    (h' : SymPtIn c r s') : s = s' := by
  cases s with
  | vtx i =>
    cases s' with
    | vtx i' => simp only [SymPtIn] at h h'; rw [← h.2, ← h'.2]
    | onEdge e' h'' => simp only [SymPtIn] at h h'; omega
  | onEdge e hh =>
    cases s' with
    | vtx i' => simp only [SymPtIn] at h h'; omega
    | onEdge e' h'' => simp only [SymPtIn] at h h'; rw [← h.2.1, ← h'.2.1, ← h.2.2, ← h'.2.2]

/-- A symbolic point in registers survives when its three registers do. -/
theorem symPtIn_of_eq {c c' : Config} {r : ℕ} {s : SymPt} (h : SymPtIn c r s)
    (he : ∀ j, r ≤ j → j < r + 3 → c'.nreg j = c.nreg j) : SymPtIn c' r s := by
  cases s with
  | vtx i =>
    exact ⟨(he r le_rfl (by omega)).trans h.1, (he (r + 1) (by omega) (by omega)).trans h.2⟩
  | onEdge e hh =>
    exact ⟨(he r le_rfl (by omega)).trans h.1, (he (r + 1) (by omega) (by omega)).trans h.2.1,
      (he (r + 2) (by omega) (by omega)).trans h.2.2⟩

/-- A representation in registers survives when its six registers do. -/
theorem repAt_of_eq {c c' : Config} {ob : ℕ} {r : Rep} (h : RepAt c ob r)
    (he : ∀ j, ob ≤ j → j < ob + 6 → c'.rreg j = c.rreg j) : RepAt c' ob r :=
  ⟨(he ob le_rfl (by omega)).trans h.1, (he (ob + 1) (by omega) (by omega)).trans h.2.1,
    (he (ob + 2) (by omega) (by omega)).trans h.2.2.1,
    (he (ob + 3) (by omega) (by omega)).trans h.2.2.2.1,
    (he (ob + 4) (by omega) (by omega)).trans h.2.2.2.2.1,
    (he (ob + 5) (by omega) (by omega)).trans h.2.2.2.2.2⟩

end

end SignK

open SignK Machine Programs in
/-- **WP-A: the sign kernel meets its specification** (`230` steps). -/
public theorem signKernel : SignKernelSpec := by
  refine ⟨signProg, 230, ?_⟩
  rintro P W c hw ⟨hG, hW, hop, s₁, s₂, s₃, hl₁, hl₂, hl₃, hi₁, hi₂, hi₃⟩ -
  have r9 : rd c bSign 9 = c.nreg 10009 := rfl
  have r10 : ∀ c' : Config, rd c' bSign 10 = c'.nreg 10010 := fun _ => rfl
  have b0 : bandReg bSign 0 = 10000 := rfl
  have b3 : bandReg bSign 3 = 10003 := rfl
  have b6 : bandReg bSign 6 = 10006 := rfl
  rw [r9] at hop
  rw [b0] at hi₁
  rw [b3] at hi₂
  rw [b6] at hi₃
  have hW' : P.n ≤ W := by omega
  -- the prelude
  obtain ⟨c1, k1, e1, hk1, p1n, p11, p12, p13, p1z⟩ := prelude_spec (P := P) c hw hW
  have f1 := exec_frameB e1 (B := Bpre) (by decide)
  -- the three points
  obtain ⟨c2, k2, e2, hk2, hr1⟩ := loadPt_spec 10000 10100 (Or.inl ⟨rfl, rfl⟩) c1 e1.wb_right
    p1n p11 p1z hW' s₁ hl₁
    (symPtIn_of_eq hi₁ fun j h1 h2 => f1.1 j (by simp [Bpre]; omega))
  have f2 := exec_frameB e2 (B := Bload 10100) (by decide)
  obtain ⟨c3, k3, e3, hk3, hr2⟩ := loadPt_spec 10003 10110 (Or.inr (Or.inl ⟨rfl, rfl⟩)) c2
    e2.wb_right ((f2.1 _ (by decide)).trans p1n) ((f2.1 _ (by decide)).trans p11)
    ((f2.2.1 _ (by decide)).trans p1z) hW' s₂ hl₂
    (symPtIn_of_eq hi₂ fun j h1 h2 =>
      (f2.1 j (by simp [Bload]; omega)).trans (f1.1 j (by simp [Bpre]; omega)))
  have f3 := exec_frameB e3 (B := Bload 10110) (by decide)
  obtain ⟨c4, k4, e4, hk4, hr3⟩ := loadPt_spec 10006 10120 (Or.inr (Or.inr ⟨rfl, rfl⟩)) c3
    e3.wb_right ((f3.1 _ (by decide)).trans ((f2.1 _ (by decide)).trans p1n))
    ((f3.1 _ (by decide)).trans ((f2.1 _ (by decide)).trans p11))
    ((f3.2.1 _ (by decide)).trans ((f2.2.1 _ (by decide)).trans p1z)) hW' s₃ hl₃
    (symPtIn_of_eq hi₃ fun j h1 h2 =>
      (f3.1 j (by simp [Bload]; omega)).trans
        ((f2.1 j (by simp [Bload]; omega)).trans (f1.1 j (by simp [Bpre]; omega))))
  have f4 := exec_frameB e4 (B := Bload 10120) (by decide)
  -- the coefficient lists
  obtain ⟨c5, k5, e5, hk5, hx, hy, hd⟩ := polyStmt_spec (P := P) c4 e4.wb_right
    (repAt_of_eq hr1 fun j h1 h2 =>
      (f4.2.1 j (by simp [Bload]; omega)).trans (f3.2.1 j (by simp [Bload]; omega)))
    (repAt_of_eq hr2 fun j h1 h2 => f4.2.1 j (by simp [Bload]; omega)) hr3
  have f5 := exec_frameB e5 (B := Bpoly) (by decide)
  -- preserved constants
  have n21 : c5.nreg 10021 = 1 := (f5.1 _ (by decide)).trans ((f4.1 _ (by decide)).trans
    ((f3.1 _ (by decide)).trans ((f2.1 _ (by decide)).trans p11)))
  have n22 : c5.nreg 10022 = 2 := (f5.1 _ (by decide)).trans ((f4.1 _ (by decide)).trans
    ((f3.1 _ (by decide)).trans ((f2.1 _ (by decide)).trans p12)))
  have n23 : c5.nreg 10023 = 3 := (f5.1 _ (by decide)).trans ((f4.1 _ (by decide)).trans
    ((f3.1 _ (by decide)).trans ((f2.1 _ (by decide)).trans p13)))
  have z5 : c5.rreg 10020 = 0 := (f5.2.1 _ (by decide)).trans ((f4.2.1 _ (by decide)).trans
    ((f3.2.1 _ (by decide)).trans ((f2.2.1 _ (by decide)).trans p1z)))
  have o5 : c5.nreg 10009 = c.nreg 10009 := (f5.1 _ (by decide)).trans ((f4.1 _ (by decide)).trans
    ((f3.1 _ (by decide)).trans ((f2.1 _ (by decide)).trans (f1.1 _ (by decide)))))
  -- selection, sign, output bit
  obtain ⟨c6, k6, e6, hk6, hsel⟩ := selStmt_spec (P := P) c5 e5.wb_right n21 n22 hx hy hd
  have f6 := exec_frameB e6 (B := Bsel) (by decide)
  obtain ⟨c7, k7, e7, hk7, hb1, hb2, hpos, hzero⟩ :=
    lexStmt_spec (P := P) 10020 10410 10411 (by decide) (by omega)
      [10400, 10401, 10402, 10403, 10404] c6 e6.wb_right ((f6.2.1 _ (by decide)).trans z5)
  have f7 := exec_frameB e7 (B := Blex) (by decide)
  obtain ⟨c8, k8, e8, hk8, hf1, hf2⟩ := finStmt_spec (P := P) c7 e7.wb_right
    ((f7.1 _ (by decide)).trans ((f6.1 _ (by decide)).trans n23))
  have o7 : c7.nreg 10009 = c.nreg 10009 :=
    (f7.1 _ (by decide)).trans ((f6.1 _ (by decide)).trans o5)
  rw [o7] at hf1 hf2
  rw [hsel, o5] at hpos hzero
  have ex := e1.seq (e2.seq (e3.seq (e4.seq (e5.seq (e6.seq (e7.seq e8))))))
  have fb := exec_frameB ex (B := Bband) (by decide)
  refine ⟨c8, _, ex, by simp only [List.length_cons, List.length_nil] at hk7; show _ ≤ 230; omega,
    ⟨?_, ?_⟩, ?_⟩
  · rw [r10]
    by_cases h : c.nreg 10009 < 3
    · rw [hf1 h]; exact hb1
    · rw [hf2 h]; exact hb2
  · intro s₁' s₂' s₃' h₁' h₂' h₃'
    rw [b0] at h₁'
    rw [b3] at h₂'
    rw [b6] at h₃'
    obtain rfl := symPtIn_unique hi₁ h₁'
    obtain rfl := symPtIn_unique hi₂ h₂'
    obtain rfl := symPtIn_unique hi₃ h₃'
    rw [r10, r9]
    have hm := signTest_iff_lex P hG.2 s₁ s₂ s₃ hl₁ hl₂ hl₃ (c.nreg 10009)
    by_cases h : c.nreg 10009 < 3
    · rw [hf1 h, hpos, hm.1 h]
    · rw [hf2 h, hzero, hm.2 (by omega)]
  · refine ⟨fun r hr _ => fb.1 r ?_, fun r hr => fb.2.1 r ?_, fun a _ => by rw [fb.2.2.1],
      fun a _ => by rw [fb.2.2.2.1], fb.2.2.2.2, ?_, ?_⟩
    · simpa [Bband, bandOf, bSign] using hr
    · simpa [Bband, bandOf, bSign] using hr
    · exact (fb.1 ALLOC (by decide)).ge
    · exact (fb.1 ALLOC (by decide)).le.trans (Nat.le_add_right _ _)

end Chazelle.Core
