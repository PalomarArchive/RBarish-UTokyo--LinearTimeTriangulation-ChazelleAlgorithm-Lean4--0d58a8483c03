module

public import Chazelle.Refinement.L41Tree

/-!
# Refinement of Lemma 4.1, part 7: the leaves

* `TableDec P m h T`: the grade table at handle `h` holds the submaps `T g i` (the normal form
  of the entry of chain `i` of grade `g` decodes to `T g i`, for every processed grade `g`);
* `leaves_log`: under the hypotheses of `L41.l41B_exec`, after every run of `l41B` the level
  array of the leaves holds the model's leaves `Alg.leaves T λ a L` (the table submaps of the
  pieces of the greedy cover).
-/

namespace Chazelle.Refinement

open Machine Machine.Stmt Programs Chazelle Chazelle.Core Chazelle.Core.L41 Chazelle.Merge

@[expose] public section

/-- **The grade table at `h` holds the submaps `T`**: the normal form of the entry of chain `i`
of grade `g < m h` (at `m (m (h + 2) + g) + 3 i + 1`) decodes to `T g i` for the chain
`⟨Q, gradeStart g i, gradeLen n g i⟩`. -/
def TableDec (P : Polygon) (m : ℕ → ℕ) (h : ℕ) (T : ℕ → ℕ → Set (Set Point)) : Prop :=
  ∀ g i, g < m h → i < gradeCount P.n g →
    NodeD P m (m (m (m (h + 2) + g) + 3 * i + 1)) (gradeStart g i) (gradeLen P.n g i) (T g i)

theorem noHook_coverS : NoHook coverS := NoHook.of_hookFreeB (by decide)
theorem noHook_baseB : NoHook baseB := NoHook.of_hookFreeB (by decide)
theorem noHook_l0S : NoHook l0S := NoHook.of_hookFreeB (by decide)
theorem noHook_l41A : NoHook l41A := NoHook.of_hookFreeB (by decide)
theorem noHook_l41B : NoHook l41B := NoHook.of_hookFreeB (by decide)
theorem noHook_epiB : NoHook epiB := NoHook.of_hookFreeB (by decide)

section proofs

variable {P : Polygon} {W : ℕ}

set_option maxHeartbeats 32000000 in
/-- **The leaves hold the table submaps.** -/
theorem leaves_log {O : OracleIface} (hG : GoodEnv P) (hWh : hostWords P.n ≤ W)
    {c c5 : Config} (hw5 : WordsBounded W c5) {A h a L lam : ℕ}
    (hR : Robust A c.nmem fun m' => GradeRaw O P m' h A) (hlΛ : lam ≤ c.nmem h) (h7 : 7 ≤ lam)
    (han : a + L + 1 ≤ P.n) (hL1 : 2 ^ (lam - 1) < L) (hL2 : L ≤ 2 ^ lam)
    (m5c : ∀ x, x < A → c5.nmem x = c.nmem x)
    (h5A : c5.nreg ALLOC = A + 7) (s10 : c5.nreg 160010 = a) (s11 : c5.nreg 160011 = a + L)
    (s14 : c5.nreg 160014 = 0) (s15 : c5.nreg 160015 = A + 7)
    (s20 : c5.nreg 160020 = c.nmem (h + 3)) (s21 : c5.nreg 160021 = c.nmem (h + 1) + 2)
    (s22 : c5.nreg 160022 = c.nmem (h + 2)) (s24 : c5.nreg 160024 = 1)
    (s26 : c5.nreg 160026 = lam) (s27 : c5.nreg 160027 = A) (s81 : c5.nreg 160081 = 5)
    (s82 : c5.nreg 160082 = 6) (s87 : c5.nreg 160087 = 8)
    (hbud : A + 40 * lam ^ 2 + 160 * lam + 11 * (cover lam (a + L) a).length + 30 ≤ W)
    {T : ℕ → ℕ → Set (Set Point)} (hT : TableDec P c.nmem h T)
    {R : Config → Config → ℕ → Prop} {c8 : Config} {k : ℕ} {Lg : List Call}
    (e : ExecH P W R l41B c5 c8 k Lg) :
    LevelD P c8.nmem (A + 7 + 6 * (cover lam (a + L) a).length) (leafShp lam (a + L) a)
      (Alg.leaves T lam a L) := by
  have hAl : ALLOC = 9999 := rfl
  have hn3 : 3 ≤ P.n := hG.1.1
  have hWn' : 128 * P.n + 3 ≤ W := by unfold hostWords at hWh; omega
  have hRaw := hR.holds
  have hΛ : 1 ≤ c.nmem h := by omega
  obtain ⟨t0, t1, t2, t3, tS0, tS1, tS1lt, tpow, thalf, tent⟩ := tab_lt hR (by omega) hΛ
  obtain ⟨S, hS⟩ : ∃ S, c.nmem (h + 1) = S := ⟨_, rfl⟩
  obtain ⟨TT, hTT⟩ : ∃ TT, c.nmem (h + 2) = TT := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, c.nmem (h + 3) = D := ⟨_, rfl⟩
  rw [hS] at tS0 tS1 tS1lt tpow s21
  rw [hD] at thalf s20
  rw [hTT] at tent s22
  have hltg : lam ≤ topGrade P.n + 1 := by have := hRaw.1; omega
  have hpl : 2 ^ lam = 2 * 2 ^ (lam - 1) := by rw [← pow_succ']; congr 1; omega
  have hj2l : (cover lam (a + L) a).length ≤ 2 * lam := cover_length_le (by omega) (by omega)
  -- invert `l41B`
  unfold l41B at e
  obtain ⟨c6, k6, kr6, L6, Lr6, x6, y6, -, -⟩ := e.seqInv
  obtain ⟨c7, k7, k8, L7, L8, x7, x8, -, -⟩ := y6.seqInv
  obtain ⟨e6, -⟩ := ExecH.closedExec noHook_coverS x6
  obtain ⟨e7, -⟩ := ExecH.closedExec noHook_baseB x7
  obtain ⟨e8, -⟩ := ExecH.closedExec noHook_l0S x8
  -- 6. the cover
  have hCR : CovRegs c5 lam (a + L) D (S + 2) TT A := ⟨s11, s26, s24, s20, s21, s22, s27⟩
  have hent5 : ∀ g, g ≤ lam - 1 → ∀ i, (i + 1) * 2 ^ g ≤ a + L →
      c5.nmem (TT + g) + 3 * i + 1 < A + 7 ∧ c5.nmem (c5.nmem (TT + g) + 3 * i) + 4 < A + 7 := by
    intro g hg i hi
    have hgΛ : g < c.nmem h := by omega
    have hpos : 0 < 2 ^ g := by positivity
    have hic : i < gradeCount P.n g := by
      unfold gradeCount
      have : i * 2 ^ g ≤ P.n - 2 := by
        have := Nat.one_le_two_pow (n := g)
        have e : (i + 1) * 2 ^ g = i * 2 ^ g + 2 ^ g := by ring
        omega
      have := (Nat.le_div_iff_mul_le hpos).mpr this
      omega
    obtain ⟨eT, eO, -, -⟩ := tent g i hgΛ hic
    obtain ⟨-, -, -, -, hwf, -⟩ := hRaw.2.2.2 g i hgΛ hic
    rw [hTT] at hwf
    have := hwf.1
    rw [m5c _ eT, m5c _ (by omega)]
    omega
  have hCT : CovTab c5.nmem lam (a + L) D (S + 2) TT (A + 7) W :=
    ⟨fun y hy => by rw [m5c _ (thalf y (by omega)).2]; exact (thalf y (by omega)).1,
      fun i hi => by
        rw [m5c _ (tpow i (by omega)).2.2.1]
        exact (tpow i (by omega)).1,
      by have := (thalf (a + L) (by omega)).2; omega,
      by have := (tpow lam hltg).2.2.1; omega,
      by have := (tent (lam - 1) 0 (by omega) (Nat.succ_pos _)).1; omega, hent5,
      by omega, by nlinarith⟩
  obtain ⟨c6', k6', e6', -, hw6, h614, h615, hrec, hm65, fr6, -, -, -⟩ :=
    coverS_exec (P := P) hw5 hCR hCT (by omega) s10 (by omega) (by omega) s14 s15
  obtain ⟨rfl, -⟩ := e6.det e6'
  set j := (cover lam (a + L) a).length with hj
  -- 7. the base of the leaves
  obtain ⟨c7', k7', e7', -, hw7, -, fr7, hm7, -, -, -⟩ := baseB_exec (P := P) hw6
  obtain ⟨rfl, -⟩ := e7.det e7'
  have c75 : ∀ r, r ≠ 160066 → ¬ CovRG r → c7.nreg r = c5.nreg r := fun r a1 a2 => by
    rw [fr7 r a1, fr6 r a2]
  have c7A : c7.nreg ALLOC = A + 7 := by
    rw [c75 _ (by rw [hAl]; decide) (by rw [hAl]; unfold CovRG AscRG; decide)]; exact h5A
  -- 8. the level array of the leaves
  obtain ⟨c8', k8', e8', -, -, -, -, hent8, hm87, -, -, -, -⟩ :=
    l0S_exec (P := P) hw7 c7A (by rw [fr7 _ (by decide)]; exact h615)
      (by rw [fr7 _ (by decide)]; exact h614)
      (by rw [c75 _ (by decide) (by unfold CovRG AscRG; decide)]; exact s24)
      (by rw [c75 _ (by decide) (by unfold CovRG AscRG; decide)]; exact s81)
      (by rw [c75 _ (by decide) (by unfold CovRG AscRG; decide)]; exact s82)
      (by rw [c75 _ (by decide) (by unfold CovRG AscRG; decide)]; exact s87)
      (by nlinarith)
  obtain ⟨rfl, -⟩ := e8.det e8'
  have m86 : ∀ x, x < A + 7 + 6 * j → c8.nmem x = c6.nmem x := fun x hx => by
    rw [hm87 x (Or.inl hx), hm7]
  have m65 : ∀ x, x < A + 7 → c6.nmem x = c5.nmem x := fun x hx => hm65 x (Or.inl hx)
  have m8c : ∀ x, x < A → c8.nmem x = c.nmem x := fun x hx => by
    rw [m86 x (by omega), m65 x (by omega), m5c x hx]
  -- the leaves
  intro k hk
  rw [leafShp_length] at hk
  unfold leafShp
  rw [nd_map_of_lt hk, ndA_leaves hk]
  have hmem0 : (cover lam (a + L) a).getD k (0, 0) ∈ cover lam (a + L) a := by
    rw [List.getD_eq_getElem _ _ hk]; exact List.getElem_mem hk
  set q := (cover lam (a + L) a).getD k (0, 0) with hq
  obtain ⟨hg, hdvd, hax, hxb⟩ := mem_cover (lam := lam) (b := a + L) a q hmem0
  set g := q.1 with hgdef
  set x := q.2 with hxdef
  obtain ⟨i, hi⟩ := hdvd
  have hpos : 0 < 2 ^ g := by positivity
  have hxi : x / 2 ^ g = i := by rw [hi, Nat.mul_div_cancel_left _ hpos]
  have hgΛ : g < c.nmem h := by omega
  have hic : i < gradeCount P.n g := by
    unfold gradeCount
    have : i * 2 ^ g ≤ P.n - 2 := by
      have := Nat.one_le_two_pow (n := g); rw [hi] at hxb; rw [mul_comm]; omega
    have := (Nat.le_div_iff_mul_le hpos).mpr this
    omega
  obtain ⟨-, -, N, -, hwf, -, -, -, -, -, hN, -⟩ := hRaw.2.2.2 g i hgΛ hic
  obtain ⟨hTg, -, -, -⟩ := tent g i hgΛ hic
  have hs : gradeStart g i = x := by unfold gradeStart; rw [hi]; ring
  have hm : gradeLen P.n g i = 2 ^ g := by
    unfold gradeLen
    have : x + 2 ^ g ≤ P.n - 1 := by omega
    rw [hi] at this
    apply min_eq_left; rw [mul_comm]; omega
  -- the NF word of leaf `k`
  have hf : c8.nmem (A + 7 + 6 * j + 2 * k + 1) = c.nmem (c.nmem (TT + g) + 3 * i + 1) := by
    obtain ⟨-, -, r5⟩ := hrec k hk
    have hR3 := (tent g i hgΛ hic).2.1
    rw [(hent8 k hk).2, hm7, r5, hxi, m5c _ hTg, m5c _ (by omega)]
  have h0 := hT g i hgΛ hic
  rw [hTT, hs, hm] at h0
  rw [hTT] at hN
  show NodeD P c8.nmem (c8.nmem (A + 7 + 6 * j + 2 * k + 1)) x (2 ^ g) (T g (x / 2 ^ g))
  rw [hf, hxi]
  exact NodeD.agree hN h0 m8c

end proofs

end

end Chazelle.Refinement
