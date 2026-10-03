module

public import Chazelle.Refinement.DownRestLoc
public import Chazelle.Core.DownPhaseDrvDMain
public import Chazelle.Core.DownPhaseDrvLTMain
public import Chazelle.Refinement.DownTrans
public import Chazelle.Core.DownPhaseDrvRLvC

/-!
# Refinement, down phase: the restoration rounds keep the added chords local

The contract of the restoration rounds (`DrvR.RoundsSpec`, proved by `DrvD.roundsSpec_of`) says
that the family grows, with degree `≤ 4`; it does not say *where* chords are added.  Here, by
determinism against the steps of `DrvD.round_step` and `DrvD.roundsSpec_of`:

* `round_det`: one round keeps `RestInv` (`DownRestLoc`) relative to any base family `S₀`: the
  new chords of the round (`Restore.NewOK … 4`) split regions with more than `4` exit chords;
* `rounds_det`: so do all rounds, from the family on entry;
* **`RoundMeetsL`**: `RoundMeets` with the locality of the added chords
  (`RestLocal M (famOf L) (famOf L')` for the states `(L, E)` on entry and `(L', E')` on exit);
  **`roundMeetsL_of`**: the rounds `roundsS sF sB` meet it (with the constant of
  `DrvD.roundsSpec_of`).
-/

namespace Chazelle.Refinement

open Machine Chazelle Chazelle.Core Machine.Stmt Programs SignK BuildRam DrvD
open SortL (seg)
open BuildRegions (famOf)

@[expose] public section

/-- The level state is determined by the configuration. -/
theorem stateAt_eq {P : Polygon} {c : Config} {L L' : List (ℕ × ℕ × ℕ)} {E E' : List ℕ}
    (h : DrvR.StateAt P c L E) (h' : DrvR.StateAt P c L' E') : L = L' ∧ E = E' := by
  obtain ⟨-, -, hK, -, hLa, -, hEa, -, -, -, -⟩ := h
  obtain ⟨-, -, hK', -, hLa', -, hEa', -, -, -, -⟩ := h'
  have hLL : L = L' := BuildNF.chordListAt_unique hLa.holds hLa'.holds (by rw [← hK, hK'])
  subst hLL
  exact ⟨rfl, hEa.holds.symm.trans hEa'.holds⟩

/-- The chords of `L ++ newL.map snd`. -/
theorem famOf_append_new (M : Model) (Q : Polygon) (L : List (ℕ × ℕ × ℕ))
    (newL : List (ℕ × (ℕ × ℕ × ℕ))) :
    famOf M Q (L ++ newL.map Prod.snd) = famOf M Q L ∪ Restore.newSet M Q newL := by
  ext x
  simp only [famOf, Restore.newSet, Set.mem_setOf_eq, Set.mem_union, List.mem_append,
    List.mem_map]
  constructor
  · rintro ⟨y, hy | ⟨p, hp, rfl⟩, rfl⟩
    · exact Or.inl ⟨y, hy, rfl⟩
    · exact Or.inr ⟨p, hp, rfl⟩
  · rintro (⟨y, hy, rfl⟩ | ⟨p, hp, rfl⟩)
    · exact ⟨y, Or.inl hy, rfl⟩
    · exact ⟨p.2, Or.inr ⟨p, hp, rfl⟩, rfl⟩

set_option maxHeartbeats 32000000 in
/-- **One round, by determinism**: every run of `roundBody` from the state after `t < d₀` rounds
reaches the state after `t + 1` rounds, and keeps `RestInv` relative to any base family. -/
theorem round_det {E : DEnv} (hE : DGood E) {t : ℕ} {c : Config} (hI : RInv E t c)
    (ht : t < E.d0) {c' : Config} {k : ℕ} (e : Exec E.P E.W (roundBody E.sF E.sB) c c' k) :
    RInv E (t + 1) c' ∧
      ∀ (S₀ : Set (Set Point)) (L₁ L₁' : List (ℕ × ℕ × ℕ)) (E₁ E₁' : List ℕ),
        DrvR.StateAt E.P c L₁ E₁ → DrvR.StateAt E.P c' L₁' E₁' →
        RestInv E.M S₀ (famOf E.M E.Q L₁) → RestInv E.M S₀ (famOf E.M E.Q L₁') := by
  have hI' : RInv E (t + 1) c' := by
    obtain ⟨c₀, k₀, e₀, I₀, -, -⟩ := round_step hE hI ht
    obtain ⟨hc, -⟩ := e₀.det e
    exact hc ▸ I₀
  refine ⟨hI', ?_⟩
  obtain ⟨L, Ev, hSt, hsub, hdeg, hsg, hcnt⟩ := hI.state
  have hSt' := hSt
  obtain ⟨hD6, hDa, hK, hLb, hLa, hEb, hEa, hok, hperm, hsort, hNW⟩ := hSt'
  simp only [rd, bandReg, bDownDrv, Nat.reduceMul, Nat.reduceAdd] at hD6 hDa hK hLb hLa hEb hEa hNW
  have hGM : GoodModel E.M := Or.inr ⟨E.Q, (shearInvariance (epsOf E.P) E.P).1 hE.hG.1, rfl⟩
  obtain ⟨hNF, -, -⟩ := BuildNF.isNF_goodModel hGM hok hperm hsort
  obtain ⟨reg, hRC, hCS, hAO, hRO, -⟩ := hNF.2.2.2
  have hregs : Restore.NFRegs E.M E.Q (BuildNF.buildNF E.M E.Q L Ev) reg := ⟨hRC, hCS, hAO, hRO⟩
  set B₀ := c.nreg ALLOC with hB₀
  set R := L.length + 1 with hR
  have hElen : Ev.length = 2 * L.length := by rw [hperm.length_eq, List.length_range]
  have hRKc : R ≤ E.Kc := by
    unfold DEnv.Kc
    have : 2 ^ t ≤ 2 ^ E.d0 := Nat.pow_le_pow_right (by norm_num) ht.le
    calc R ≤ 2 ^ t * (E.K₀ + 1) := hcnt
      _ ≤ 2 ^ E.d0 * (E.K₀ + 1) := Nat.mul_le_mul_right _ this
  have hroom : B₀ + E.Br + 2 ≤ E.W := by
    have := hI.room
    have : E.Br + 2 ≤ (E.d0 - t) * (E.Br + 2) := Nat.le_mul_of_pos_left _ (by omega)
    omega
  -- 1. header, reservation, set-up
  obtain ⟨c₃, k₃, e₃, hgood, RF₃, hk₃, A₃, K3, m₃⟩ := round_A hE hI ht hSt hdeg hsg hcnt hregs
  set E' := renvOf E L Ev reg B₀ (c.nreg 210005) with hE'
  have hBK : E'.BK = B₀ + 3 * R := rfl
  have hR' : E'.R = R := rfl
  -- 2. the region loop
  obtain ⟨c₄, k₄, newL, e₄, I₄, h30, RF₄, hk₄⟩ := reg_exec hgood
  have hnew : Restore.NewOK E.M E.Q (BuildNF.buildNF E.M E.Q L Ev) reg 4 newL := by
    refine ⟨?_, I₄.hgood⟩
    have := I₄.hfst
    rw [h30, ← E'.nRegions_N] at this
    exact this
  have hnewR : newL.length ≤ R := by
    have := congrArg List.length hnew.fst
    rw [List.length_map] at this
    rw [this]
    refine (Restore.highList_length_le _ _ _).trans ?_
    simp [NF.nRegions, BuildNF.buildNF, hR]
  obtain ⟨hok', hbkA, hmono, hbcnt⟩ := round_ok hGM hok hperm hsort hregs hnew I₄.hbk
  rw [List.length_map] at hbkA hmono hbcnt
  have w₄ := I₄.wb
  have F4 : ∀ q, (210000 ≤ q ∧ q < 216012) ∨ (216060 ≤ q ∧ q < 220000) → c₄.nreg q = c.nreg q :=
    fun q hq => (I₄.regs q (by unfold FixR; omega)).trans (K3 q (by omega))
  -- 3. the arguments of the splice
  obtain ⟨c₅, k₅, e₅, hk₅, s20, s21, s22, s23, s24, f₅⟩ := splArgs_exec (P := E.P) c₄ w₄
  have w₅ := e₅.wb_right
  have g₅ : ∀ q, ¬ (210020 ≤ q ∧ q ≤ 210024) → c₅.nreg q = c₄.nreg q := fun q hq =>
    f₅.1 q (by simpa using hq)
  have m₅ : c₅.nmem = c₄.nmem := f₅.2.2.1
  have A₄ : B₀ + 5 * R ≤ c₄.nreg ALLOC := by rw [← A₃]; exact RF₄.2.2.2.2.2.1
  have A₅ : c₅.nreg ALLOC = c₄.nreg ALLOC := g₅ _ (by unfold ALLOC; omega)
  have F5 : ∀ q, (210000 ≤ q ∧ q < 216012) ∨ (216060 ≤ q ∧ q < 220000) →
      ¬ (210020 ≤ q ∧ q ≤ 210024) → c₅.nreg q = c.nreg q := fun q hq hq' =>
    (g₅ q hq').trans (F4 q hq)
  have r1 : c₅.nreg 210001 = E.MD := by
    rw [F5 _ (Or.inl ⟨by norm_num, by norm_num⟩) (by norm_num), hI.r001]
  have r2 : c₅.nreg 210002 = c.nreg 210002 := F5 _ (Or.inl ⟨by norm_num, by norm_num⟩) (by norm_num)
  have r3 : c₅.nreg 210003 = L.length := by
    rw [F5 _ (Or.inl ⟨by norm_num, by norm_num⟩) (by norm_num), hK]
  have r4 : c₅.nreg 210004 = c.nreg 210004 := F5 _ (Or.inl ⟨by norm_num, by norm_num⟩) (by norm_num)
  have r20 : c₅.nreg 210020 = B₀ := by
    rw [s20, I₄.regs _ (Or.inl ⟨by norm_num, by norm_num⟩)]; exact hgood.r18
  have r21 : c₅.nreg 210021 = newL.length := by rw [s21, I₄.cnt]
  have r22 : c₅.nreg 210022 = B₀ + 3 * R := by
    rw [s22, I₄.regs _ (Or.inl ⟨by norm_num, by norm_num⟩)]; exact hgood.r19
  have r23 : c₅.nreg 210023 = (BuildNF.buildNF E.M E.Q L Ev).arcs.length := by
    rw [s23, I₄.regs _ (Or.inl ⟨by norm_num, by norm_num⟩)]; exact hgood.r17
  have r24 : c₅.nreg 210024 = 2 := by
    rw [s24, F4 _ (Or.inl ⟨by norm_num, by norm_num⟩), hI.r05]
  -- the memory below `B₀`
  have low5 : ∀ a, a < B₀ → c₅.nmem a = c.nmem a := fun a ha => by
    rw [m₅, I₄.low a ha, m₃]
  have hA0B : E.A₀ ≤ B₀ := hI.alloc
  have agree5 : ∀ a, a < E.A₀ → c₅.nmem a = E.m₀ a := fun a ha =>
    (low5 a (by omega)).trans (hI.low a ha)
  obtain ⟨hMD₅, hwf₅⟩ := Gran.desc_agree' hE.hwf hE.hMD agree5
  -- 4. the splice
  have hAle : (BuildNF.buildNF E.M E.Q L Ev).arcs.length ≤ 2 * L.length + 1 :=
    arcs_length_le hElen
  have hspl : DrvR.splCost E.κB c₅ ≤ 8 * DrvR.κSpl E.κB * R := by
    unfold DrvR.splCost
    simp only [rd, bandReg, bDownDrv, Nat.reduceMul, Nat.reduceAdd]
    rw [r3, r21, r23, r24, clog_two_two]
    have : L.length + newL.length + (BuildNF.buildNF E.M E.Q L Ev).arcs.length + 1 ≤ 4 * R := by
      omega
    calc DrvR.κSpl E.κB * (L.length + newL.length +
          (BuildNF.buildNF E.M E.Q L Ev).arcs.length + 1) * (1 + 1)
        ≤ DrvR.κSpl E.κB * (4 * R) * 2 := by
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ this)
      _ = 8 * DrvR.κSpl E.κB * R := by ring
  have hk4' : k₄ ≤ (E.Bf + 2) * R + 2 := hk₄
  have hA4 : c₄.nreg ALLOC ≤ c₃.nreg ALLOC + k₄ := RF₄.2.2.2.2.2.2
  have hBr : E.Br = 40 + (E.Bf + 10) * E.Kc + 8 * DrvR.κSpl E.κB * E.Kc := rfl
  have hKc1 : (E.Bf + 10) * R ≤ (E.Bf + 10) * E.Kc := Nat.mul_le_mul_left _ hRKc
  have hKc2 : 8 * DrvR.κSpl E.κB * R ≤ 8 * DrvR.κSpl E.κB * E.Kc := Nat.mul_le_mul_left _ hRKc
  have hBfR : (E.Bf + 10) * R = (E.Bf + 2) * R + 8 * R := by ring
  have hroomS : c₅.nreg ALLOC + DrvR.splCost E.κB c₅ ≤ E.W := by
    rw [A₅]
    omega
  obtain ⟨c₆, k₆, e₆, hk₆, ⟨keepS, postS⟩, F₆⟩ := DrvR.splice_meets hE.hB E.P E.W c₅ w₅
    ⟨hE.hG, hE.hWh, by
      show ModelDescWF E.P (c₅.nreg ALLOC) c₅.nmem (c₅.nreg 210001)
      rw [r1]; exact hwf₅.mono (by omega),
      E.M, L, newL.map Prod.snd, Ev, by
      show ModelDescAt c₅.nmem (c₅.nreg 210001) E.Q E.M
      rw [r1]; exact hMD₅, hGM, by show c₅.nreg 210003 = _; exact r3, by
      show c₅.nreg 210002 + 3 * L.length ≤ c₅.nreg ALLOC
      rw [r2]; omega, by
      show ChordListAt c₅.nmem (c₅.nreg 210002) L
      rw [r2]; exact hLa c₅.nmem low5, by
      show c₅.nreg 210021 = _; rw [r21, List.length_map], by
      show c₅.nreg 210020 + 3 * (newL.map Prod.snd).length ≤ c₅.nreg ALLOC
      rw [r20, List.length_map]; omega, by
      show ChordListAt c₅.nmem (c₅.nreg 210020) (newL.map Prod.snd)
      rw [r20, m₅]; exact I₄.list, hok', by
      show c₅.nreg 210004 + 2 * L.length ≤ c₅.nreg ALLOC
      rw [r4]; omega, by
      show seg c₅.nmem (c₅.nreg 210004) (2 * L.length) = Ev
      rw [r4]; exact hEa c₅.nmem low5, hperm, hsort, by
      show c₅.nreg 210022 + 2 * (newL.map Prod.snd).length ≤ c₅.nreg ALLOC
      rw [r22, List.length_map]; omega, fun q hq => by
      show c₅.nmem (c₅.nreg 210022 + q) ≤ c₅.nreg 210023
      rw [r22, r23, m₅, ← hBK]; rw [List.length_map] at hq; exact hbkA q hq, fun q q' hq hq' hb => by
      rw [List.length_map] at hq hq'
      refine hmono q q' hq hq' ?_
      have e1 : DrvR.bkOf c₅ q = c₄.nmem (E'.BK + q) := by
        show c₅.nmem (c₅.nreg 210022 + q) = _; rw [r22, m₅, hBK]
      have e2 : DrvR.bkOf c₅ q' = c₄.nmem (E'.BK + q') := by
        show c₅.nmem (c₅.nreg 210022 + q') = _; rw [r22, m₅, hBK]
      rw [e1, e2] at hb; exact hb, fun b => by
      show DrvR.bcnt (DrvR.bkOf c₅) (2 * (newL.map Prod.snd).length) b ≤ c₅.nreg 210024
      rw [r24, List.length_map]
      have e : DrvR.bkOf c₅ = fun q => c₄.nmem (E'.BK + q) := by
        funext q; show c₅.nmem (c₅.nreg 210022 + q) = _; rw [r22, m₅, hBK]
      rw [e]; exact hbcnt b⟩ hroomS
  have w₆ := e₆.wb_right
  obtain ⟨p3, p2l, p2b, p2, p4l, p4b, pperm, psort, p5l, pNW⟩ := postS E.M L (newL.map Prod.snd)
    (by show ModelDescAt c₅.nmem (c₅.nreg 210001) E.Q E.M; rw [r1]; exact hMD₅)
    (by show c₅.nreg 210003 = _; exact r3)
    (by show ChordListAt c₅.nmem (c₅.nreg 210002) L; rw [r2]; exact hLa c₅.nmem low5)
    (by show c₅.nreg 210021 = _; rw [r21, List.length_map])
    (by show ChordListAt c₅.nmem (c₅.nreg 210020) (newL.map Prod.snd); rw [r20, m₅]; exact I₄.list)
  simp only [rd, bandReg, bDownDrv, Nat.reduceMul, Nat.reduceAdd] at p3 p2l p2b p2 p4l p4b
  simp only [rd, bandReg, bDownDrv, Nat.reduceMul, Nat.reduceAdd] at pperm psort p5l pNW
  have hL'len : (L ++ newL.map Prod.snd).length = L.length + (newL.map Prod.snd).length :=
    List.length_append
  have A₆ : c₅.nreg ALLOC ≤ c₆.nreg ALLOC := F₆.2.2.2.2.2.1
  have mem₆ : ∀ a, a < c₅.nreg ALLOC → c₆.nmem a = c₅.nmem a := F₆.2.2.1
  have K6 : ∀ q, 216000 ≤ q → q < 216012 → c₆.nreg q = c.nreg q := fun q h1 h2 => by
    rw [keepS q (Or.inr (Or.inr ⟨by omega, by omega⟩)), F5 q (Or.inl ⟨by omega, h2⟩) (by omega)]
  -- 5. the counter
  have t10 : c₆.nreg 216010 = t := by rw [K6 _ (by norm_num) (by norm_num), hI.r10]
  have t02 : c₆.nreg 216002 = 1 := by rw [K6 _ (by norm_num) (by norm_num), hI.r02]
  have hk6 : k₆ ≤ 8 * DrvR.κSpl E.κB * R := le_trans hk₆ hspl
  have hA6 : c₆.nreg ALLOC ≤ c₅.nreg ALLOC + k₆ := F₆.2.2.2.2.2.2
  have hk5 : k₅ = 5 := hk₅
  have hA3 : c₃.nreg ALLOC = B₀ + 5 * R := A₃
  obtain ⟨c₇, k₇, e₇, hk₇, v10, f₇⟩ := incr_exec (P := E.P) c₆ w₆ t10 t02
    (by have h1 := w₆.1 216000; rw [K6 _ (by norm_num) (by norm_num), hI.r00] at h1; omega)
  have g₇ : ∀ q, q ≠ 216010 → c₇.nreg q = c₆.nreg q := fun q hq => f₇.1 q (by simpa using hq)
  have m₇ : c₇.nmem = c₆.nmem := f₇.2.2.1
  have A₇ : c₇.nreg ALLOC = c₆.nreg ALLOC := g₇ _ (by unfold ALLOC; omega)
  -- frames
  have RF₄' : Restore.RF DrvR.drvBands E.A₀ c₃ c₄ k₄ := RF.base RF₄ hA0B
  have RF₅ : Restore.RF DrvR.drvBands E.A₀ c₄ c₅ k₅ :=
    rf_of_frameB (fun r hr => by
      simp only [decide_eq_true_eq] at hr
      exact ⟨mem_drvBands (by omega) (by omega), by unfold ALLOC; omega⟩) f₅
  have RF₆ : Restore.RF DrvR.drvBands E.A₀ c₅ c₆ k₆ :=
    (Restore.RF.of_frame F₆ (by rw [A₅]; omega)).mono splBands_sub le_rfl
  have RF₇ : Restore.RF DrvR.drvBands E.A₀ c₆ c₇ k₇ :=
    rf_of_frameB (inDrv_eq (q := 216010) (by norm_num) (by norm_num) (by unfold ALLOC; norm_num)) f₇
  have RFall := RF₃.trans (RF₄'.trans (RF₅.trans (RF₆.trans RF₇)))
  have hktot : k₃ + (k₄ + (k₅ + (k₆ + k₇))) ≤ E.Br := by omega
  -- the memory below `A₀`
  have agree7 : ∀ a, a < E.A₀ → c₇.nmem a = E.m₀ a := fun a ha => by
    rw [m₇, mem₆ a (by omega), agree5 a ha]
  -- the new state
  have hperm' : (seg c₆.nmem (c₆.nreg 210004) (2 * (L.length + (newL.map Prod.snd).length))).Perm
      (List.range (2 * (L ++ newL.map Prod.snd).length)) := by rw [hL'len]; exact pperm
  have hsort' : (seg c₆.nmem (c₆.nreg 210004) (2 * (L.length + (newL.map Prod.snd).length))).Pairwise
      (BuildNF.codeLe E.M E.Q (L ++ newL.map Prod.snd)) := psort
  obtain ⟨hsub', hdeg', hsg', hcnt'⟩ := round_family hGM hok hperm hsort hregs hnew hdeg hsg
    (seg c₆.nmem (c₆.nreg 210004) (2 * (L.length + (newL.map Prod.snd).length))) hperm' hsort'
  obtain ⟨hc₇, -⟩ := (e₃ _ c₇ _ (Exec.seq e₄ (Exec.seq e₅ (Exec.seq e₆ e₇)))).det e
  subst hc₇
  have hA07 : E.A₀ ≤ c₇.nreg ALLOC := by have := hI.alloc; omega
  have r71 : c₇.nreg 210001 = E.MD := by
    rw [g₇ _ (by norm_num), keepS _ (Or.inl ⟨by norm_num, by norm_num⟩), r1]
  have r72 : c₇.nreg 210002 = c₆.nreg 210002 := g₇ _ (by norm_num)
  have r73 : c₇.nreg 210003 = c₆.nreg 210003 := g₇ _ (by norm_num)
  have r74 : c₇.nreg 210004 = c₆.nreg 210004 := g₇ _ (by norm_num)
  have r75 : c₇.nreg 210005 = c₆.nreg 210005 := g₇ _ (by norm_num)
  intro S₀ L₁ L₁' E₁ E₁' hS₁ hS₁' hR
  obtain ⟨hL₁, -⟩ := stateAt_eq hS₁ hSt
  subst L₁
  have hSt₇ : DrvR.StateAt E.P c₇ (L ++ newL.map Prod.snd)
      (seg c₆.nmem (c₆.nreg 210004) (2 * (L.length + (newL.map Prod.snd).length))) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, hok', hperm', hsort', ?_⟩ <;>
      simp only [rd, bandReg, bDownDrv, Nat.reduceMul, Nat.reduceAdd]
    · rw [r71]; have := hE.hwf.1; omega
    · rw [r71]; exact desc_robust hE.hwf hE.hMD agree7 hA07
    · rw [r73, p3, hL'len]
    · rw [r72, A₇, hL'len]; exact p2b
    · rw [r72, A₇, m₇]; exact chordListAt_robust p2 (by rw [hL'len]; exact p2b)
    · rw [r74, A₇, hL'len]; exact p4b
    · rw [r74, A₇, m₇, hL'len]; exact seg_robust (by omega)
    · rw [r75, A₇, m₇]; exact pNW
  obtain ⟨rfl, -⟩ := stateAt_eq hS₁' hSt₇
  have hM := walkAx_of_goodModel hGM
  have hFL : (BuildNF.buildNF E.M E.Q L Ev).F E.M E.Q = famOf E.M E.Q L := DrvT.F_buildNF _ _ _ _
  rw [famOf_append_new]
  have hdata := Restore.round_data hM hNF hregs hnew
  have hhigh := newOK_high hM hNF hregs hnew
  rw [hFL] at hdata hhigh
  have hSa : famOf E.M E.Q L ⊆ E.M.Adm := by rw [← hFL]; exact hNF.1.2.1
  have hSf : (famOf E.M E.Q L).Finite := by rw [← hFL]; exact hNF.1.1
  exact restInv_round hM hSa hSf hdata hhigh hR

/-- Induction along a run of a `whileLtN` loop. -/
theorem exec_whileLtN_induct {P : Polygon} {W a b : ℕ} {body : Stmt} (I : Config → Prop)
    (hstep : ∀ c c' k, I c → c.nreg a < c.nreg b → Exec P W body c c' k → I c')
    {c c' : Config} {k : ℕ} (e : Exec P W (.whileLtN a b body) c c' k) (hc : I c) :
    I c' ∧ ¬ c'.nreg a < c'.nreg b := by
  generalize hs : Stmt.whileLtN a b body = s at e
  induction e with
  | whileLtN_false ht _ =>
    simp only [Stmt.whileLtN.injEq] at hs
    obtain ⟨rfl, rfl, -⟩ := hs
    exact ⟨hc, ht⟩
  | whileLtN_true ht eb _ _ ih₂ =>
    simp only [Stmt.whileLtN.injEq] at hs
    obtain ⟨rfl, rfl, rfl⟩ := hs
    exact ih₂ (hstep _ _ _ hc ht eb) rfl
  | _ => cases hs

/-- **All rounds, by determinism**: every run of the round loop from `RInv E 0` ends in
`RInv E d₀`, and the chords added lie in regions of the entry family with more than `4` exit
chords (`RestInv`). -/
theorem rounds_det {E : DEnv} (hE : DGood E) {c : Config} (hI : RInv E 0 c) {c' : Config} {k : ℕ}
    (e : Exec E.P E.W (.whileLtN 216010 216000 (roundBody E.sF E.sB)) c c' k) :
    RInv E E.d0 c' ∧ ∀ (L L' : List (ℕ × ℕ × ℕ)) (E₁ E₁' : List ℕ),
      DrvR.StateAt E.P c L E₁ → DrvR.StateAt E.P c' L' E₁' →
      RestInv E.M (famOf E.M E.Q L) (famOf E.M E.Q L') := by
  obtain ⟨L₀, E₀, hS₀, -⟩ := hI.state
  obtain ⟨⟨t, hIt, hRt⟩, hx⟩ := exec_whileLtN_induct
    (fun d => ∃ t, RInv E t d ∧ ∀ (L' : List (ℕ × ℕ × ℕ)) (E' : List ℕ),
      DrvR.StateAt E.P d L' E' → RestInv E.M (famOf E.M E.Q L₀) (famOf E.M E.Q L'))
    (fun d d' kb ⟨t, hId, hRd⟩ ht eb => by
      rw [hId.r10, hId.r00] at ht
      obtain ⟨hId', hstep⟩ := round_det hE hId ht eb
      refine ⟨t + 1, hId', fun L' E' hS' => ?_⟩
      obtain ⟨L, Ev, hS, -⟩ := hId.state
      exact hstep _ L L' Ev E' hS hS' (hRd L Ev hS))
    e ⟨0, hI, fun L' E' hS' => by
      obtain ⟨rfl, -⟩ := stateAt_eq hS₀ hS'
      exact restInv_refl _⟩
  have ht : t = E.d0 := by
    rw [hIt.r10, hIt.r00] at hx; have := hIt.t_le; omega
  subst ht
  refine ⟨hIt, fun L L' E₁ E₁' hS hS' => ?_⟩
  obtain ⟨rfl, -⟩ := stateAt_eq hS₀ hS
  exact hRt L' E₁' hS'

/-- **The contract of the restoration rounds with locality**: `RoundMeets`, and the chords added
lie in regions of the entry family with more than `4` exit chords. -/
def RoundMeetsL (X : MemCtx) (F G H : ℕ → ℕ) (s : Stmt) (κ : ℕ → ℕ) : Prop :=
  DrvR.RoundMeets X F G H s κ ∧
  ∀ (P : Polygon) (W : ℕ) (c : Config), WordsBounded W c →
    (fun P W c => DrvR.EnvD X P W c ∧ 4 ≤ c.nreg 216000 ∧ 1 ≤ c.nreg 216001 ∧
      c.nreg 216001 ≤ P.n - 1 ∧
      ∃ (L : List (ℕ × ℕ × ℕ)) (E : List ℕ), DrvR.StateAt P c L E ∧
        (interiorModel (Qof P)).DegLe
          ((BuildNF.buildNF (interiorModel (Qof P)) (Qof P) L E).F (interiorModel (Qof P))
            (Qof P)) (c.nreg 216000) ∧
        (interiorModel (Qof P)).Semigranular
          ((BuildNF.buildNF (interiorModel (Qof P)) (Qof P) L E).F (interiorModel (Qof P))
            (Qof P)) (c.nreg 216001)) P W c →
    c.nreg ALLOC + κ (c.nreg 216000) * (rd c bDownDrv 3 + 1) * F (c.nreg 216001) *
      G (c.nreg 216001) * (H (c.nreg 216001) + Nat.clog 2 (c.nreg 216001) + 1) ≤ W →
    ∀ (c' : Config) (k : ℕ), Exec P W s c c' k →
    ∀ (L L' : List (ℕ × ℕ × ℕ)) (E E' : List ℕ), DrvR.StateAt P c L E → DrvR.StateAt P c' L' E' →
      RestLocal (interiorModel (Qof P)) (famOf (interiorModel (Qof P)) (Qof P) L)
        (famOf (interiorModel (Qof P)) (Qof P) L')

set_option maxHeartbeats 16000000 in
/-- **The restoration rounds meet `RoundMeetsL`** (the proof of `DrvD.roundsSpec_of`, and
`rounds_det`). -/
theorem roundMeetsL_of {sF sB : Stmt} {κf : ℕ → ℕ} {κB : ℕ} {F G H : ℕ → ℕ} {X : MemCtx}
    (hF : Restore.FindOK sF κf F G H X DrvR.OkInt DrvR.ioBandsD) (hB : DrvR.SortedMeets sB κB)
    (hloc : X.CapLocal) (hF1 : ∀ γ, 1 ≤ F γ) (hG1 : ∀ γ, 1 ≤ G γ) :
    RoundMeetsL X F G H (roundsS sF sB) (κR κf κB) := by
  refine ⟨?_, ?_⟩
  · intro P W c hw pre hroom
    obtain ⟨hEnv, hd4, hγ1, hγn, L₀, E₀, hSt, hdeg, hsg⟩ := pre
    obtain ⟨hG, hW3, hWh, -, hXh, hcap⟩ := hEnv
    beta_reduce at hroom ⊢
    have hSt₀ := hSt
    obtain ⟨hD6, hDa, hK, -, -, -, -, -, -, -, -⟩ := hSt₀
    simp only [rd, bandReg, bDownDrv, Nat.reduceMul, Nat.reduceAdd] at hD6 hDa hK
    have hc1 : coreReg 1 = 230001 := rfl
    rw [hc1] at hXh hcap
    -- the data
    set E : DEnv := ⟨P, W, c.nreg ALLOC, c.nmem, c.nreg, c.nreg 210001, c.nreg 216001,
      c.nreg 216000, c.nreg 230001, sF, sB, κf, κB, F, G, H, X,
      (BuildNF.buildNF (interiorModel (Qof P)) (Qof P) L₀ E₀).F (interiorModel (Qof P)) (Qof P),
      L₀.length⟩ with hEd
    have hMD : ModelDescAt c.nmem (c.nreg 210001) (Qof P) (interiorModel (Qof P)) := hDa.holds
    have hone : c.nmem (c.nreg 210001) = 1 := desc_one hMD
    have hE : DGood E := by
      refine ⟨hF, hB, hG, hWh, hXh, fun m hm => ?_, ⟨hD6, fun h0 => ?_⟩, hMD, hd4⟩
      · show c.nreg 216001 ≤ X.cap P m (c.nreg 230001)
        rw [hloc P c.nmem m _ _ hm hXh]; omega
      · exact absurd (hone.symm.trans h0) (by norm_num)
    -- the cost factor
    have hA1 : 1 ≤ F (c.nreg 216001) * G (c.nreg 216001) *
        (H (c.nreg 216001) + Nat.clog 2 (c.nreg 216001) + 1) := by
      have := hF1 (c.nreg 216001); have := hG1 (c.nreg 216001)
      have : 1 ≤ F (c.nreg 216001) * G (c.nreg 216001) := Nat.one_le_iff_ne_zero.2 (by positivity)
      nlinarith
    have hBr := Br_le E hA1
    set A := F (c.nreg 216001) * G (c.nreg 216001) *
      (H (c.nreg 216001) + Nat.clog 2 (c.nreg 216001) + 1) with hAd
    have hcost : κR κf κB (c.nreg 216000) * (c.nreg 210003 + 1) * F (c.nreg 216001) *
        G (c.nreg 216001) * (H (c.nreg 216001) + Nat.clog 2 (c.nreg 216001) + 1) =
        κR κf κB (c.nreg 216000) * (L₀.length + 1) * A := by rw [hK, hAd]; ring
    simp only [rd, bandReg, bDownDrv, Nat.reduceMul, Nat.reduceAdd] at hroom ⊢
    rw [hcost] at hroom ⊢
    have hBig : (E.Br + 2) * E.d0 + 10 ≤ κR κf κB (c.nreg 216000) * (L₀.length + 1) * A := by
      have h1 : (E.Br + 2) * E.d0 ≤
          ((42 + C2 κf κB (c.nreg 216000) * 2 ^ (c.nreg 216000)) * (L₀.length + 1) * A) *
            c.nreg 216000 := Nat.mul_le_mul_right _ hBr
      have h2 : κR κf κB (c.nreg 216000) * (L₀.length + 1) * A =
          20 * ((L₀.length + 1) * A) + ((42 + C2 κf κB (c.nreg 216000) * 2 ^ (c.nreg 216000)) *
            (L₀.length + 1) * A) * c.nreg 216000 := by unfold κR; ring
      have h3 : 1 ≤ (L₀.length + 1) * A := Nat.one_le_iff_ne_zero.2 (by positivity)
      omega
    -- initialisation
    have hW5 : 5 ≤ W := le_trans (by unfold hostWords; omega) hWh
    obtain ⟨c₁, k₁, e₁, hk₁, i02, i03, i04, i05, i06, i10, f₁⟩ := initS_exec (P := P) c hw hW5
    have g₁ : ∀ q, ¬ (216002 ≤ q ∧ q ≤ 216010) → c₁.nreg q = c.nreg q := fun q hq =>
      f₁.1 q (by simpa using hq)
    have m₁ : c₁.nmem = c.nmem := f₁.2.2.1
    have A₁ : c₁.nreg ALLOC = c.nreg ALLOC := g₁ _ (by unfold ALLOC; omega)
    have hI0 : RInv E 0 c₁ := by
      refine ⟨e₁.wb_right, g₁ _ (by omega), g₁ _ (by omega), g₁ _ (by omega), i02, i03, i04, i05,
        i06, i10, g₁ _ (by omega), fun q hq => g₁ q (by unfold KeepR at hq; omega),
        ⟨L₀, E₀, stateAt_congr hSt (fun i h1 h2 => g₁ _ (by omega)) m₁ A₁, subset_rfl,
          Model.DegLe.mono _ hdeg (by show c.nreg 216000 ≤ max 4 (c.nreg 216000 - 0); omega), hsg,
          by show L₀.length + 1 ≤ 2 ^ 0 * (L₀.length + 1); simp⟩, fun a _ => by rw [m₁], by rw [A₁],
        Nat.zero_le _, ?_⟩
      rw [A₁]
      show c.nreg ALLOC + (c.nreg 216000 - 0) * (E.Br + 2) + 3 ≤ W
      have : (c.nreg 216000 - 0) * (E.Br + 2) = (E.Br + 2) * E.d0 := by
        show (c.nreg 216000 - 0) * (E.Br + 2) = (E.Br + 2) * c.nreg 216000
        rw [Nat.sub_zero, mul_comm]
      omega
    -- the rounds
    obtain ⟨c₂, k₂, e₂, I₂, RF₂, hk₂⟩ := rounds_exec hE hI0
    have RF₁ : Restore.RF DrvR.drvBands (c.nreg ALLOC) c c₁ k₁ :=
      rf_of_frameB (fun r hr => by
        simp only [decide_eq_true_eq] at hr
        exact ⟨mem_drvBands (by omega) (by omega), by unfold ALLOC; omega⟩) f₁
    refine ⟨c₂, k₁ + k₂, Exec.seq e₁ e₂, by omega, ⟨fun r hr => I₂.keep r hr, fun L E hSt' => ?_⟩,
      (RF₁.trans RF₂).to_frame⟩
    -- the post
    have hSt'' := hSt'
    obtain ⟨-, -, hK', -, hLa', -, hEa', -, -, -, -⟩ := hSt''
    obtain ⟨-, -, -, -, hLa, -, hEa, -, -, -, -⟩ := hSt
    simp only [rd, bandReg, bDownDrv, Nat.reduceMul, Nat.reduceAdd] at hK' hLa' hEa' hLa hEa
    have hLL : L₀ = L := BuildNF.chordListAt_unique hLa.holds hLa'.holds (by rw [← hK, hK'])
    subst hLL
    have hEE : E₀ = E := hEa.holds.symm.trans hEa'.holds
    subst hEE
    obtain ⟨L', E', hSt₂, hsub, hdeg₂, hsg₂, hcnt₂⟩ := I₂.state
    refine ⟨L', E', hSt₂, hsub, Model.DegLe.mono _ hdeg₂ (by show max 4 (E.d0 - E.d0) ≤ 4; simp),
      hsg₂, hcnt₂⟩
  · intro P W c hw pre hroom c' k ex L L' E₁ E₁' hSc hSc'
    obtain ⟨hEnv, hd4, hγ1, hγn, L₀, E₀, hSt, hdeg, hsg⟩ := pre
    obtain ⟨hG, hW3, hWh, -, hXh, hcap⟩ := hEnv
    beta_reduce at hroom
    have hSt₀ := hSt
    obtain ⟨hD6, hDa, hK, -, -, -, -, -, -, -, -⟩ := hSt₀
    simp only [rd, bandReg, bDownDrv, Nat.reduceMul, Nat.reduceAdd] at hD6 hDa hK
    have hc1 : coreReg 1 = 230001 := rfl
    rw [hc1] at hXh hcap
    -- the data
    set E : DEnv := ⟨P, W, c.nreg ALLOC, c.nmem, c.nreg, c.nreg 210001, c.nreg 216001,
      c.nreg 216000, c.nreg 230001, sF, sB, κf, κB, F, G, H, X,
      (BuildNF.buildNF (interiorModel (Qof P)) (Qof P) L₀ E₀).F (interiorModel (Qof P)) (Qof P),
      L₀.length⟩ with hEd
    have hMD : ModelDescAt c.nmem (c.nreg 210001) (Qof P) (interiorModel (Qof P)) := hDa.holds
    have hone : c.nmem (c.nreg 210001) = 1 := desc_one hMD
    have hE : DGood E := by
      refine ⟨hF, hB, hG, hWh, hXh, fun m hm => ?_, ⟨hD6, fun h0 => ?_⟩, hMD, hd4⟩
      · show c.nreg 216001 ≤ X.cap P m (c.nreg 230001)
        rw [hloc P c.nmem m _ _ hm hXh]; omega
      · exact absurd (hone.symm.trans h0) (by norm_num)
    -- the cost factor
    have hA1 : 1 ≤ F (c.nreg 216001) * G (c.nreg 216001) *
        (H (c.nreg 216001) + Nat.clog 2 (c.nreg 216001) + 1) := by
      have := hF1 (c.nreg 216001); have := hG1 (c.nreg 216001)
      have : 1 ≤ F (c.nreg 216001) * G (c.nreg 216001) := Nat.one_le_iff_ne_zero.2 (by positivity)
      nlinarith
    have hBr := Br_le E hA1
    set A := F (c.nreg 216001) * G (c.nreg 216001) *
      (H (c.nreg 216001) + Nat.clog 2 (c.nreg 216001) + 1) with hAd
    have hcost : κR κf κB (c.nreg 216000) * (c.nreg 210003 + 1) * F (c.nreg 216001) *
        G (c.nreg 216001) * (H (c.nreg 216001) + Nat.clog 2 (c.nreg 216001) + 1) =
        κR κf κB (c.nreg 216000) * (L₀.length + 1) * A := by rw [hK, hAd]; ring
    simp only [rd, bandReg, bDownDrv, Nat.reduceMul, Nat.reduceAdd] at hroom
    rw [hcost] at hroom
    have hBig : (E.Br + 2) * E.d0 + 10 ≤ κR κf κB (c.nreg 216000) * (L₀.length + 1) * A := by
      have h1 : (E.Br + 2) * E.d0 ≤
          ((42 + C2 κf κB (c.nreg 216000) * 2 ^ (c.nreg 216000)) * (L₀.length + 1) * A) *
            c.nreg 216000 := Nat.mul_le_mul_right _ hBr
      have h2 : κR κf κB (c.nreg 216000) * (L₀.length + 1) * A =
          20 * ((L₀.length + 1) * A) + ((42 + C2 κf κB (c.nreg 216000) * 2 ^ (c.nreg 216000)) *
            (L₀.length + 1) * A) * c.nreg 216000 := by unfold κR; ring
      have h3 : 1 ≤ (L₀.length + 1) * A := Nat.one_le_iff_ne_zero.2 (by positivity)
      omega
    -- initialisation
    have hW5 : 5 ≤ W := le_trans (by unfold hostWords; omega) hWh
    obtain ⟨c₁, k₁, e₁, hk₁, i02, i03, i04, i05, i06, i10, f₁⟩ := initS_exec (P := P) c hw hW5
    have g₁ : ∀ q, ¬ (216002 ≤ q ∧ q ≤ 216010) → c₁.nreg q = c.nreg q := fun q hq =>
      f₁.1 q (by simpa using hq)
    have m₁ : c₁.nmem = c.nmem := f₁.2.2.1
    have A₁ : c₁.nreg ALLOC = c.nreg ALLOC := g₁ _ (by unfold ALLOC; omega)
    have hI0 : RInv E 0 c₁ := by
      refine ⟨e₁.wb_right, g₁ _ (by omega), g₁ _ (by omega), g₁ _ (by omega), i02, i03, i04, i05,
        i06, i10, g₁ _ (by omega), fun q hq => g₁ q (by unfold KeepR at hq; omega),
        ⟨L₀, E₀, stateAt_congr hSt (fun i h1 h2 => g₁ _ (by omega)) m₁ A₁, subset_rfl,
          Model.DegLe.mono _ hdeg (by show c.nreg 216000 ≤ max 4 (c.nreg 216000 - 0); omega), hsg,
          by show L₀.length + 1 ≤ 2 ^ 0 * (L₀.length + 1); simp⟩, fun a _ => by rw [m₁], by rw [A₁],
        Nat.zero_le _, ?_⟩
      rw [A₁]
      show c.nreg ALLOC + (c.nreg 216000 - 0) * (E.Br + 2) + 3 ≤ W
      have : (c.nreg 216000 - 0) * (E.Br + 2) = (E.Br + 2) * E.d0 := by
        show (c.nreg 216000 - 0) * (E.Br + 2) = (E.Br + 2) * c.nreg 216000
        rw [Nat.sub_zero, mul_comm]
      omega
    obtain ⟨c₁', k₁', k₂, e₁', e₂, -⟩ : ∃ c₁' k₁' k₂, Exec P W initS c c₁' k₁' ∧
        Exec P W (.whileLtN 216010 216000 (roundBody sF sB)) c₁' c' k₂ ∧ True := by
      cases ex with
      | seq x₁ x₂ => exact ⟨_, _, _, x₁, x₂, trivial⟩
    obtain ⟨hc₁, -⟩ := e₁.det e₁'
    subst c₁'
    have hSc₁ : DrvR.StateAt P c₁ L E₁ := stateAt_congr hSc (fun i h1 h2 => g₁ _ (by omega)) m₁ A₁
    exact (rounds_det hE hI0 e₂).2 L L' E₁ E₁' hSc₁ hSc' |>.local

end

end Chazelle.Refinement
