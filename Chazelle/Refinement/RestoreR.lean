module

public import Chazelle.Core.RestoreDrvMain
public import Chazelle.Refinement.Alg.Merge

/-!
# Refinement, part 6b: conformality restoration by rounds

`RestoreSpec` (WP-E) promises a submap `N'.F ⊇ N.F` with degree `≤ D`.  Its driver
(`Core/RestoreDrvProg.lean`) runs rounds; each round splits every region of degree `> D` by one
well-splitting chord found by the splitting step (Lemmas 3.2–3.3) and nothing else
(`Core/RestoreDrvMath.lean`: `round_lset`, `round_data`, `round_all`).  Here the driver's proof is
re-run with the rounds in the invariant (`Alg.RestoreRounds`):

* `round_high`: every new chord splits a region of degree `> D`;
* `RHist E F₀ c`: every normal form at the current handle is reached from `F₀` by rounds;
* `roundR_step`, `roundsR_exec`: `round_step`, `rounds_exec` with `RHist`;
* `RestoreBodyR`, `RestoreSpecWithR`, `restoreSpecR_of_find`: `RestoreSpec` with the size bound
  `restCR d₀ D = 2^(d₀+1)` and the rounds in the postcondition (the proof of
  `restoreSpecLocal_of_find`, verbatim, with the stronger result).
-/

namespace Chazelle.Refinement

open Chazelle Chazelle.Core Chazelle.Core.Restore Machine Machine.Stmt Programs
open Chazelle.Chain (regionsIn)
open Chazelle.Merge (exitsIn)

@[expose] public section

/-- The bound of the number of chords after restoration, as implemented
(`Restore.restoreSpecLocal_of_find`: `d₀ + 1` rounds, each at most doubling). -/
def restCR (d₀ _D : ℕ) : ℕ := 2 ^ (d₀ + 1)

/-- **Every new chord of a round splits a region of degree `> D`.** -/
theorem round_high {M : Model} {Q : Polygon} {N : NF} {reg : ℕ → Set Point} (hN : IsNF M Q N)
    (hregs : NFRegs M Q N reg) {D : ℕ} {newL : List (ℕ × (ℕ × ℕ × ℕ))}
    (h : NewOK M Q N reg D newL) :
    ∀ e ∈ newSet M Q newL, ∃ R ∈ regionsIn M.D (N.F M Q),
      D < (exitsIn M.D (N.F M Q) R).ncard ∧ SplitsWell M (N.F M Q) R e := by
  obtain ⟨hRC, -, -, hRO⟩ := hregs
  rintro e ⟨p, hp, rfl⟩
  have hlt := h.lt hp
  have hhigh : p.1 ∈ highList N D N.nRegions := by
    rw [← h.fst]; exact List.mem_map_of_mem hp
  rw [mem_highList] at hhigh
  refine ⟨reg p.1, hRC.1 _ hlt, ?_, (h.good p hp).2.2.2⟩
  have hdeg : (exitsIn M.D (N.F M Q) (reg p.1)).ncard = degOf N p.1 :=
    Gran.deg_region hN hRC hRO hlt
  rw [hdeg]
  exact hhigh.2

/-- **The rounds so far**: every normal form at the current handle (register `80012`) is reached
from `F₀` by restoration rounds. -/
def RHist (E : DrvEnv) (F₀ : Set (Set Point)) (c : Config) : Prop :=
  ∀ N, NFAt c.nmem (c.nreg 80012) N → Alg.RestoreRounds E.M E.D F₀ (N.F E.M (Qof E.P))

set_option maxHeartbeats 16000000 in
/-- **One round** (`round_step`), keeping the rounds from `F₀`. -/
theorem roundR_step {E : DrvEnv} (hE : DrvGood E) {t : ℕ} {c : Config} (hI : OutI E t c)
    (ht : t < E.d0 + 1) {F₀ : Set (Set Point)} (hR : RHist E F₀ c) :
    ∃ c' k, Exec E.P E.W (roundBody E.sF E.sB) c c' k ∧ OutI E (t + 1) c' ∧ RHist E F₀ c' ∧
      RF dBands E.A₀ c c' k ∧ k ≤ E.Br := by
  obtain ⟨N, hcur⟩ := hI.cur
  obtain ⟨reg, hRC, hCS, hAO, hRO, -⟩ := hcur.nf.2.2.2
  have hregs : NFRegs E.M (Qof E.P) N reg := ⟨hRC, hCS, hAO, hRO⟩
  have hM := walkAx_of_goodModel hE.hGM
  have hRK : N.nRegions = N.nChords + 1 := Gran.nRegions_eq hcur.nf hM
  have hKc : 2 * N.nChords + 2 ≤ E.Kc := size_le_Kc (by omega) hcur.size
  have hroom := hI.room
  have hroom' : c.nreg ALLOC + E.Br + 2 ≤ E.W := by
    have : E.Br + 2 ≤ (E.d0 + 1 - t) * (E.Br + 2) :=
      Nat.le_mul_of_pos_left (E.Br + 2) (by omega)
    omega
  unfold roundBody
  refine phaseA hE hI ht hcur hregs _
    (fun c' k => OutI E (t + 1) c' ∧ RHist E F₀ c' ∧ RF dBands E.A₀ c c' k ∧ k ≤ E.Br) ?_
  intro c₅ k₅ hgood RF₅ hk₅ q02 q10 q11 q21 q22 q17 q12
  -- the region loop
  obtain ⟨c₆, k₆, newL, e₆, I₆, h40, RF₆, hk₆⟩ := reg_exec hgood
  have hNew : NewOK E.M (Qof E.P) N reg E.D newL := ⟨by
    have := I₆.hfst; rw [h40] at this; exact this, I₆.hgood⟩
  set L := oldL N ++ newL.map Prod.snd with hLd
  have hlenNew : newL.length ≤ N.nRegions := by
    have := congrArg List.length hNew.fst
    rw [List.length_map] at this
    rw [this]; exact highList_length_le _ _ _
  have hLlen : L.length = N.nChords + newL.length := by
    simp [hLd, oldL, NF.nChords]
  have hok := round_list_ok hM hcur.nf hregs hNew
  have w₆ := e₆.wb_right
  -- registers after the loop
  have reg6 : ∀ q, 80000 ≤ q → q < 81000 → q ≠ 80040 → q ≠ 80041 → q ≠ 80042 → q ≠ 80018 →
      q ≠ 80043 → c₆.nreg q = c₅.nreg q := I₆.regs
  -- build: arguments
  obtain ⟨c₇, k₇, e₇, hk₇, b0, b1, b2, R₇, rr₇, m₇, rm₇, o₇⟩ := bargs_exec (P := E.P) c₆ w₆
  have w₇ := e₇.wb_right
  have A₇ : c₇.nreg ALLOC = c₆.nreg ALLOC := R₇ _ (by decide) (by decide) (by decide)
  have x0 : c₇.nreg 40000 = E.MD := by
    rw [b0, reg6 _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega), hgood.r00]; rfl
  have x1 : c₇.nreg 40001 = c.nreg ALLOC := by
    rw [b1, reg6 _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega), q17]
  have x2 : c₇.nreg 40002 = L.length := by rw [b2, I₆.cnt, hLlen]; rfl
  -- memory below `A₀` agrees with the initial one
  have RF56 := RF₅.trans RF₆
  have lowc : ∀ a, a < E.A₀ → c₇.nmem a = E.m₀ a := fun a ha => by
    rw [m₇, RF56.2.2.1 a ha, hI.low a ha]
  have hA0₇ : E.A₀ ≤ c₇.nreg ALLOC := by
    rw [A₇]; exact le_trans hI.alloc RF56.2.2.2.2.2.1
  obtain ⟨hMD₇, hwf₇⟩ := Gran.desc_agree' hE.hwf hE.hMD lowc
  have hlist₇ : ChordListAt c₇.nmem (c.nreg ALLOC) L := by rw [m₇]; exact I₆.list
  have hLB₇ : c.nreg ALLOC + 3 * L.length ≤ c₇.nreg ALLOC := by
    rw [A₇, hLlen]
    have h1 := hgood.alloc
    have h2 := I₆.alloc
    change c.nreg ALLOC + 3 * (N.nChords + N.nRegions) ≤ c₅.nreg ALLOC at h1
    omega
  -- cost facts
  have hLK : L.length ≤ 2 * E.Kc := by rw [hLlen]; omega
  have hcl := clog_mul_mono hLK
  have hA7le : c₇.nreg ALLOC ≤ c.nreg ALLOC + (k₅ + k₆) := by
    rw [A₇]; exact RF56.2.2.2.2.2.2
  have hRKc : N.nRegions ≤ E.Kc := by omega
  have hBfR : (E.Bf + 2) * N.nRegions ≤ (E.Bf + 2) * E.Kc := Nat.mul_le_mul_left _ hRKc
  have hk56 : k₅ + k₆ ≤ 22 + 15 * E.Kc + 6 * E.Kc + (E.Bf + 2) * E.Kc := by
    change k₆ ≤ (E.Bf + 2) * N.nRegions + 2 at hk₆
    omega
  have hκB : E.κB * (L.length * (Nat.clog 2 L.length + 1) + 1) ≤
      E.κB * (2 * E.Kc * (Nat.clog 2 (2 * E.Kc) + 1) + 1) := Nat.mul_le_mul_left _ hcl
  have hBrdef : E.Br = 40 + 21 * E.Kc + (E.Bf + 2) * E.Kc +
      E.κB * (2 * E.Kc * (Nat.clog 2 (2 * E.Kc) + 1) + 1) := rfl
  -- build
  have z0 : rd c₇ bBuild 0 = E.MD := x0
  have z1 : rd c₇ bBuild 1 = c.nreg ALLOC := x1
  have z2 : rd c₇ bBuild 2 = L.length := x2
  have p1 : ModelDescWF E.P (c₇.nreg ALLOC) c₇.nmem (rd c₇ bBuild 0) := by
    rw [z0]; exact hwf₇.mono hA0₇
  have p2 : ModelDescAt c₇.nmem (rd c₇ bBuild 0) (Qof E.P) E.M := by rw [z0]; exact hMD₇
  have p3 : rd c₇ bBuild 1 + 3 * L.length ≤ c₇.nreg ALLOC := by rw [z1]; exact hLB₇
  have p4 : ChordListAt c₇.nmem (rd c₇ bBuild 1) L := by rw [z1]; exact hlist₇
  obtain ⟨c₈, k₈, e₈, hk₈, post₈, F₈⟩ := hE.hB E.P E.W c₇ w₇
    ⟨hE.hG, hE.hWh, p1, E.M, L, p2, hE.hGM, z2, p3, p4, hok⟩
    (by
      beta_reduce
      rw [z2]
      omega)
  beta_reduce at hk₈
  rw [z2] at hk₈
  obtain ⟨N', g₈, hNW₈, hNF₈, hmap₈, -⟩ := post₈ E.M L p2 z2 p4
  have w₈ := e₈.wb_right
  -- handle and counter
  obtain ⟨c₉, k₉, e₉, hk₉, h12, R₉, rr₉, m₉, rm₉, o₉⟩ := copy1_exec' (P := E.P) c₈ w₈ 80012 40003
  have w₉ := e₉.wb_right
  have r8 : ∀ q, 80000 ≤ q → q < 90000 → c₈.nreg q = c₇.nreg q := fun q h1 h2 =>
    F₈.1 q (by rw [band8 h1 h2]; decide) (by unfold ALLOC; omega)
  have y10 : c₉.nreg 80010 = t := by
    rw [R₉ _ (by decide), r8 _ (by omega) (by omega), R₇ _ (by decide) (by decide) (by decide),
      reg6 _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), q10]
  have y20 : c₉.nreg 80020 = 1 := by
    rw [R₉ _ (by decide), r8 _ (by omega) (by omega), R₇ _ (by decide) (by decide) (by decide),
      reg6 _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
      hgood.r20]
  have hd0Kc : E.d0 + 1 ≤ E.Kc := by
    unfold DrvEnv.Kc
    have := Nat.lt_two_pow_self (n := E.d0 + 1)
    nlinarith
  obtain ⟨c₁₀, k₁₀, e₁₀, hk₁₀, h10, R₁₀, rr₁₀, m₁₀, rm₁₀, o₁₀⟩ := incr_exec (P := E.P) c₉ w₉
    (by rw [y10, y20]; omega)
  rw [y10, y20] at h10
  -- fixed registers
  have Y : ∀ q, 80000 ≤ q → q < 81000 → q ≠ 80040 → q ≠ 80041 → q ≠ 80042 → q ≠ 80018 →
      q ≠ 80043 → q ≠ 80012 → q ≠ 80010 → c₁₀.nreg q = c₅.nreg q := by
    intro q h1 h2 h3 h4 h5 h6 h7 h8 h9
    rw [R₁₀ q h9, R₉ q h8, r8 q h1 (by omega), R₇ q (by omega) (by omega) (by omega),
      reg6 q h1 h2 h3 h4 h5 h6 h7]
  -- frames
  have RF₇ : RF dBands E.A₀ c₆ c₇ k₇ := rf_of_regs' (fun r hr => R₇ r
    (fun h => hr (by rw [h]; decide)) (fun h => hr (by rw [h]; decide))
    (fun h => hr (by rw [h]; decide))) rr₇ m₇ rm₇ o₇
  have RF₈ : RF dBands E.A₀ c₇ c₈ k₈ := RF.of_frame (F₈.mono (by decide) le_rfl) hA0₇
  have RF₉ : RF dBands E.A₀ c₈ c₉ k₉ := rf_of_regs (fun r hr => R₉ r (by omega)) rr₉ m₉ rm₉ o₉
  have RF₁₀ : RF dBands E.A₀ c₉ c₁₀ k₁₀ := rf_of_regs (fun r hr => R₁₀ r (by omega))
    rr₁₀ m₁₀ rm₁₀ o₁₀
  have RFall := RF56.trans (RF₇.trans (RF₈.trans (RF₉.trans RF₁₀)))
  have hktot : k₅ + k₆ + (k₇ + (k₈ + (k₉ + k₁₀))) ≤ E.Br := by omega
  -- the new family
  have hF' : N'.F E.M (Qof E.P) = N.F E.M (Qof E.P) ∪ newSet E.M (Qof E.P) newL := by
    rw [Gran.F_of_map hmap₈, round_lset]
  have hSa : N.F E.M (Qof E.P) ⊆ E.M.Adm := hcur.nf.1.2.1
  have hSf : (N.F E.M (Qof E.P)).Finite := hcur.nf.1.1
  have hdata := round_data hM hcur.nf hregs hNew
  have hdeg' := round_degLe hM hSa hSf hdata hcur.deg (round_all hcur.nf hregs hNew)
  have hN'len : N'.nChords = L.length := by
    unfold NF.nChords; rw [← hmap₈, List.length_map]
  have e₆' : Exec E.P E.W (regS E.sF) c₅ c₆ k₆ := e₆
  refine ⟨c₁₀, k₆ + ((k₇ + (k₈ + k₉)) + k₁₀),
    .seq e₆' (.seq (.seq e₇ (.seq e₈ e₉)) e₁₀), ?_, ?_, RFall.mono subset_rfl (by omega),
    by omega⟩
  rotate_left
  · -- the rounds so far
    intro N'' hN''
    have hH : c₁₀.nreg 80012 = rd c₈ bBuild 3 := by rw [R₁₀ _ (by decide), h12]; rfl
    have hm : c₁₀.nmem = c₈.nmem := by rw [m₁₀, m₉]
    rw [hm, hH] at hN''
    rw [Gran.F_congr (NFLoc.nfAt_chords_eq hNW₈.nfAt hN''), hF']
    exact .step (hR N hcur.nw.nfAt)
      ⟨hdata, round_high hcur.nf hregs hNew, round_all hcur.nf hregs hNew⟩
  · have e5 : ∀ q, 80000 ≤ q → q ≤ 80024 → q ≠ 80018 → q ≠ 80012 → q ≠ 80010 →
        c₁₀.nreg q = c₅.nreg q := fun q h1 h2 h3 h4 h5 =>
      Y q h1 (by omega) (by omega) (by omega) (by omega) h3 (by omega) h4 h5
    have hA10 : c₁₀.nreg ALLOC = c₈.nreg ALLOC := by
      rw [R₁₀ _ (by decide), R₉ _ (by decide)]
    have hmem10 : c₁₀.nmem = c₈.nmem := by rw [m₁₀, m₉]
    have hH10 : c₁₀.nreg 80012 = rd c₈ bBuild 3 := by rw [R₁₀ _ (by decide), h12]; rfl
    have E5 : ∀ q, 80000 ≤ q → q ≤ 80024 → q ≠ 80018 → q ≠ 80012 → q ≠ 80010 →
        c₁₀.nreg q = c₅.nreg q := e5
    have v00 : c₁₀.nreg 80000 = E.MD := (E5 _ (by omega) (by omega) (by omega) (by omega)
      (by omega)).trans hgood.r00
    have v02 : c₁₀.nreg 80002 = E.d0 := (E5 _ (by omega) (by omega) (by omega) (by omega)
      (by omega)).trans q02
    have v03 : c₁₀.nreg 80003 = E.D := (E5 _ (by omega) (by omega) (by omega) (by omega)
      (by omega)).trans hgood.r03
    have v04 : c₁₀.nreg 80004 = E.γ := (E5 _ (by omega) (by omega) (by omega) (by omega)
      (by omega)).trans hgood.r04
    have v06 : c₁₀.nreg 80006 = E.ctx := (E5 _ (by omega) (by omega) (by omega) (by omega)
      (by omega)).trans hgood.r06
    have v11 : c₁₀.nreg 80011 = E.d0 + 1 := (E5 _ (by omega) (by omega) (by omega) (by omega)
      (by omega)).trans q11
    have v19 : c₁₀.nreg 80019 = E.d0 + E.D := (E5 _ (by omega) (by omega) (by omega)
      (by omega) (by omega)).trans hgood.r19
    have v20 : c₁₀.nreg 80020 = 1 := (E5 _ (by omega) (by omega) (by omega) (by omega)
      (by omega)).trans hgood.r20
    have v21 : c₁₀.nreg 80021 = 2 := (E5 _ (by omega) (by omega) (by omega) (by omega)
      (by omega)).trans q21
    have v22 : c₁₀.nreg 80022 = 3 := (E5 _ (by omega) (by omega) (by omega) (by omega)
      (by omega)).trans q22
    have v23 : c₁₀.nreg 80023 = 5 := (E5 _ (by omega) (by omega) (by omega) (by omega)
      (by omega)).trans hgood.r23
    have v24 : c₁₀.nreg 80024 = 0 := (E5 _ (by omega) (by omega) (by omega) (by omega)
      (by omega)).trans hgood.r24
    have vlow : ∀ a, a < E.A₀ → c₁₀.nmem a = E.m₀ a := fun a ha => by
      rw [RFall.2.2.1 a ha, hI.low a ha]
    refine ⟨e₁₀.wb_right, v00, v02, v03, v04, v06, h10, v11, v19, v20, v21, v22, v23, v24,
      ⟨N', ?_⟩, vlow, le_trans hI.alloc RFall.2.2.2.2.2.1, by omega, ?_⟩
    · refine ⟨by rw [hmem10, hA10, hH10]; exact hNW₈, hNF₈, ?_, ?_, ?_, ?_, fun _ => ?_⟩
      · rw [hF']; exact hcur.sub.trans Set.subset_union_left
      · rw [hF']
        exact Model.DegLe.mono _ hdeg' (max_le (le_max_left _ _) (by omega))
      · rw [hF']
        exact semigranular_mono hM Set.subset_union_left (Set.union_subset hSa hdata.adm)
          (hSf.union hdata.fin) hcur.sg
      · rw [hN'len, hLlen, pow_succ]
        have := hcur.size
        nlinarith
      · rw [hH10]; exact le_trans hA0₇ g₈
    · have h1 := RFall.2.2.2.2.2.2
      have h2 : (E.d0 + 1 - t) * (E.Br + 2) = (E.d0 + 1 - (t + 1)) * (E.Br + 2) + (E.Br + 2) := by
        rw [show E.d0 + 1 - t = (E.d0 + 1 - (t + 1)) + 1 by omega, Nat.add_mul, Nat.one_mul]
      omega


/-- **All rounds** (`rounds_exec`), keeping the rounds from `F₀`. -/
theorem roundsR_exec {E : DrvEnv} (hE : DrvGood E) {c : Config} (hI : OutI E 0 c)
    {F₀ : Set (Set Point)} (hR : RHist E F₀ c) :
    ∃ c' k, Exec E.P E.W (.whileLtN 80010 80011 (roundBody E.sF E.sB)) c c' k ∧
      OutI E (E.d0 + 1) c' ∧ RHist E F₀ c' ∧ RF dBands E.A₀ c c' k ∧
      k ≤ (E.Br + 2) * (E.d0 + 1) + 2 := by
  obtain ⟨c', k, e, ⟨t, I', H'⟩, hx, RFl, hk⟩ := whileLtN_frame (P := E.P) (W := E.W)
    (a := 80010) (b := 80011) (body := roundBody E.sF E.sB) (B := dBands) (A₀ := E.A₀)
    (fun c => ∃ t, OutI E t c ∧ RHist E F₀ c) (fun c => E.d0 + 1 - c.nreg 80010) E.Br
    (fun c ⟨_, h, _⟩ => h.wb)
    (fun c ⟨t, I, H⟩ ht => by
      rw [I.r10, I.r11] at ht
      obtain ⟨c', k, e, I', H', RF', hk⟩ := roundR_step hE I ht H
      exact ⟨c', k, e, ⟨t + 1, I', H'⟩, RF', hk, by rw [I.r10, I'.r10]; omega⟩) ⟨0, hI, hR⟩
  have ht : t = E.d0 + 1 := by
    rw [I'.r10, I'.r11] at hx; have := I'.t_le; omega
  subst ht
  refine ⟨c', k, e, I', H', RFl, ?_⟩
  rw [hI.r10] at hk
  simpa using hk


/-- The body of `RestoreSpec` with the size bound `cR` and the rounds in the postcondition. -/
def RestoreBodyR (mk : Stmt → Stmt → Stmt) (κ cR : ℕ → ℕ → ℕ) : Prop :=
  ∀ (sh cu : Stmt)
    (Bs Bc : Finset ℕ) (F G H : ℕ → ℕ) (X : MemCtx) (Ok : Polygon → Model → Prop),
    X.CapLocal → X.Halves → (∀ P M, Ok P M → OkModel P M) →
    Bs ⊆ oracleBands → Bc ⊆ oracleBands → ShooterOK sh Bs F X Ok → CutterOK cu Bc G H X Ok →
    Meets (mk sh cu) (restoreBands ∪ oracleBands)
      (fun P W c => GoodEnv P ∧ hostWords P.n ≤ W ∧
        X.holds P c.nmem (rd c bRestore 6) (c.nreg ALLOC) ∧
        rd c bRestore 4 ≤ X.cap P c.nmem (rd c bRestore 6) ∧ 4 ≤ rd c bRestore 3 ∧
        ModelDescWF P (c.nreg ALLOC) c.nmem (rd c bRestore 0) ∧
        (c.nmem (rd c bRestore 0) = 0 → ∀ H C,
          ChainDescAt c.nmem (rd c bRestore 0 + 1) (Qof P) H C → HostRegular (Qof P).n H) ∧
        (c.nmem (rd c bRestore 0) = 0 → ∀ H C,
          ChainDescAt c.nmem (rd c bRestore 0 + 1) (Qof P) H C → C.P.Simple) ∧
        ∃ M N, ModelDescAt c.nmem (rd c bRestore 0) (Qof P) M ∧ GoodModel M ∧ Ok P M ∧
          M.FullDegLe (Qof P) (rd c bRestore 3) ∧
          NFWithin c.nmem (rd c bRestore 1) (c.nreg ALLOC) N ∧ IsNF M (Qof P) N ∧
          M.DegLe (N.F M (Qof P)) (rd c bRestore 2) ∧
          M.Semigranular (N.F M (Qof P)) (rd c bRestore 4))
      (fun P c c' => ∀ M N, ModelDescAt c.nmem (rd c bRestore 0) (Qof P) M →
        NFAt c.nmem (rd c bRestore 1) N →
        ∃ N', c.nreg ALLOC ≤ rd c' bRestore 5 ∧
          NFWithin c'.nmem (rd c' bRestore 5) (c'.nreg ALLOC) N' ∧ IsNF M (Qof P) N' ∧
          N.F M (Qof P) ⊆ N'.F M (Qof P) ∧ M.DegLe (N'.F M (Qof P)) (rd c bRestore 3) ∧
          M.Semigranular (N'.F M (Qof P)) (rd c bRestore 4) ∧
          N'.nChords ≤ cR (rd c bRestore 2) (rd c bRestore 3) * (N.nChords + 1) ∧
          Alg.RestoreRounds M (rd c bRestore 3) (N.F M (Qof P)) (N'.F M (Qof P)))
      (fun _ c => κ (rd c bRestore 2) (rd c bRestore 3) * (c.nmem (rd c bRestore 1) + 1) *
        F (rd c bRestore 4) * G (rd c bRestore 4) *
        (H (rd c bRestore 4) + Nat.clog 2 (rd c bRestore 4) +
          Nat.clog 2 (c.nmem (rd c bRestore 1) + 1) + 1))


/-- **Restoration by rounds**, with the size bound `cR` fixed. -/
def RestoreSpecWithR (cR : ℕ → ℕ → ℕ) : Prop := ∃ mk κ, RestoreBodyR mk κ cR

set_option maxHeartbeats 8000000 in
/-- **Restoration by rounds** (`restoreSpecLocal_of_find`, with the rounds and the size bound
`restCR`). -/
theorem restoreSpecR_of_find (hB : BuildNFSpec) (hF : FindSpec) : RestoreSpecWithR restCR := by
  obtain ⟨sB, κB, hsB⟩ := Gran.buildOK_of hB
  obtain ⟨mkF, κf, hmkF⟩ := hF
  refine ⟨fun sh cu => restoreStmt (mkF sh cu) sB, κRestore κf κB, ?_⟩
  unfold RestoreBodyR
  intro sh cu Bs Bc F G H X Ok hloc hhalf hOkM hBs hBc hsh hcu P W c hw pre hroom
  obtain ⟨hGE, hWh, hX, hcap, hD4, hwf, hreg, hsimp, M, N, hMD, hGM, hOk, hfull, hNW, hNF, hdeg, hsg⟩ := pre
  beta_reduce at hroom ⊢
  have e0 : rd c bRestore 0 = c.nreg 80000 := rfl
  have e1 : rd c bRestore 1 = c.nreg 80001 := rfl
  have e2 : rd c bRestore 2 = c.nreg 80002 := rfl
  have e3 : rd c bRestore 3 = c.nreg 80003 := rfl
  have e4 : rd c bRestore 4 = c.nreg 80004 := rfl
  have e6 : rd c bRestore 6 = c.nreg 80006 := rfl
  rw [e0] at hwf hMD hreg hsimp
  rw [e1] at hNW hroom
  rw [e2] at hdeg hroom
  rw [e3] at hfull hD4 hroom
  rw [e4] at hsg hcap hroom
  rw [e6] at hX hcap
  rw [e0, e1, e2, e3, e4]
  set MD := c.nreg 80000 with hMDd
  set NFH := c.nreg 80001 with hNFHd
  set d0 := c.nreg 80002 with hd0d
  set D := c.nreg 80003 with hDd
  set γ := c.nreg 80004 with hγd
  set g := c.nreg 80006 with hgd
  have hK : c.nmem NFH = N.nChords := hNW.nfAt.1
  rw [hK] at hroom ⊢
  set K := N.nChords with hKd
  have hγ1 : 1 ≤ γ := one_le_gamma hGM hNF.1 hsg
  obtain ⟨hF1, hG1⟩ := oracle_pos hsh hcu hw hGE hWh hX hcap hwf hreg hMD hGM hOk hγ1
    (hw.1 _) (hw.1 _) (hw.1 _)
  -- the driver data
  set E : DrvEnv := ⟨P, W, M, c.nreg ALLOC, c.nmem, MD, d0, D, γ, g, mkF sh cu, sB, κf, κB, F, G,
    H, X, Ok, N.F M (Qof P), K⟩ with hEd
  have hE : DrvGood E := ⟨hmkF sh cu Bs Bc F G H X Ok oracleBands subset_rfl (by decide) hloc hhalf
    (fun P M h => Or.inl (hOkM P M h))
    hBs hBc hsh hcu, hsB, hGE, hWh, hX,
    fun m hm => by
      show γ ≤ X.cap P m g
      rw [hloc P c.nmem m g (c.nreg ALLOC) hm hX]; exact hcap,
    hwf, hMD, hreg, hsimp, hGM, hOk, hfull⟩
  -- cost bounds
  set A := F γ * G γ * (H γ + Nat.clog 2 γ + Nat.clog 2 (K + 1) + 1) with hAd
  have hFG : 1 ≤ F γ * G γ := Nat.one_le_iff_ne_zero.2 (by positivity)
  have hA1 : 1 ≤ A := by rw [hAd]; nlinarith
  have hBr : E.Br ≤ C1 κf κB d0 D * (K + 1) * A := Br_le E hF1 hG1
  have hcost : κRestore κf κB d0 D * (K + 1) * F γ * G γ *
      (H γ + Nat.clog 2 γ + Nat.clog 2 (K + 1) + 1) = κRestore κf κB d0 D * (K + 1) * A := by
    rw [hAd]; ring
  rw [hcost] at hroom ⊢
  have hK1A : 1 ≤ (K + 1) * A := Nat.one_le_iff_ne_zero.2 (by positivity)
  have hbig : (E.Br + 2) * (E.d0 + 1) + 20 + d0 + D ≤ κRestore κf κB d0 D * (K + 1) * A := by
    have h1 : (E.Br + 2) * (d0 + 1) ≤ (C1 κf κB d0 D * (K + 1) * A + 2) * (d0 + 1) :=
      Nat.mul_le_mul_right _ (by omega)
    have h2 : κRestore κf κB d0 D * (K + 1) * A =
        (d0 + 1) * (C1 κf κB d0 D + 14) * ((K + 1) * A) + (d0 + D + 20) * ((K + 1) * A) := by
      unfold κRestore; ring
    have h3 : (C1 κf κB d0 D * (K + 1) * A + 2) * (d0 + 1) ≤
        (d0 + 1) * (C1 κf κB d0 D + 14) * ((K + 1) * A) := by nlinarith
    have h4 : d0 + D + 20 ≤ (d0 + D + 20) * ((K + 1) * A) := Nat.le_mul_of_pos_right _ hK1A
    show (E.Br + 2) * (d0 + 1) + 20 + d0 + D ≤ _
    omega
  -- initialisation
  have hn3 : 3 ≤ P.n := Jordan.simple_three_le hGE.1
  have hW5 : 5 ≤ W := le_trans (by unfold hostWords; omega) hWh
  have hAW : c.nreg ALLOC ≤ W := hw.1 ALLOC
  obtain ⟨c₁, k₁, e₁, hk₁, i20, i21, i22, i23, i24, i12, i10, i11, i19, R₁, rr₁, m₁, rm₁, o₁⟩ :=
    init_exec (P := P) c hw hW5 (by omega) (by omega)
  have w₁ := e₁.wb_right
  have A₁ : c₁.nreg ALLOC = c.nreg ALLOC := R₁ _ (by left; decide) (by decide)
  have hI0 : OutI E 0 c₁ := by
    refine ⟨w₁, R₁ _ (by left; decide) (by decide), R₁ _ (by left; decide) (by decide),
      R₁ _ (by left; decide) (by decide), R₁ _ (by left; decide) (by decide),
      R₁ _ (by left; decide) (by decide), i10, i11, i19, i20, i21, i22, i23, i24, ⟨N, ?_⟩,
      fun a _ => by rw [m₁], by rw [A₁], by omega, ?_⟩
    · refine ⟨by rw [i12, m₁, A₁]; exact hNW, hNF, subset_rfl, ?_, hsg, by show N.nChords + 1 ≤ 2 ^ 0 * (K + 1); simp [hKd], fun h => ?_⟩
      · exact Model.DegLe.mono _ hdeg (by show d0 ≤ max D (d0 - 0); omega)
      · omega
    · rw [A₁]
      show c.nreg ALLOC + (d0 + 1 - 0) * (E.Br + 2) + 3 ≤ W
      have : (d0 + 1 - 0) * (E.Br + 2) = (E.Br + 2) * (E.d0 + 1) := by
        show (d0 + 1 - 0) * (E.Br + 2) = (E.Br + 2) * (d0 + 1); rw [Nat.sub_zero, mul_comm]
      omega
  -- the rounds
  have hH0 : RHist E (N.F M (Qof P)) c₁ := by
    intro N'' hN''
    rw [i12, m₁] at hN''
    rw [Gran.F_congr (NFLoc.nfAt_chords_eq hNW.nfAt hN'')]
    exact .refl
  obtain ⟨c₂, k₂, e₂, I₂, H₂, RF₂, hk₂⟩ := roundsR_exec hE hI0 hH0
  obtain ⟨N₂, hcur₂⟩ := I₂.cur
  -- the output
  obtain ⟨c₃, k₃, e₃, hk₃, h05, R₃, rr₃, m₃, rm₃, o₃⟩ := copy1_exec' (P := P) c₂ I₂.wb 80005 80012
  have RF₁ : RF dBands (c.nreg ALLOC) c c₁ k₁ :=
    rf_of_regs (fun r hr => R₁ r (by omega) (by omega)) rr₁ m₁ rm₁ o₁
  have RF₃ : RF dBands (c.nreg ALLOC) c₂ c₃ k₃ :=
    rf_of_regs (fun r hr => R₃ r (by omega)) rr₃ m₃ rm₃ o₃
  have RFall := RF₁.trans (RF₂.trans RF₃)
  refine ⟨c₃, k₁ + (k₂ + k₃), .seq e₁ (.seq e₂ e₃), ?_, ?_, RFall.to_frame⟩
  · show k₁ + (k₂ + k₃) ≤ _
    omega
  · intro M' N' hM' hN'
    have hMM : M = M' := NFLoc.modelDesc_unique hMD hM'
    subst hMM
    have hch := NFLoc.nfAt_chords_eq hNW.nfAt hN'
    have hFeq : N'.F M (Qof P) = N.F M (Qof P) := Gran.F_congr hch
    have hA3 : c₃.nreg ALLOC = c₂.nreg ALLOC := R₃ _ (by decide)
    have hKN' : N'.nChords = K := by
      show N'.chords.length = N.chords.length; rw [hch]
    refine ⟨N₂, ?_, ?_, hcur₂.nf, by rw [hFeq]; exact hcur₂.sub, ?_, hcur₂.sg, ?_, ?_⟩
    · show c.nreg ALLOC ≤ c₃.nreg 80005
      rw [h05]; exact hcur₂.fresh (by omega)
    · show NFWithin c₃.nmem (c₃.nreg 80005) (c₃.nreg ALLOC) N₂
      rw [h05, m₃, hA3]; exact hcur₂.nw
    · exact Model.DegLe.mono _ hcur₂.deg (by show max D (d0 - (d0 + 1)) ≤ D; omega)
    · have hs := hcur₂.size
      show N₂.nChords ≤ 2 ^ (d0 + 1) * (N'.nChords + 1)
      rw [hKN']
      have : E.d0 = d0 := rfl
      have : E.K₀ = K := rfl
      simp only [‹E.d0 = d0›, ‹E.K₀ = K›] at hs
      omega
    · rw [hFeq]; exact H₂ N₂ hcur₂.nw.nfAt

end

end Chazelle.Refinement
