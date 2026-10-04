module

public import Chazelle.Core.DownPhaseDrvTMain
public import Chazelle.Core.DownPhaseDrvRRoundSpec
public import Chazelle.Core.DownPhaseDrvRPlB
public import Chazelle.Refinement.HookDet

/-!
# Refinement, down phase: the transition (closed part)

The transition `DrvT.transS` of the down phase has no merge call (`NoHook`, empty log).  What the
refinement needs from it is the **submap it starts the levels with**: the pieces
`Trans.pieces Q S_top` of the chords of the up-phase submap `S_top` of the top chain (paper §4.2,
the transition from the top chain to the interior of `Q`; `DrvT.famOf_transL`, T-R1).  The
existing contract `DrvR.TransSpec` only gives the level invariant `Inv(p)` (degree, weight,
count), so the family is read off here, by determinism:

* `DrvFam P c S`: the **current submap of the driver** in configuration `c`: the chord list at
  register `210002` (length at `210003`) of band `bDownDrv` has the family `S` (`famOf`); it is
  determined by the memory (`DrvFam.unique`), and every `StateAt` gives it (`DrvFam.of_stateAt`);
* `transS_run`: from the precondition of `TransSpec` and its budget, `transS` runs and ends with
  the current submap `Trans.pieces Q S_top` (the steps of `DrvT.transSpec_of`, keeping only the
  chord list);
* **`transS_fam`**: every run of `transS` from such a configuration ends there (`Exec.det`).
-/

namespace Chazelle.Refinement

open Machine Chazelle Chazelle.Core Machine.Stmt Programs BuildRam
open BuildRegions (famOf)

@[expose] public section

/-! ## The current submap of the driver -/

/-- **The current submap of the down-phase driver** in configuration `c`: the chord list `L` at
register `210002` of band `bDownDrv` (its length at `210003`) has the chord family `S`
(`famOf (interiorModel Q) Q L`, `Q = Qof P`; the family of `buildNF I Q L E`, `DrvT.F_buildNF`). -/
def DrvFam (P : Polygon) (c : Config) (S : Set (Set Point)) : Prop :=
  ∃ L : List (ℕ × ℕ × ℕ), c.nreg 210003 = L.length ∧ ChordListAt c.nmem (c.nreg 210002) L ∧
    famOf (interiorModel (Qof P)) (Qof P) L = S

/-- The current submap is determined by the configuration. -/
theorem DrvFam.unique {P : Polygon} {c : Config} {S S' : Set (Set Point)} (h : DrvFam P c S)
    (h' : DrvFam P c S') : S = S' := by
  obtain ⟨L, h3, hL, rfl⟩ := h
  obtain ⟨L', h3', hL', rfl⟩ := h'
  rw [BuildNF.chordListAt_unique hL hL' (h3.symm.trans h3')]

/-- The level state `StateAt` gives the current submap (the family of `buildNF I Q L E`). -/
theorem DrvFam.of_stateAt {P : Polygon} {c : Config} {L : List (ℕ × ℕ × ℕ)} {E : List ℕ}
    (h : DrvR.StateAt P c L E) :
    DrvFam P c ((BuildNF.buildNF (interiorModel (Qof P)) (Qof P) L E).F (interiorModel (Qof P))
      (Qof P)) :=
  ⟨L, h.2.2.1, h.2.2.2.2.1.holds, (DrvT.F_buildNF _ _ _ _).symm⟩

/-- The level invariant `InvAt` gives a current submap (the family it bounds). -/
theorem DrvFam.of_invAt {cnt : ℕ → ℕ} {P : Polygon} {c : Config} {lam : ℕ}
    (h : DrvR.InvAt cnt P c lam) : ∃ L E, DrvR.StateAt P c L E ∧
      DrvFam P c ((BuildNF.buildNF (interiorModel (Qof P)) (Qof P) L E).F
        (interiorModel (Qof P)) (Qof P)) := by
  obtain ⟨hD, hDa, L, E, hK, hLb, hLa, hEb, hEa, hok, hperm, hsort, hN, -, -, -⟩ := h
  have hS : DrvR.StateAt P c L E := ⟨hD, hDa, hK, hLb, hLa, hEb, hEa, hok, hperm, hsort, hN⟩
  exact ⟨L, E, hS, DrvFam.of_stateAt hS⟩

/-- The current submap depends only on the registers `210002`, `210003` and the memory there. -/
theorem DrvFam.transport {P : Polygon} {c c' : Config} {S : Set (Set Point)} (h : DrvFam P c S)
    (h2 : c'.nreg 210002 = c.nreg 210002) (h3 : c'.nreg 210003 = c.nreg 210003)
    (hm : ∀ a, c.nreg 210002 ≤ a → a < c.nreg 210002 + 3 * c.nreg 210003 →
      c'.nmem a = c.nmem a) : DrvFam P c' S := by
  obtain ⟨L, hK, hL, rfl⟩ := h
  refine ⟨L, by rw [h3, hK], ?_, rfl⟩
  rw [h2]
  exact DrvR.clAt_congr hL fun x hx1 hx2 => hm x hx1 (by rw [hK]; omega)

/-! ## The transition -/

section trans

variable {P : Polygon} {W : ℕ}

set_option maxHeartbeats 8000000 in
/-- **The run of the transition** (the steps of `DrvT.transSpec_of`): from the precondition of
`TransSpec` (the canonical normal form `N` of the top chain `C` at `coreReg 2`) and its budget,
`transS` runs and ends with the current submap `Trans.pieces Q (N.F (chainModel C) Q)`. -/
theorem transS_run {X : MemCtx} {c : Config} (hw : WordsBounded W c) (hE : DrvR.EnvD X P W c)
    {C : Chain} {N : NF} (hC : TopChain P C)
    (hNr : Robust (c.nreg ALLOC) c.nmem (fun m => NFAt m (c.nreg (coreReg 2)) N))
    (hN : IsCanonicalNF (chainModel C) (Qof P) N (topGran P.n) 4)
    (hroom : c.nreg ALLOC + DrvT.κT * (P.n + 1) ≤ W) :
    ∃ c' k, Exec P W DrvT.transS c c' k ∧
      DrvFam P c' (Trans.pieces (Qof P) (N.F (chainModel C) (Qof P))) := by
  classical
  obtain ⟨hG, hW3, hWh, -, -, -⟩ := hE
  have hQ : (Qof P).Simple := (shearInvariance (epsOf P) P).1 hG.1
  have hn : (Qof P).n = P.n := shear_n _ _
  have hn3 : 3 ≤ P.n := by have := hQ.1; rwa [hn] at this
  have hCm : C.m = P.n - 1 := by have := hC.2.2; omega
  set li := decide (Mountain.LeftInside (Qof P)) with hli_def
  have hli : li = true ↔ Mountain.LeftInside (Qof P) := decide_eq_true_iff
  obtain ⟨hok, hdeg, hwt, hlen, hcount⟩ := DrvT.trans_math hG hC hN hli
  set L := DrvT.transL li P.n (DrvT.c0 C li) (DrvT.triplesOf N) with hL
  set K₀ := N.chords.length with hK₀
  have hFK : (N.F (chainModel C) (Qof P)).ncard = K₀ := DrvT.ncard_F hN.1.2.1
  rw [hFK] at hlen hcount
  have hcost := DrvT.trans_cost_le hn3 hlen hcount
  set A := c.nreg ALLOC with hA
  -- 1. the bit
  obtain ⟨c₁, k₁, e₁, hk₁, b1, b2, F₁, m₁⟩ := DrvT.orientT_exec hG hW3 c hw
  have hb₁ : c₁.nreg 190001 = if li then 1 else 0 := DrvT.bit_eq b1 b2
  have hA₁ : c₁.nreg ALLOC = A := F₁.1 _ (by decide)
  -- 2. the shift
  obtain ⟨c₂, k₂, e₂, hk₂, v10, v14, v15, v16, v01, F₂, m₂⟩ :=
    DrvT.c0S_exec hG hWh hC (li := li) c₁ e₁.wb_right hb₁
      (by rw [hA₁]; unfold DrvT.κT at hroom; omega)
  have hA₂ : c₂.nreg ALLOC = A := by rw [F₂.1 _ (by decide), hA₁]
  have hcore₂ : c₂.nreg 230002 = c.nreg (coreReg 2) := by
    rw [F₂.1 _ (by decide), F₁.1 _ (by decide)]; rfl
  have hlow₂ : ∀ a, a < A → c₂.nmem a = c.nmem a := fun a ha => by
    rw [m₂ a (by rw [hA₁]; exact ha), m₁]
  have hNr₂ : Robust (c₂.nreg ALLOC) c₂.nmem (fun m => NFAt m (c₂.nreg 230002) N) := by
    rw [hA₂, hcore₂]; exact hNr.transport hlow₂
  -- 3. the filter
  obtain ⟨c₃, k₃, e₃, hk₃, hk₃', f21, f22, f36, f99, fCL, fD0, fD1, fmem, fg, frr, frm, fo⟩ :=
    DrvT.filtS_exec c₂ e₂.wb_right (n := P.n) (c₀ := DrvT.c0 C li) hNr₂ v01 (by rw [v10, hCm])
      v14 (by rw [v15, hCm]) v16 (by rw [hA₂]; omega)
  rw [hA₂] at f21 f22 f99 fCL fD0 fD1 fmem
  -- 4. the inputs of the build
  obtain ⟨c₄, k₄, e₄, hk₄, s0, s1, s2, F₄, m₄⟩ := DrvT.setB_exec (P := P) c₃ e₃.wb_right
  have hA₄ : c₄.nreg ALLOC = A + 6 + 3 * K₀ := by rw [F₄.1 _ (by decide), f99]
  have hlenK : L.length ≤ K₀ := by
    have := DrvT.transL_length_le li P.n (DrvT.c0 C li) (DrvT.triplesOf N)
    unfold DrvT.triplesOf at this; rw [List.length_map] at this; exact this
  -- 5. the build
  have hdesc : ModelDescAt c₄.nmem A (Qof P) (interiorModel (Qof P)) := by
    right
    refine ⟨by rw [m₄, fD0], ?_, rfl⟩
    rw [m₄, fD1]
    cases h : li
    · simp only [Bool.false_eq_true, ite_false]
      exact ⟨fun h0 => absurd h0 (by norm_num), fun h1 => by
        have := hli.2 h1; rw [h] at this; exact absurd this (by simp)⟩
    · simp only [ite_true]
      exact ⟨fun _ => hli.1 h, fun _ => trivial⟩
  obtain ⟨c₅, k₅, e₅, hk₅, -, g₅, F₅⟩ :=
    DrvT.buildT_exec hG hWh c₄ e₄.wb_right (M := interiorModel (Qof P)) (L := L) (D := A)
      (B := A + 6) (by rw [hA₄]; exact ⟨by omega, fun h => by rw [m₄, fD0] at h; omega⟩)
      hdesc (Or.inr ⟨_, hQ, rfl⟩) hok (by rw [m₄]; exact fCL) (by rw [hA₄]; omega)
      (by rw [s0, f21]) (by rw [s1, f22]) (by rw [s2, f36])
      (by rw [hA₄]; unfold DrvT.κT at hcost hroom; omega)
  -- 6. the registers of the driver
  obtain ⟨c₆, k₆, e₆, hk₆, -, w2, w3, -, -, -, m₆⟩ := DrvT.finT_exec (P := P) c₅ e₅.wb_right
  have h5 : ∀ r, 190021 ≤ r → r ≤ 190036 → c₅.nreg r = c₄.nreg r := fun r h1 h2 =>
    g₅ r (by rw [DrvT.band_of_range (lo := 19) (by omega) (by omega)]; simp [bBuild, bSort, bSign])
      (by unfold ALLOC; omega) (by omega)
  have r2 : c₆.nreg 210002 = A + 6 := by
    rw [w2, h5 _ (by norm_num) (by norm_num), F₄.1 _ (by decide), f22]
  have r3 : c₆.nreg 210003 = L.length := by
    rw [w3, h5 _ (by norm_num) (by norm_num), F₄.1 _ (by decide), f36]
  have hlow₅ : ∀ a, a < c₄.nreg ALLOC → c₆.nmem a = c₃.nmem a := fun a ha => by
    rw [m₆, F₅.2.2.1 a ha, m₄]
  refine ⟨c₆, k₁ + (k₂ + (k₃ + (k₄ + (k₅ + k₆)))),
    .seq e₁ (.seq e₂ (.seq e₃ (.seq e₄ (.seq e₅ e₆)))), L, r3, ?_, ?_⟩
  · rw [r2]
    exact DrvR.clAt_congr fCL fun x hx1 hx2 => hlow₅ x (by rw [hA₄]; omega)
  · -- (T-R1)
    have T : Trans.Top (Qof P) C := ⟨hC.1, hC.2.1, by rw [hn]; exact hC.2.2⟩
    have hD : Trans.DistinctH (Qof P) := (goodShear_epsOf hG.2).2.1
    have := DrvT.famOf_transL hQ T hD hli hN.1
    rw [hn] at this
    exact this

/-- **The transition ends with the pieces of the top chain's submap** (by determinism, for every
run of `transS` from a configuration satisfying the precondition of `TransSpec` within its
budget). -/
theorem transS_fam {X : MemCtx} {c : Config} (hw : WordsBounded W c) (hE : DrvR.EnvD X P W c)
    {C : Chain} {N : NF} (hC : TopChain P C)
    (hNr : Robust (c.nreg ALLOC) c.nmem (fun m => NFAt m (c.nreg (coreReg 2)) N))
    (hN : IsCanonicalNF (chainModel C) (Qof P) N (topGran P.n) 4)
    (hroom : c.nreg ALLOC + DrvT.κT * (P.n + 1) ≤ W) {c' : Config} {k : ℕ}
    (e : Exec P W DrvT.transS c c' k) :
    DrvFam P c' (Trans.pieces (Qof P) (N.F (chainModel C) (Qof P))) := by
  obtain ⟨c₀, k₀, e₀, h₀⟩ := transS_run hw hE hC hNr hN hroom
  obtain ⟨rfl, -⟩ := e₀.det e
  exact h₀

end trans

end

end Chazelle.Refinement
