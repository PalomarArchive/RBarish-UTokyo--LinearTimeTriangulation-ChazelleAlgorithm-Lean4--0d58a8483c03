module

public import Chazelle.Refinement.MachineLinkG
public import Chazelle.Refinement.Obs

/-!
# Refinement, part 13: the decoding ignores the guard register

The guarded program differs from the structured one by the register `chazelleT = 2^40` only
(`setT`).  The decoding of a merge call reads registers of band `bMerge` and memory, so it does
not see that register (`obsIO_setT`); hence a log related call by call by `GuardRel` decodes to
the same events (`forall₂_mergeObs_guard`).
-/

namespace Chazelle.Refinement

open Chazelle Chazelle.Core Chazelle.Machine Chazelle.Hardening.Program

@[expose] public section

theorem rd_setT_bMerge (v : ℕ) (c : Config) {i : ℕ} (hi : i < 10000) :
    rd (setT chazelleT v c) bMerge i = rd c bMerge i := by
  unfold rd
  exact setT_nreg_ne (by unfold bandReg bMerge chazelleT; omega)

/-- **The decoding does not read the guard register.** -/
theorem obsIO_setT (P : Polygon) (v v' : ℕ) (c c' : Config) (ev : Alg.MergeEv) :
    ObsIO P (setT chazelleT v c, setT chazelleT v' c') ev ↔ ObsIO P (c, c') ev := by
  unfold ObsIO
  simp only [rd_setT_bMerge v c (show 0 < 10000 by omega),
    rd_setT_bMerge v c (show 1 < 10000 by omega), rd_setT_bMerge v c (show 2 < 10000 by omega),
    rd_setT_bMerge v c (show 3 < 10000 by omega), rd_setT_bMerge v c (show 4 < 10000 by omega),
    rd_setT_bMerge v c (show 5 < 10000 by omega), rd_setT_bMerge v c (show 6 < 10000 by omega),
    rd_setT_bMerge v c (show 7 < 10000 by omega), rd_setT_bMerge v' c' (show 8 < 10000 by omega)]
  rfl

/-- A call and its guarded counterpart decode to the same events. -/
theorem mergeObs_guard {P : Polygon} {x x' : Call} (h : GuardRel P.n chazelleT x x')
    (ev : Alg.MergeEv) : MergeObs P x' ev ↔ MergeObs P x ev := by
  obtain ⟨v, v', -, -, h1, h2, -, -⟩ := h
  unfold MergeObs Call.io
  rw [h1, h2]
  exact obsIO_setT P v v' x.c x.c' ev

/-- **A log and its guarded counterpart decode to the same merge sequence.** -/
theorem forall₂_mergeObs_guard {P : Polygon} {L L' : List Call}
    (h : List.Forall₂ (GuardRel P.n chazelleT) L L') {l : List Alg.MergeEv}
    (hl : List.Forall₂ (MergeObs P) L l) : List.Forall₂ (MergeObs P) L' l := by
  induction h generalizing l with
  | nil => cases hl; exact .nil
  | cons hx _ ih =>
    cases hl with
    | cons h₁ h₂ => exact .cons ((mergeObs_guard hx _).2 h₁) (ih h₂)

end

end Chazelle.Refinement
