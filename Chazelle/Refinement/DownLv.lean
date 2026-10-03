module

public import Chazelle.Refinement.DownLvBody
public import Chazelle.Refinement.HookLoop
public import Chazelle.Refinement.Alg.MergeEv

/-!
# Refinement, down phase: the region loop of a level, its log

The region loop of a level (`DrvR.lvLoop sH sR sX`) runs, for every region `r = 0 … K` of the
current normal form, the host RAM, the region procedure (the only part with merge calls), the
extraction and the table entry.  Its template has the region procedure as a template `sRT`
(`sRT.fill h` the region procedure, `h` the merge procedure).

**`lvLoop_log`**: for every observed run of the loop from `LvInv … 0`, the loop ends with
`LvInv … (K + 1)` and its log is the concatenation, region by region, of the logs of the region
procedure; region `r` contributes a run `RRun H_r evs_r S_r` of the abstract region procedure
on the host `H_r = regHost li n N r` (a hypothesis `hRlog`, the log contract of the region
procedure, `RegMeetsH` (`DownRg`)), and the kept list stored in the table entry `r` decodes to
`Extract.kept (reg r) S_r`.

Tools: `ExecH.seq_split` (inversion of a sequence), `ExecH.whileLtN_induct` (induction along an
observed run of a loop with an invariant on the calls so far), `RegMem.unique`.
-/

namespace Chazelle.Refinement

open Machine Chazelle Chazelle.Core Machine.Stmt Programs DrvR

@[expose] public section

/-! ## Inversion of observed runs -/

namespace ExecH

variable {P : Polygon} {W : ℕ} {R : Config → Config → ℕ → Prop}

/-- **Inversion of a sequence.** -/
theorem seq_split {s t : Stmt} {c c₂ : Config} {k : ℕ} {L : List Call}
    (e : ExecH P W R (.seq s t) c c₂ k L) :
    ∃ c₁ k₁ k₂ L₁ L₂, ExecH P W R s c c₁ k₁ L₁ ∧ ExecH P W R t c₁ c₂ k₂ L₂ ∧ k = k₁ + k₂ ∧
      L = L₁ ++ L₂.map (Call.shift k₁) := by
  cases e with
  | seq e₁ e₂ => exact ⟨_, _, _, _, _, e₁, e₂, rfl, rfl⟩

/-- **Induction along an observed run of a `whileLtN` loop**: an invariant `I c l` on the
configuration at a test and the calls `l` so far (entry and exit pairs), kept by every observed
run of the body started when the test holds, holds at the end, where the test fails. -/
theorem whileLtN_induct {a b : ℕ} {body : Stmt} (I : Config → List (Config × Config) → Prop)
    (hstep : ∀ c l c' k L, I c l → c.nreg a < c.nreg b → ExecH P W R body c c' k L →
      I c' (l ++ L.map Call.io))
    {c c' : Config} {k : ℕ} {L : List Call} (e : ExecH P W R (.whileLtN a b body) c c' k L)
    {l : List (Config × Config)} (hc : I c l) :
    I c' (l ++ L.map Call.io) ∧ ¬ c'.nreg a < c'.nreg b := by
  generalize hs : Stmt.whileLtN a b body = s at e
  induction e generalizing l with
  | whileLtN_false ht _ =>
    simp only [Stmt.whileLtN.injEq] at hs
    obtain ⟨rfl, rfl, -⟩ := hs
    exact ⟨by simpa using hc, ht⟩
  | whileLtN_true ht eb _ _ ih₂ =>
    simp only [Stmt.whileLtN.injEq] at hs
    obtain ⟨rfl, rfl, rfl⟩ := hs
    obtain ⟨h1, h2⟩ := ih₂ (hstep _ _ _ _ _ hc ht eb) rfl
    refine ⟨?_, h2⟩
    simpa [List.map_append, List.append_assoc] using h1
  | _ => cases hs

end ExecH

/-! ## The table of the kept lists -/

/-- The kept list of a table entry is determined by the memory. -/
theorem RegMem.unique {m : ℕ → ℕ} {A A' T B : ℕ} {Q : Polygon} {N : NF} {r : ℕ}
    {Lx Lx' : List (ℕ × ℕ × ℕ)} (h : RegMem m A T B Q N r Lx) (h' : RegMem m A' T B Q N r Lx') :
    Lx = Lx' :=
  BuildNF.chordListAt_unique h.2.2.2.1 h'.2.2.2.1 (h.1.symm.trans h'.1)

/-! ## The region loop -/

section loop

variable {P : Polygon} {W : ℕ}

open Classical in
/-- **The log invariant of the region loop** after `j` regions: `LvInv`, `j ≤ K + 1`, and
region data: the calls so far decode to the merges of the regions `r < j` in order, region `r`
is a run `RRun H_r evs_r S_r` on its host, and the kept list in its table entry decodes to
`Extract.kept (reg r) S_r`. -/
noncomputable def LvLogInv (O : OracleIface) (P : Polygon) (W : ℕ) (c₁ : Config) (L : List (ℕ × ℕ × ℕ))
    (E : List ℕ) (reg : ℕ → Set Point) (Kb : ℕ)
    (RRun : Host → List Alg.MergeEv → Set (Set Point) → Prop) (j : ℕ) (c : Config)
    (l : List (Config × Config)) : Prop :=
  j ≤ L.length + 1 ∧ LvInv O P W c₁ L E reg Kb j c ∧
    ∃ (evs : ℕ → List Alg.MergeEv) (SR : ℕ → Set (Set Point)),
      LogDec P l ((List.range j).flatMap evs) ∧
      ∀ r, r < j →
        RRun (regHost (decide (Mountain.LeftInside (Qof P))) (Qof P).n
          (BuildNF.buildNF (interiorModel (Qof P)) (Qof P) L E) r) (evs r) (SR r) ∧
        ∀ Lx : List (ℕ × ℕ × ℕ),
          RegMem c.nmem (c.nreg ALLOC) (c₁.nreg 211009) (c₁.nreg ALLOC) (Qof P)
            (BuildNF.buildNF (interiorModel (Qof P)) (Qof P) L E) r Lx →
          {x | ∃ y ∈ Lx, x = (recOf y).toSet (interiorModel (Qof P)) (Qof P)} =
            Extract.kept (reg r) (SR r)

/-- The hook-free blocks of an iteration. -/
theorem noHook_lvRegA : NoHook lvRegA := NoHook.of_hookFreeB (by decide)
theorem noHook_lvRegB : NoHook lvRegB := NoHook.of_hookFreeB (by decide)
theorem noHook_lvRest {sX : Stmt} (hX : NoHook sX) : NoHook (lvRest sX) :=
  .seq (NoHook.of_hookFreeB (by decide)) (.seq hX (.seq (NoHook.of_hookFreeB (by decide))
    (NoHook.of_hookFreeB (by decide))))

/-- **The log contract of the region procedure** used by the loop (`RegMeetsH` (`DownRg`), at
the configurations of the loop): from the region precondition within its budget, at merge grade
`μ = nextLvl λ`, piece granularity `γ₀`, the up-phase handle and the memory below the table of
the context, every observed run of the region template logs the merges of a run
`RRun H evs S_R` on the host `H` it reads, and ends with a normal form at `219211` decoding to
`S_R` for the host chain. -/
def RegLog (O : OracleIface) (P : Polygon) (W : ℕ) (h sRT : Stmt) (κR : ℕ) (c₁ : Config)
    (lam : ℕ) (RRun : Host → List Alg.MergeEv → Set (Set Point) → Prop) : Prop :=
  ∀ cB : Config, RegPre O P W cB → cB.nreg ALLOC + κR * (lemma41Nat (cB.nreg 219202) + 1) ≤ W →
    cB.nreg 219202 = nextLvl lam →
    cB.nreg 219204 = 3 * 2 ^ (Cost.ceilBeta (nextLvl lam) + 10) →
    cB.nreg 219205 = c₁.nreg (coreReg 1) →
    (∀ a, a < c₁.nreg 211009 → cB.nmem a = c₁.nmem a) →
    ∀ cR kR LR, ExecH P W (Exec P W h) sRT cB cR kR LR →
    ∀ H : Host, HostAt cB.nmem (cB.nreg 219200) H →
      ∃ evs SR, LogDec P (LR.map Call.io) evs ∧ RRun H evs SR ∧
        ∀ (N : NF) (C : Chain), NFAt cR.nmem (cR.nreg 219211) N → C.P = H.poly (Qof P) →
          C.s = 0 → C.m + 1 = C.P.n → N.F (chainModel C) (Qof P) = SR

open Classical in
/-- **One iteration of the region loop, observed.** -/
theorem lvBody_log {O : OracleIface} {h sH sRT sX : Stmt} {κH κR κX : ℕ}
    (hNH : NoHook sH) (hNX : NoHook sX)
    (hH : HostMeets sH κH) (hR : RegMeets O (sRT.fill h) κR) (hX : ExtMeets sX κX)
    (hR1 : HostR1Spec) (hLM : LevelMathSpec)
    {c₁ : Config} {L : List (ℕ × ℕ × ℕ)} {E : List ℕ} {reg : ℕ → Set Point} {lam : ℕ}
    (ctx : LvCtx O P W c₁ L E reg lam) {Kb : ℕ}
    (hKb : 30 + κH + κR * (lemma41Nat (nextLvl lam) + 1) + κX * (lvNch (nextLvl lam) + 1) +
      lvNch (nextLvl lam) ≤ Kb)
    (hroom : c₁.nreg ALLOC + (L.length + 1) * Kb ≤ W)
    {RRun : Host → List Alg.MergeEv → Set (Set Point) → Prop}
    (hRlog : RegLog O P W h sRT κR c₁ lam RRun)
    {j : ℕ} {c : Config} {l : List (Config × Config)}
    (hI : LvLogInv O P W c₁ L E reg Kb RRun j c l) (hj : j < L.length + 1)
    {c' : Config} {k : ℕ} {Lb : List Call}
    (e : ExecH P W (Exec P W h) (lvBody sH sRT sX) c c' k Lb) :
    LvLogInv O P W c₁ L E reg Kb RRun (j + 1) c' (l ++ Lb.map Call.io) := by
  obtain ⟨-, hinv, evs, SR, hdec, hreg⟩ := hI
  rw [lvBody_eq] at e
  -- the pieces of the observed run
  obtain ⟨cA, kA, k₁, LA, L₁, eA, e₁, -, rfl⟩ := e.seq_split
  obtain ⟨cH, kH, k₂, LH, L₂, eH, e₂, -, rfl⟩ := e₁.seq_split
  obtain ⟨cB, kB, k₃, LB, L₃, eB, e₃, -, rfl⟩ := e₂.seq_split
  obtain ⟨cR, kR, kD, LR, LD, eR, eD, -, rfl⟩ := e₃.seq_split
  obtain ⟨xA, rfl⟩ := eA.noHook_toExec noHook_lvRegA
  obtain ⟨xH, rfl⟩ := eH.noHook_toExec hNH
  obtain ⟨xB, rfl⟩ := eB.noHook_toExec noHook_lvRegB
  obtain ⟨xD, rfl⟩ := eD.noHook_toExec (noHook_lvRest hNX)
  have xR : Exec P W (sRT.fill h) cB cR kR := eR.erase
  -- the facts of the iteration
  obtain ⟨hpre, hbud, h02, h04, h05, hmB, hHost, hrest⟩ :=
    lvBody_det hH hR hX hR1 hLM ctx hKb hroom hj hinv xA xH xB
  obtain ⟨hinv', hAA, hmD, ⟨NR, C, hNR, hCP, hCs, hCm⟩, hkept⟩ := hrest xR xD
  have hinv0 := hinv
  obtain ⟨-, -, -, -, hmem, -, -, -, -, hA1, -, C₀, NR₀, γR₀, Lx₀, -, -, -, hdat⟩ := hinv0
  -- the log of the region
  obtain ⟨evR, SRj, hdecR, hrun, hNF⟩ := hRlog cB hpre hbud h02 h04 h05
    (fun a ha => (hmB a (by have := ctx.r09; omega)).trans (hmem a ha)) cR kR LR eR _ hHost
  refine ⟨by omega, hinv', fun r => if r = j then evR else evs r,
    fun r => if r = j then SRj else SR r, ?_, fun r hr => ?_⟩
  · -- the log
    have e1 : (List.range j).flatMap (fun r => if r = j then evR else evs r) =
        (List.range j).flatMap evs :=
      List.flatMap_congr (fun r hr => by
        simp only [show r ≠ j by have := List.mem_range.1 hr; omega, ↓reduceIte])
    rw [List.range_succ, List.flatMap_append, e1, List.flatMap_singleton]
    simp only [↓reduceIte, List.map_append, List.nil_append, List.map_nil, List.append_nil,
      Call.io_map_shift]
    exact hdec.append hdecR
  · by_cases hrj : r = j
    · subst hrj
      simp only [↓reduceIte]
      refine ⟨hrun, fun Lx hRM => ?_⟩
      rw [hkept NR hNR C hCP hCs hCm Lx hRM, hNF NR C hNR hCP hCs hCm]
    · simp only [hrj, ↓reduceIte]
      have hr' : r < j := by omega
      obtain ⟨hrun_r, hkept_r⟩ := hreg r hr'
      refine ⟨hrun_r, fun Lx hRM => ?_⟩
      have hT9 : c₁.nreg 211009 + 3 * (L.length + 1) = c₁.nreg ALLOC := ctx.r09
      have hold := (hdat r hr').2
      have hnew := hold.transport (m' := c'.nmem) (by omega) (fun a ha => hmD a ha.1 (by
          by_cases hB : a < c₁.nreg ALLOC
          · have := ha.2 hB; omega
          · right; omega)) hAA
      rw [← RegMem.unique hnew hRM]
      exact hkept_r _ hold

/-- **The region loop, observed**: every observed run of the loop from `LvInv … 0` ends with the
log invariant after all `K + 1` regions, the log being the whole log of the loop. -/
theorem lvLoop_log {O : OracleIface} {h sH sRT sX : Stmt} {κH κR κX : ℕ}
    (hNH : NoHook sH) (hNX : NoHook sX)
    (hH : HostMeets sH κH) (hR : RegMeets O (sRT.fill h) κR) (hX : ExtMeets sX κX)
    (hR1 : HostR1Spec) (hLM : LevelMathSpec)
    {c₁ : Config} {L : List (ℕ × ℕ × ℕ)} {E : List ℕ} {reg : ℕ → Set Point} {lam : ℕ}
    (ctx : LvCtx O P W c₁ L E reg lam) {Kb : ℕ}
    (hKb : 30 + κH + κR * (lemma41Nat (nextLvl lam) + 1) + κX * (lvNch (nextLvl lam) + 1) +
      lvNch (nextLvl lam) ≤ Kb)
    (hroom : c₁.nreg ALLOC + (L.length + 1) * Kb ≤ W)
    {RRun : Host → List Alg.MergeEv → Set (Set Point) → Prop}
    (hRlog : RegLog O P W h sRT κR c₁ lam RRun)
    {c : Config} (hinv0 : LvInv O P W c₁ L E reg Kb 0 c)
    {c' : Config} {k : ℕ} {Lg : List Call}
    (e : ExecH P W (Exec P W h) (lvLoop sH sRT sX) c c' k Lg) :
    LvLogInv O P W c₁ L E reg Kb RRun (L.length + 1) c' (Lg.map Call.io) := by
  have e' : ExecH P W (Exec P W h) (.whileLtN 211010 211011 (lvBody sH sRT sX)) c c' k Lg := e
  obtain ⟨⟨j, hI⟩, ht⟩ := ExecH.whileLtN_induct
    (fun c l => ∃ j, LvLogInv O P W c₁ L E reg Kb RRun j c l)
    (fun c l c' k Lb ⟨j, hI⟩ ht eb => by
      have hj : j < L.length + 1 := by
        have h10 := hI.2.1.2.1
        have h11 := hI.2.1.2.2.1
        omega
      exact ⟨j + 1, lvBody_log hNH hNX hH hR hX hR1 hLM ctx hKb hroom hRlog hI hj eb⟩)
    e' (l := []) ⟨0, Nat.zero_le _, hinv0, fun _ => [], fun _ => ∅, by simp [LogDec],
      fun r hr => absurd hr (Nat.not_lt_zero r)⟩
  have h10 := hI.2.1.2.1
  have h11 := hI.2.1.2.2.1
  have hj : j = L.length + 1 := by have := hI.1; omega
  subst hj
  simpa using hI

end loop

end

end Chazelle.Refinement
