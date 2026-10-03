# Refinement, down phase: plan

Status: plan, carried out; the down-phase part of `Chazelle.Refinement.chazelleProgram_refines`
follows it.  Where the plan and the Lean files differ, the files are the reference (e.g.
`Alg.LevelRestored` gained the clause of review finding R3, `refinement-alg-review.md`).
Scope: work package R-down of the design, §8 (`docs/hardening/refinement-design.md`).

## 0. Where the merges are

```
chzDownH  = downS transS chzLevelH chzBase (2^30+2)
          = transS ; (lamP ; guardS) ; while 15 < g (chzLevelH ; lamNext ; guardS) ; chzBase ; copy
chzLevelH = lvPar ; lvLoop hostS (rgS pieceT hook) xS ; tailS sortedStmt (roundsS findS sortedStmt)
pieceT    = pieceS (l41S hook) chzBrute buildStmt chzGran
rgS sp sM = rgInit0 ; plS ; rgPad ; rgInit1 ; lfLoop sp sM ; finCon sp sM ; rgOut
lfLoop    = while (lfLoad ; conS ; lfS ; lfAdv)      conS, lfS, finCon : (args ; pcS sp sM)
pcS sp sM = pcArgs ; sp ; if first then pcFirst else (block ; mgStep sM)
mgStep sM = mgTop ; mgDesc ; mgArgs ; sM ; mgOut                   <- merge call 1
pieceS sL … = frontS ; listS sL sB ; buildS ; granS
listS     = if conn then connS else leafS ;  leafS = (if len<65 then bruteCall else l41Call sL) ; dropS
l41Call sL = clogS ; args ; sL ; copy                               <- Lemma 4.1 merges (R-up)
```

Everything else (transS, lvPar, hostS, xS, the tail, chzBase, chzBrute, buildStmt, chzGran,
plS, …) is closed: `NoHook`, empty log. No merge happens in the transition, in the tail
(restoration uses only the oracles), or in the base case.

## 1. Method: log-only ports by determinism

The existing driver lemmas (`mgStep_exec`, `pcS_exec`, `lfBody_exec`, `rgS_run`, `pieceSpec_of`,
`lvBody_exec`, `levelSpec_of_loop`, `downPhaseH_of_parts`, …) are stated for `Exec` of the
filled programs and already give post, cost and frame.  Instead of restating them with `ExecH`
(re-proving costs and frames), each port proves a **log lemma**:

```
X_log : (hypotheses of X_exec at c) → ∀ c' k L, ExecH P W (callsOf chzMerge P W) Xᵀ c c' k L →
        Good c c' L
```

by inverting the `ExecH` derivation along the structure of the template `Xᵀ` and identifying
each intermediate configuration with the one given by the existing component lemma
(`Exec.det` on `e.erase`).  Closed parts contribute `[]` (`NoHook`).  Loops: induction on the
`ExecH` derivation with the existing invariant (`LInv`, `LvInv`, `LoopI`) plus a log component.
The final `down_meetsH` then combines the existing `DownPhaseSpecH` proof of `chzDown`
(existence, post, cost, frame), `exec_fill_iff`, `ExecH.det` and `down_log`.

Generic tools needed (from R-core, or else in `Refinement/DownLib.lean`):
`Exec.det`; `ExecH.nil_of_noHook`; inversion lemmas `ExecH.seq_inv`/`if_inv`/hook;
a while-induction principle for `ExecH`; `MergeObs` invariant under `Call.shift`.

Concrete component facts (the `Meets` judgements of `hostS`, `xS`, `chzBrute`, `buildStmt`,
`chzGran`, `sortedStmt`, the rounds, `transS`, `chzBase`, the merge `chzMerge` as
`L41.MergeMeets … (gradeCtx O) OkModel`), for the *concrete* statements: the existing theorems
only give `∃ s κ, …`; obtain them with `exists_witness%` / `exists_body`
(`Hardening/Program/Extract.lean`, `import all` of the spine), as `Correct.lean` does.
(The down phase needs this "instances" file too.)

Needed from R-core, for one merge call: from the entry facts of `mgStep_exec`
(`MergePre (gradeCtx O) OkModel`, `JunctionAt … J`, `NFAt` of `N₁ N₂`, registers 5–7) and
`Exec chzMerge c c' k`: `MergeObs P ⟨t,c,c',k⟩ ev` and `Alg.MergeStep Q ev…` for
`ev = ⟨J, N₁.F (chainModel J.left) Q, N₂.F …, γ, γ+1, D, N'.F (chainModel J.whole) Q⟩`.
Needed from R-up: the log lemma of `L41.l41S hook` (`Good`: the log decodes to `Alg.L41 …` whose
root is the output NF), and how the grade table is decoded from memory (`gradeCtx O`).

## 2. The abstract model `Alg.Down` (namespace `Chazelle.Refinement.Alg`)

Mathematical data only: `Polygon`, `Chain`, `Junction`, chord families, `Host` (the host
description of `Core/SpecNF`, a list of runs of `Q` vertices and points), grades.

| notion | definition | data from |
|---|---|---|
| levels | `λ₀ = topGrade n`; while `16 ≤ λ ∧ n₀ ≤ n`: `μ = ⌈βλ⌉+11`, `λ := μ` | `downS`, `levelBody_step`, `nextLvl` |
| transition | `S₀ = Trans.pieces Q S_top` (`S_top` = up-phase submap of the top chain) | `Trans.transition`, `famOf_transL` (strengthened `transSpec_of`) |
| regions of the current submap | an enumeration `Rs` (no repetition) of `(interiorModel Q).regions S` | `RegionCorr` of `buildNF` (`isNF_build`) |
| host `R*` | `HostFor Q S R H`: `HostWF`, simple polygon `H.poly Q`, interior `R`, boundary `⊆ ∂Q ∪ ⋃S`, the vertices of `hostPoly Q S R` among its vertices; chain `C_R = ⟨H.poly Q, 0, #pts−1⟩` | `HostR1Spec` (`hostR1Spec`, proved) |
| pieces | `hostPieces n μ H`: for each leaf `(s,len,a)` of `hostLeaves n 2^μ 0 H` the connector `[pos,s]` if non-empty then the leaf; the last connector `[pos,#pts−1]` | `plS`, `lfLoop`, `finCon` (`hostLeaves`, `DrvR`) |
| piece submaps | connector: `∅`; leaf `len < 65`: brute-force submap `S₀` of `⟨Q,a,len⟩` (γ' = 1 or 2, cap 4); leaf `len ≥ 65`: root of `Alg.L41 Q T a len ⌈log₂ len⌉`; then `Sp ⊆ boxT ⟨Q,a,len⟩ C' S₀`, `γ₀`-canonical, cap 4, in `chainModel C'` (`C' = ⟨H.poly Q, s, len⟩`) | `pieceSpec_of` (strengthened: `N₂.F ⊆ N₁.F = famOf (dropWalls …)`), `boxTransport_nf` |
| box transport | `boxT C C' S = (phi C C' '' ·) '' {c ∈ S | c not wall-to-wall}` (wall-to-wall: `hseg y (−R) R`) | `BoxT.toSet_eq`, `inBand_dropWalls`; bridge lemma `famOf_dropWalls_eq_boxT` (new, ~200 lines) |
| merge along `R*` | first piece = accumulated chain (granularity `γ₀`); piece `i ≥ 1` merged: junction `⟨H.poly Q, 0, pos, len⟩`, inputs (acc, piece), `γ₀+i−1 → γ₀+i`, cap `130` | `pcS_exec`, `mgStep_exec` |
| region submap | the last accumulated submap `S_R` | `rgS_run` |
| extraction | `kept R S_R = {c ∈ S_R | (c ∩ R).Nonempty}` | `ExtractRamSpec` (`Extract.kept`) |
| tail | `S' ⊇ S ∪ ⋃_R kept R S_R`, `S'` interior chord family, `DegLe 4`, `2^(⌈βμ⌉+12)`-semigranular | `LvTailSpec` proof (strengthened: `fsub`, splice family, rounds `sub'`) |
| base | the output is `(interiorModel Q).Full` (no merge) | `BaseSpec` |
| constants | `γ₀ = 3·2^(⌈βμ⌉+10)`, cap `130`, target `γ₀` for pieces, `n₀ = 2^30+2` | `lvPar_exec`, `rgInit1`, `pcArgs` |

Shape (relational, existential where the algorithm/spec is existential):

```
PieceRun Q T H μ γ₀ (p : Piece) (evs : List MergeEv) (Sp : Set (Set Point)) : Prop
AccRun   Q T H μ γ₀ : List Piece → Option (Set (Set Point) × ℕ) → List MergeEv → Set (Set Point) → Prop
RegionRun Q T μ γ₀ H evs S_R := AccRun Q T H μ γ₀ (hostPieces Q.n μ H) none evs S_R
LevelRun Q T λ S evs S'   -- regions, hosts, region runs in order, extraction, restoration
Levels Q T n₀ : ℕ → Set (Set Point) → List MergeEv → Prop   -- inductive: stop / step
DownRun Q T n₀ S_top evs := Levels Q T n₀ (topGrade Q.n) (Trans.pieces Q S_top) evs
```

The merge list in program order is `evs` (region by region, piece by piece: the L41 merges of
a piece, then the merge of the piece into the accumulated chain).

Files: `Alg/DownPiece.lean` (pieces, `boxT`, `PieceRun`, ~250), `Alg/DownRegion.lean`
(`AccRun`, `RegionRun`, ~150), `Alg/Down.lean` (`HostFor`, `LevelRun`, `Levels`, `DownRun`,
~200).  Deviations for §7: connectors and the padding rule M2 (pieces avoid run ends), pieces
cut at `2^μ` and at the wrap-around, the box transport with wall-to-wall chords dropped (M6),
granularity schedule `γ₀ + i` (one `fuseLoss` per merge, sequential accumulation instead of the
paper's two-by-two merges), cap `130`, merge grade `⌈βλ⌉+11`, threshold `n₀` and level cap.

## 3. Ports (namespace `Chazelle.Refinement`), log lemmas

| file | lemma | guide | est. |
|---|---|---|---|
| `DownLib.lean` | generic inversion / det / NoHook-log helpers (if not in R-core) | — | 150 |
| `DownMg.lean` | `mgStep_log`: `L = [call]`, decoded event (junction `jOf C₁ C₂`) | `mgStep_exec` | 250 |
| `DownPc.lean` | `l41Call_log`, `listS_log`, `pieceS_log` (log = L41 log; piece family `⊆ boxT …`, canonical) | `l41Call_exec`, `listS_exec`, `pieceSpec_of` | 600 |
| `DownPcS.lean` | `pcS_log` (piece log ++ optional merge) | `pcS_exec` | 300 |
| `DownLf.lean` | `lfBody_log`, `lfLoop_log`, `finCon_log` (`LInv` + `AccRun` state) | `GLoop` | 450 |
| `DownRg.lean` | `rgS_log`: `RegionRun`, `S_R` = NF at `r219211` | `rgS_run` | 300 |
| `DownBox.lean` | `famOf_dropWalls_eq_boxT` (math bridge) | `BoxT` | 200 |
| `DownLv.lean` | `lvBody_log`, `lvLoop_log` (`LvInv` + per-region `RegionRun`) | `lvBody_exec`, `lvLoop_exec` | 450 |
| `DownTail.lean` | tail family facts `S ∪ ⋃ kept ⊆ S'` (closed, by det) | `lvTailSpec` | 350 |
| `DownLevel.lean` | `level_log`: `LevelRun` | `levelSpec_of_loop` | 350 |
| `DownTrans.lean` | transition family `= Trans.pieces Q S_top` (closed, by det) | `transSpec_of` | 250 |
| `DownMain.lean` | `down_log`, `down_meetsH` | `downPhaseH_of_parts` | 400 |
| `DownInst.lean` | concrete component facts (extraction), unless provided elsewhere | `Correct.lean` | 150 |

Total ≈ 4–4.5k lines plus the Alg files (≈ 600).

## 4. Split

The work splits in two packages: R-down2 takes the level layer (`DownTail`, `DownTrans`,
`DownLv`, `DownLevel`, `DownMain`), against the interface `rgS_log` (statement fixed first) and
`Alg/Down.lean`; R-down keeps `Alg/Down*`, `DownLib`, `DownMg`, `DownPc`, `DownPcS`, `DownLf`,
`DownRg`, `DownBox`.

## 5. Interface between R-down and R-down2

Method update: ports may be written *forward* (copy of the driver proof with `ExecH`
constructors, `ExecH.ofExec_noHook` for closed parts, `MeetsH`-style contracts for the parts
with hooks), or *log-only* by determinism; the region contract below is forward (it gives
existence, the old post, and the log property; with `ExecH.det` any run has that log).

### 5.1 `Alg/Down*.lean` (namespace `Chazelle.Refinement.Alg`; COMPILED, the files are the reference)

`Step : MergeEv → Prop` is abstract (instantiated with `MergeEv.Valid Q`), as in `L41Run`.

* `Alg/DownPiece.lean`: `Piece` (`conn s len | leaf s len a`, `Piece.s`, `Piece.len`),
  `piecesFrom`, `hostPieces n μ H`, `WallChord`, `boxT`, `LeafSrc`, `PieceRun` (leaf submap:
  `Sp ⊆ boxT C C' S₀ ∧ Canonical (chainModel C') Q Sp γ₀ 4`, `Canonical` from `Alg/Merge.lean`).
* `Alg/DownRegion.lean`: `IsAccMerge`, `PieceStep`, `AccSteps` (+ `AccSteps.append`,
  `AccSteps.single`), and
  `RegionRun Step Q T μ γ₀ H evs SR := ∃ γR, AccSteps Step Q T H γ₀ none (hostPieces Q.n μ H) evs (some (SR, γR))`.
* `Alg/Down.lean`:
```lean
noncomputable def nextGrade (lam : ℕ) : ℕ := Cost.ceilBeta lam + 11          -- = DrvR.nextLvl (rfl)
noncomputable def lvGamma0 (μ : ℕ) : ℕ := 3 * 2 ^ (Cost.ceilBeta μ + 10)
noncomputable def HostFor (Q : Polygon) (S : Set (Set Point)) (R : Set Point) (H : Host) : Prop :=
  HostWF Q.n H ∧ (H.poly Q).Simple ∧ (H.poly Q).filled \ (H.poly Q).boundary = R ∧
    (H.poly Q).boundary ⊆ Q.boundary ∪ ⋃₀ S ∧
    ∀ j, j < (DownHost.hostPoly Q S R).n →
      ∃ j', j' < (H.poly Q).n ∧ (H.poly Q).vtx j' = (DownHost.hostPoly Q S R).vtx j
structure RegionData where
  R : Set Point ; H : Host ; S : Set (Set Point) ; evs : List MergeEv
def LevelRestored (Q : Polygon) (μ : ℕ) (S S' : Set (Set Point)) : Prop :=
  S ⊆ S' ∧ (interiorModel Q).ChordFamily Q S' ∧ (interiorModel Q).DegLe S' 4 ∧
    (interiorModel Q).Semigranular S' (2 ^ (Cost.ceilBeta μ + 12))
def LevelRun (Step : MergeEv → Prop) (Q : Polygon) (T : ℕ → ℕ → Set (Set Point)) (lam : ℕ)
    (S : Set (Set Point)) (evs : List MergeEv) (S' : Set (Set Point)) : Prop :=
  ∃ rs : List RegionData,
    (rs.map RegionData.R).Nodup ∧
    (∀ U, U ∈ rs.map RegionData.R ↔ U ∈ (interiorModel Q).regions S) ∧
    (∀ d ∈ rs, HostFor Q S d.R d.H ∧
      RegionRun Step Q T (nextGrade lam) (lvGamma0 (nextGrade lam)) d.H d.evs d.S) ∧
    evs = rs.flatMap RegionData.evs ∧
    LevelRestored Q (nextGrade lam)
      (S ∪ ⋃₀ ((fun d : RegionData => Extract.kept d.R d.S) '' {d | d ∈ rs})) S'
inductive Levels (Step) (Q) (T) (n₀ : ℕ) : ℕ → Set (Set Point) → List MergeEv → Prop
  | stop {lam S} : ¬ (16 ≤ lam ∧ n₀ ≤ Q.n) → Levels Step Q T n₀ lam S []
  | step {lam S S' evs evs'} : 16 ≤ lam → n₀ ≤ Q.n → LevelRun Step Q T lam S evs S' →
      Levels Step Q T n₀ (nextGrade lam) S' evs' → Levels Step Q T n₀ lam S (evs ++ evs')
def DownRun (Step) (Q) (T) (n₀ : ℕ) (Stop : Set (Set Point)) (evs : List MergeEv) : Prop :=
  Levels Step Q T n₀ (topGrade Q.n) (Trans.pieces Q Stop) evs
```

Order in `LevelRun`: the region data list `rs` is in program order (region `r = 0, 1, …` of
the normal form); the order itself is existential (any enumeration without repetition).
`T` is the grade table of R-up (`T g i` the submap of chain `i` of grade `g`); at the program
level it is decoded by `TableDec` (R-up) at `coreReg 1`; the down-phase ports take the decoding as a parameter
`TabD : TabDec` (`DownPcLeaf.lean`) with its locality `TabLocal O TabD`.

### 5.2 The region contract (file `Refinement/DownRg.lean`, namespace `Chazelle.Refinement`)

`TabD : Polygon → (ℕ → ℕ) → ℕ → (ℕ → ℕ → Set (Set Point)) → Prop` is the decoding of the grade
table at a handle (from R-up).

```lean
/-- `RegMeets` (`DownPhaseDrvRLvC`) with the log property. -/
def RegMeetsH (O : OracleIface) (R : Polygon → ℕ → Config → Config → ℕ → Prop)
    (Step : Polygon → Alg.MergeEv → Prop) (TabD : TabDec) (s : Stmt) (κ : ℕ) : Prop :=
  MeetsH R s drvBands (Pre of RegMeets) (Post of RegMeets) (fun _ c => κ * (lemma41Nat (c.nreg 219202) + 1))
    (fun P W c c' L => ∀ T, TabD P c.nmem (c.nreg 219205) T → ∀ H, HostAt c.nmem (c.nreg 219200) H →
      ∃ evs SR, LogDec P (L.map Call.io) evs ∧     -- LogDec, ObsIO: L41Base.lean (R-up)
        Alg.RegionRun (Step P) (Qof P) T (c.nreg 219202) (c.nreg 219204) H evs SR ∧
        ∀ N (C : Chain), NFAt c'.nmem (c'.nreg 219211) N → C.P = H.poly (Qof P) → C.s = 0 →
          C.m + 1 = C.P.n → N.F (chainModel C) (Qof P) = SR)

theorem regMeetsH (hyps: merge-call contract with Step, l41S template contract, BruteM sB, BuildM sBd,
    GranM sG, NoHook sB sBd sG, TabD local below the allocator) :
    ∃ κ, RegMeetsH O R Step TabD (DrvG.rgS (DrvP.pieceS (L41.l41S hook) sB sBd sG) hook) κ
```
