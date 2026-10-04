# Merge-level refinement: design

Status: **proved** (2026-10-03).  `Chazelle.Refinement.chazelleProgram_refines`
(`Chazelle/Refinement/Final.lean`), axioms `propext`, `Classical.choice`, `Quot.sound`.  The
statement is in §6 and explained in §9 (the reader's guide); §§2–5 and §8 record the design and
the division of the work.

## 1. Goal

The main theorem says that `chazelleProgram` triangulates every simple polygon in linear time.
Any correct linear-time program would satisfy that statement. The refinement theorem adds a second
claim: **the run of `chazelleProgram` is, at the granularity of merges, a run of `Alg`, a model of
Chazelle's algorithm written from the paper with the departures of §7 built in.**  The claim has
no cost content: the running-time bound is a theorem about the program, not about `Alg` or the
paper's algorithm.

* There is a mathematical model `Alg`, written from the paper (§§3–4), that knows nothing about
  the machine. It says which merges the algorithm performs (which chains, in which order, with
  which granularity targets), what each merge computes (Lemma 3.5: fusion, conformality
  restoration, granularity enforcement), and how the results flow from one merge to the next and
  into the phase outputs.
* Every call of the merge procedure `chzMerge` in the run of the program is observed: its entry
  and exit configurations are decoded into submaps, junctions and parameters.
* **Refinement theorem:** for every simple `P`, the sequence of observed merge calls decodes,
  one to one and in order, into the merge sequence of a valid `Alg` run on `Qof P`. The output
  is the triangulation, as before.

What a reviewer must then check by hand is that `Alg` (a few hundred lines of definitions)
reflects the paper, rather than the whole program.

**Scope warning: the down phase below `n₀`.** The named program's down phase runs its level
recursion only when `n ≥ n₀ = 2^30 + 2` (`chzDown = downS … (2^30 + 2)`). Below that size it goes
straight to the base case, which computes the full visibility map directly (`chzBase`, no merge).
The constant `n₀` comes from the formal capacity bounds of the level recursion (`LvCostSpec` (a)).
So for every polygon with fewer than `2^30 + 2` vertices, which covers every realistic input:
* the observed run consists of the **up phase** merges only. These are Lemma 4.1's merge trees for
  grades `≥ 7`, so polygons with more than about `2^7` vertices have some;
* `Alg.DownRun` is `Levels.stop`, with no down-phase merge.

This is faithful to the program; it is not an omission of the model. The paper's down phase
(Lemma 4.2) recurses for every `n`. Lowering `n₀` would mean re-proving the level recursion's
capacity bounds, and it is not part of this work. Review finding R1
(`docs/hardening/refinement-alg-review.md`).

## 2. Observing the calls (`Chazelle/Refinement/Hook*.lean`)

* `hook`: a marker instruction on the register `hookReg = 2^40 + 1`, which the program never
  uses. A **template** is a statement with markers at the call sites. `s.fill h` puts `h` at
  every marker.
* `ExecH P W R s c c' k L`: the semantics `Exec` of the template `s`, where each marker is a
  **call**, a step allowed by `R`, recorded in the log `L` as `⟨t, c, c', k⟩` (relative start
  time, entry, exit, instruction count). Start times follow the compiled code.
  * Ordinary instructions must differ from the marker.
  * So the log is canonical: every marker execution is recorded, and nothing else is.
* `exec_fill_iff`: `Exec P W (s.fill h) c c' k ↔ ∃ L, ExecH P W (Exec P W h) s c c' k L`.
* `MeetsH R s bands Pre Post cost Good`: the judgement `Meets` together with a property `Good` of
  the log. Basic rules: `toMeets`, `ofMeets` (no marker, empty log), `call` (one call whose
  entry satisfies `Pre` and whose exit satisfies `Post`), and `seq`.
* Further infrastructure (work package R-core):
  * `Exec.det` and `ExecH.det` (deterministic `R`), so that "the log of the run" is well defined;
  * loop and branch combinators for `MeetsH`, mirroring the `Exec` loop lemmas the drivers use;
  * the DAG tactic `no_hook`, modelled on `stmt_ok` in `Program/StmtOKGen.lean`.

## 3. The template of the program

```
chzLevelH := chzLevel with hook for chzMerge
             (rgS (pieceS (l41S hook) …) hook, …)
chzUpH    := Up.upS chzBrute (L41.l41S hook) chzGran OracleR.prepMainS
chzDownH  := DrvR.downS DrvT.transS chzLevelH chzBase (2^30 + 2)
chazelleStmtH := .seq (.seq Setup.prog (.seq chzUpH (.seq chzDownH Output.prog))) Final.finalStmt
chazelleStmtH_fill : chazelleStmtH.fill chzMerge = chazelleStmt
```

`chazelleStmtH_fill` is proved by the `fill_*` simp lemmas, together with `NoHook.fill_eq` on the
closed parts. Their `NoHook` proofs come from the DAG tactic. The call sites of `chzMerge` are:
* `L41.pairS` (Lemma 4.1's merge tree), used in the up phase and in the down-phase pieces;
* `DrvG.mgStep` (the region procedure of the down phase: merging pieces along `R*`).

## 4. The abstract model `Alg` (`Chazelle/Refinement/Alg/*.lean`)

Rules:
1. **No machine notions.** No `Config`, `Stmt`, memory, registers or handles. Definitions are
   over `Polygon`, `Chain`, `Merge.Junction`, chord families `Set (Set Point)`, and grade and
   level indices. Only mathematical modules are imported: `Chazelle.Chain.*`, `Chazelle.Merge.*`,
   and the mathematical definitions of `Core.Spec*` such as `glueChords`, `gradeGran`,
   `gradeStart` and `chainModel`.
2. **Written from the paper.** Each definition carries the paper reference (section, lemma, page)
   in its docstring. Where the implementation deviates from the paper, `Alg` states the variant
   that is implemented and §7 below lists the deviation. Examples: glue chords and `fuseLoss`,
   the revised granularity schedule `gradeGran`, connectors, the level cap, brute force below
   grade 7.
3. **The schedule is pinned down.** The sequence of merges (its length, the chains of each
   junction, the targets `γ` and `D`, the order) is determined by `n`, by the data the paper's
   algorithm itself chooses (for example the regions of the current submap in the down phase),
   and by the results of earlier steps. "Some merges happen" is not enough.
4. **Results flow.** The inputs of each merge are the outputs of earlier merges, or base data
   (table submaps of lower grades, brute-force submaps, empty submaps of connectors). Each phase
   output is the output of the right merge.

Components:
* `Alg.MergeStep Q J S₁ S₂ γ₀ γ D S'` (paper Lemma 3.5, `MergeSpec`'s consolidated revision):
  * the inputs are canonical submaps of `J.left` and `J.right` with granularities `≤ γ₀` and
    degree cap `D`;
  * the fusion `F = J.fusion S₁ S₂ ∪ glueChords J` (Lemma 3.1 with glue chords);
  * conformality restoration (Lemmas 3.2–3.4, `Alg.Restored`) gives `T ⊇ F` with degree
    `≤ D`, still `(γ₀ + fuseLoss)`-semigranular, with `|T| ≤ 2^(d₀+1)(|F|+1)` (`d₀` a degree
    bound of `F`), reached from `F` by **rounds** (`Alg.RestoreRounds`, `Alg.RestoreRound`): each
    round adds exactly one well-splitting chord (`Restore.SplitsWell`) to every region with more
    than `D` exit chords and nothing else;
  * granularity enforcement (§3.3, `Alg.Enforced`) gives `S' ⊆ T`, `γ`-canonical with cap `D`,
    reached from `T` by **contraction** (`Alg.Contracts`): successive removals of chords that are
    removable in the current submap (`Merge.Removable`: one of the two regions it separates has
    fewer than `3` exit chords, and the merged region has weight `≤ γ`; p. 510).
  `T` is existential in `MergeStep`; the program exposes it (`MergePostR`, `Refinement/MergeR.lean`,
  from the strengthened component contracts `RestoreSpecWithR` (`RestoreR.lean`) and
  `GranularizeSpecR` (`GranR.lean`)).
* `Alg.L41` (Lemma 4.1, p. 517): the greedy dyadic cover of `v_a … v_b` by chains of grades
  `< λ`; their table submaps as leaves; the merge tree, level by level, adjacent pairs merged
  with an odd node carried, targets `lvTgt`; the result is the root.
* `Alg.Up` (§4.1, p. 516): for each grade `λ = 0 … p` and each chain `i` of grade `λ`: brute
  force (`λ < 7`) or `Alg.L41` (`λ ≥ 7`). The grade table is the family of results.
* `Alg.Down` (§4.2, Lemma 4.2, design `docs/design-downphase-driver.md`):
  * the transition from the top chain to the interior;
  * levels `λ_{j+1} = ⌈λ_j/5⌉ + 11` while `λ > 15` and `n ≥ n₀`;
  * per level and region: the host `R*`, its pieces (chains of `Q` computed by `Alg.L41` or brute
    force, connectors with the empty submap), the merge of the pieces along `R*`, extraction,
    and the tail (sorted normal forms, restoration rounds);
  * the base case.
* `Alg.Run Q`: an up run and a down run. `Alg.Run.merges : List Alg.MergeEv` is the merge
  sequence in program order.

## 5. Decoding (`Chazelle/Refinement/Obs.lean`)

`MergeObs P (e : Call) (ev : Alg.MergeEv)`: the registers of band `bMerge` in `e.c` hold
descriptors and normal forms that decode to `ev`'s junction, inputs and parameters, and register
`8` of `e.c'` holds a normal form decoding to `ev`'s output:

* the junction, through `JunctionAt`;
* the inputs `S₁ = N₁.F (chainModel J.left) (Qof P)` and `S₂ = N₂.F (chainModel J.right) (Qof P)`,
  through `NFAt` at registers `3` and `4`;
* `γ₀, γ, D`: registers `5, 6, 7`;
* the output `S' = N'.F (chainModel J.whole) (Qof P)`.

The decoding relations are already used by the specifications, so no new trust is added.

Optional refinement: the merge also exposes its intermediate `T` (restored, before granularity
enforcement) by strengthening the merge proof (`MergeAsm*`) to a `MergeSpecR` whose
postcondition states `∃ T, …`, as in `Alg.MergeStep`.

## 6. The theorem (`Chazelle/Refinement/Final.lean`)

```lean
theorem chazelleProgram_refines (P : Polygon) (hP : P.Simple) :
    ∃ (W k : ℕ) (cf : Config) (L : List Call) (A : Alg.Run (Qof P)),
      ExecH P W (Exec P W chzMerge) chazelleStmtH initConfig cf k L ∧
      (∀ W' k' cf' L', ExecH P W' (Exec P W' chzMerge) chazelleStmtH initConfig cf' k' L' →
        cf' = cf ∧ k' = k ∧ L' = L) ∧
      A.Valid (Qof P) chzN₀ ∧ List.Forall₂ (MergeObs P) L A.merges ∧
      (∀ ev ∈ A.merges, ev.Valid (Qof P)) ∧ P.Triangulates cf.output ∧
      ∃ L' : List Call, List.Forall₂ (MergeObs P) L' A.merges ∧
        L'.Pairwise (fun x y => x.t + x.k ≤ y.t) ∧
        ∀ x ∈ L', ∃ site, SubAt (Stmt.compile (guard chazelleT chzMerge) site)
            chazelleProgram site ∧
          run chazelleProgram P x.t initConfig = some (x.c.atPc site) ∧
          run chazelleProgram P (x.t + x.k) initConfig =
            some (x.c'.atPc (site + Stmt.codeSize (guard chazelleT chzMerge)))
```

(`Config.atPc c p = { c with pc := p }`, defined in `Final.lean` so that the statement can be
compared syntactically by `Validation`.)

It comes with `chazelleStmtH_fill : chazelleStmtH.fill chzMerge = chazelleStmt`
(`Refinement/Template.lean`), `chazelleProgram_eq` (the named program is the guarded compilation
of `chazelleStmt`), `ExecH.det` and `exec_fill_iff` (`Refinement/HookDet.lean`,
`Refinement/Hook.lean`).  The last conjunct is the machine-level link
(`Refinement/MachineLink*.lean`, `MachineObs.lean`): the merge calls are calls of the guarded
code of `chzMerge` inside the run of the submitted program.  The existing theorems give the time
and word bounds.

## 7. Deviations from the paper

| paper | `Alg` | reason |
|---|---|---|
| fusion of γ-semigranular submaps is γ-semigranular | fusion plus glue chords, loss `fuseLoss = 1` | chain model has no null-length chords (finding D1) |
| down phase for every `n` (Lemma 4.2) | the named program's down phase runs its levels only for `n ≥ n₀ = 2^30+2`; below, no down-phase merge (`Levels.stop`) | level cap and oracle capacity bounds of the cost proof (review R1); disclosed in `Main.lean` |
| `2^⌈βλ⌉` granularity | `gradeGran λ` | absorbs the additive loss (`gradeGran_le_real`: factor `≤ 1201`) |
| canonical = conformal (degree `≤ 4`) and γ-granular (p. 496) | `Alg.Canonical M Q S γ D`: degree cap `D ≥ 4`, `D` bounding the full map of the union (`MergeIn`) | host curves `R*` of the down phase have full maps of degree `> 4` (design doc of the core §2.6) |
| Lemma 3.5 merges two γ-canonical submaps | inputs γ₁-, γ₂-canonical with `γ₁, γ₂ ≤ γ₀`, target `γ ≥ γ₀ + fuseLoss` (`Alg.MergeIn`) | symmetric form (finding F9); the target absorbs the fusion loss |
| restoration, then granularity enforcement (§3.2–3.3) | `Alg.Restored`: rounds (`RestoreRounds`), each splitting every region of degree `> D` by one well-splitting chord, cap `D`, `(γ₀+fuseLoss)`-semigranular, `|T| ≤ 2^(d₀+1)(|F|+1)`; `Alg.Enforced`: contraction by removable chords (`Contracts`), γ-canonical; the intermediate `T` is existential in `Alg.MergeStep` and exposed by `MergePostR` | as implemented: the restoration driver splits all overfull regions of the current submap in one round, round after round; the worklist enforcement removes removable chords one at a time in worklist order (the model records the rule, not the order) |
| Lemma 4.1: partition `v_a … v_b` into `j ≤ 2λ` chains of grades `< λ` (p. 517) | `Alg.dyadicCover`: the greedy dyadic cover (largest grade `g < λ` with `2^g ∣ x`, `x + 2^g ≤ b`) | the partition is pinned down; it is the program's (`L41.cover`, `dyadicCover_eq`) |
| Lemma 4.1: reset each `S_i` to granularity `2^⌈βλ⌉`, merge along a balanced binary tree | no reset; `Alg.Tree`: level by level, nodes `2q, 2q+1` merged left to right, an odd last node carried; input bound `γ'_{λ-1}` for the leaves, target `γ₀ + 1` per level and `γ'_λ` when at most two nodes are left (`Alg.levelTarget`), degree cap `4` | the revised schedule `gradeGran` absorbs the `⌈log₂ j⌉` additive losses (`gradeGran_step`); the reset is not needed |
| up phase: `n = 2^p + 1` by padding, `2^{p-λ}` chains of grade `λ` (p. 516) | no padding: chain `i` of grade `g` starts at `i 2^g`, has `min (2^g, n - 1 - i 2^g)` edges, `gradeCount n g` chains, `p = ⌈log₂ (n - 1)⌉` | padding would change the input; a short last chain of grade `g ≥ 7` with at most `2^{g-1}` edges equals its child `2i` of grade `g - 1` and is obtained by granularity enforcement of the child's submap (`Alg.UpStep`, third case) |
| "done naively for the early grades" (p. 516) | grades `g < 7` (`lemma41Start`): any `γ'_g`-canonical submap (`Alg.ChainCanonical`), no merge | the oracles of the grades `< λ` serve the merges of Lemma 4.1 from `λ = 7` on (`gradeGran_cap`) |
| the preprocessing for ray shooting (Lemma 3.6) of each chain | not modelled | it produces no submap and no merge |
| down phase: induction on `λ` with step `⌈βλ⌉` (Lemma 4.2, p. 518) | `Alg.Levels`: `λ₀ = p = topGrade n`, then `λ := ⌈βλ⌉ + 11` (`Alg.nextGrade`) while `16 ≤ λ` and `n₀ ≤ n` (`n₀ = 2^30 + 2` for the named program); base case otherwise | the `+ 11` absorbs the factor-2 piece splitting and `gradeGran` (design of the driver §1); the threshold `n₀` makes the oracle capacities suffice (below it the base case handles all of `Q`) |
| down phase starts from the `2^⌈βp⌉`-granular submap of `V(P)` (p. 521) | `Alg.DownRun … S_top`: the transition `Trans.pieces Q S_top` (the pieces inside `Q` of the chords of the top chain's submap) | the up phase works on the chain `v_0 … v_{n-1}` (one edge missing); the interior submap of `Q` is derived from it (T1–T4) |
| for each region `R`: arcs → constant number of single edges and vertex-to-vertex pieces of `≤ 2^⌈βλ⌉` edges (p. 519) | `Alg.hostPieces`: leaves = chunks of `≤ 2^μ` edges of the run interiors of the host `H` (avoiding the run ends — padding rule M2 — and the wrap-around edge `v_{n-1}v_0`), connectors = the non-empty gaps between them | sequential host description `Core.Host`; leaves must be chains of `Q` (Lemma 4.1, no wrap); junctions must be run-interior vertices (`SharedGeneric`) |
| `R*` = boundary of `R` minus a vertex; exit chords treated as input edges with directly computed submaps `T₁, T₂` (pp. 519–520) | `Alg.HostFor`: a host polygon with interior `R`, boundary on `∂Q ∪ ⋃S`, containing the vertices of `hostPoly Q S R`; its chain leaves out the last edge; connectors (pieces along exit chords and short gaps) get the **empty** submap (`Alg.PieceRun`, `conn`) | the empty family of a chain of `m ≤ 64` edges is `2m`-semigranular; no symbolic tilting needed |
| canonical submap of each piece by Lemma 4.1 (p. 519) | leaf `len < 65`: brute force (granularity `1`/`2`); `len ≥ 65`: `Alg.L41Run` at grade `⌈log₂ len⌉`; then the **box transport** to the host sub-chain (`Alg.boxT`: chords spanning the box of the leaf chain dropped, finding M6; the rest stretched by `BoxT.phi`) and a `γ₀`-canonical subfamily (granularity enforcement, cap `4`), `γ₀ = 3·2^(⌈βμ⌉+10)` | the leaf chain of `Q` and its twin sub-chain of the host have different boxes |
| merge the pieces "two-by-two as in Lemma 4.1" into a submap of `V(R*)` (p. 519) | `Alg.AccSteps`/`Alg.RegionRun`: **sequential accumulation** along the chain order: the first piece becomes the accumulated chain `⟨H.poly Q, 0, pos⟩`, each later piece is merged into it, bound `γ₀ + i`, target `γ₀ + i + 1`, cap `130` | as implemented (constant number of pieces, so the order only costs a constant; the additive loss `≤ 128` is absorbed by `γ₀`); cap `130 = 2(64+1)` bounds the full map of a host (`hostFullDegSpec`) |
| the regions of `S` (p. 519) | `Alg.LevelRun`: the regions in the order of execution, an **existential enumeration without repetition** of `(interiorModel Q).regions S` | the program follows the region order of the normal form |
| extract exit chords within each `R`, then conformality restoration and granularity (ii) (p. 520) | `Extract.kept R S_R` (chords of `S_R` meeting `R`); `Alg.LevelRestored`: `S' ⊇ S ∪ ⋃ kept`, interior chord family, degree `≤ 4`, `2^(⌈βμ⌉+12)`-semigranular | restoration rounds of the interior model (E7-B); only semigranularity is kept between levels |
| base case: "missing chords in constant time per region" (p. 518) | not modelled as merges: the output of the down phase is `(interiorModel Q).Full` (`DownPhaseSpecH`) | the base case takes no merge |
| Lemma 4.2's recursion for every `n` (p. 518) | for the named program, `n₀ = 2^30 + 2`: when `n < 2^30 + 2` the down phase goes straight to the base case, so `Alg.DownRun` is `Levels.stop` and **the down phase takes no merge** (finding R1, `docs/hardening/refinement-alg-review.md`) | the threshold makes the oracle capacities and the cost bounds hold (`LvCostSpec` (a)); for all inputs of fewer than `2^30 + 2` vertices the refinement's down-phase content is empty |
| … | … | … |

## 8. Work packages

| work package | scope | files |
|---|---|---|
| R-core | `Exec.det`, `ExecH.det`, `MeetsH` combinators, `no_hook`, templates and `chazelleStmtH_fill`, `Alg.MergeStep`, `MergeObs`, optional `MergeSpecR`, final assembly | `Refinement/{Hook*,Template,Alg/Merge,Obs,MergeR,Main}.lean` |
| R-up | `Alg.L41`, `Alg.Up`; ports of the L41 drivers (`pairS … l41S`) and of `Up.upS` to `MeetsH` with log invariants | `Refinement/{Alg/L41,Alg/Up,L41*,Up*}.lean` |
| R-down (split into R-down and R-down2, `refinement-down.md` §4) | `Alg.Down`; ports of `rgS`, `pieceS`, `lvLoop`, `chzLevel`, `downS` | `Refinement/{Alg/Down*,Down*}.lean` |

Each port restates an existing driver lemma (`X_exec`) for the template, `ExecH` in place of
`Exec`. It uses the same invariants plus a log component, and keeps the existing proof as a guide.
Statements of the existing development are never changed.

## 9. What the theorem says and how to review it

**Statement** (`Chazelle/Refinement/Final.lean`, `chazelleProgram_refines`; §6).  For every simple
polygon `P` there are a word bound `W`, a run and a valid model run `A : Alg.Run (Qof P)` with:

1. *the observed run*: `ExecH P W (Exec P W chzMerge) chazelleStmtH initConfig cf k L`, the run of
   the template whose markers are calls of `chzMerge`; `chazelleStmtH_fill` says that filling the
   markers with `chzMerge` gives `chazelleStmt`, the structured program of `chazelleProgram`;
2. *the log is canonical*: every observed run, for any word bound, has the same exit, count and
   log `L` (`ExecH.det_fill_W`);
3. *the calls are the merges of the model*: `List.Forall₂ (MergeObs P) L A.merges`, one to one and
   in order, and `A.Valid (Qof P) (2^30+2)`: `A` is an up run (§4.1) followed by a down run (§4.2)
   that starts from the up run's table, and every merge is one of Lemma 3.5 (`MergeEv.Valid`).
   **Scope:** with the program's threshold `n₀ = 2^30+2`, polygons with `n < 2^30+2` (every
   realistic input) have no down-phase merges (`Levels.stop`); all their merges are up-phase
   merges (review R1, §7);
4. *the output* triangulates `P`;
5. *the submitted program*: the merge calls of the run of `chazelleProgram` itself (guarded,
   compiled) form a list `L'` that decodes to the same merges, in order, disjoint in time
   (`t + k ≤ t'`); each call is the configuration of `run chazelleProgram P t initConfig` at a site
   holding the compiled guarded merge procedure, and its exit is the configuration at time `t + k`
   (`chazelleProgram_calls`; the unguarded version `chazelleProgramUnguarded_calls`).

**What a reviewer checks against the paper** (the model; nothing about the machine):

| file | content | paper |
|---|---|---|
| `Refinement/Alg/MergeEv.lean` | a merge event: junction, inputs, `γ₀ γ D`, result | Lemma 3.5 |
| `Refinement/Alg/Merge.lean` | `Canonical`, `fuse`, `RestoreRound(s)`, `Restored`, `Contracts`, `Enforced`, `MergeIn`, `MergeStep` | §3.2–3.3, Lemmas 3.1–3.5 |
| `Refinement/Alg/L41.lean` | dyadic cover, merge tree, targets | Lemma 4.1, p. 517 |
| `Refinement/Alg/Up.lean` | grades, brute force below grade 7, `UpRun` | §4.1 |
| `Refinement/Alg/DownPiece.lean`, `DownRegion.lean`, `Down.lean` | pieces of `R*`, merging along `R*`, levels, `DownRun` | §4.2, Lemma 4.2 |
| `Refinement/Alg/Run.lean` | `Run`, `merges`, `Valid` | §4 |

together with the deviations of §7 and the definitions below, which live outside `Alg/` and
which the model uses.  All are mathematical (sets, polygons, lists, natural numbers); none
mentions `Config`, `Stmt`, memory or registers.  Three of them sit in modules of the RAM
development (flagged **RAM module**); they are plain functions of mathematical data, given here
in full.

| name | file | meaning |
|---|---|---|
| `Polygon`, `Point`, `Polygon.Simple` | `Spec.lean` | the input polygon (the challenge's own definitions) |
| `Qof P` | `Core/SpecBase.lean` | the sheared copy of `P` on which the algorithm works (distinct heights) |
| `Chain`, `Chain.radius` | `Chain/Basic.lean` | a chain `v_s … v_{s+m}` of a polygon; the radius of its bounding box |
| `Merge.Junction`, `.left/.right/.whole` | `Merge/Union.lean` | two adjacent chains `C₁, C₂` and their union `C` (Lemma 3.5) |
| `Merge.Junction.fusion` | `Merge/Fusion.lean` | the fusion of Lemma 3.1 (p. 501) |
| `glueChords`, `fuseLoss` | `Core/SpecMerge.lean` | the vertex chords at the tops of `C₁, C₂` and the cap chord at the shared vertex; the loss `1` of the fusion (finding D1) |
| `Model`, `chainModel`, `interiorModel` | `Core/SpecBase.lean` | a domain with its boundary walk, counted edges, admissible chords and full map; the model of a chain (`V(C)`, p. 493) and of the interior of a polygon |
| `Model.ChordFamily`, `regions`, `deg`, `weight` | `Core/SpecBase.lean` | finite admissible chord families; regions of a submap, number of exit chords, weight (max counted edges on an arc, p. 494) |
| `Model.DegLe`, `Semigranular`, `Granular`, `FullDegLe` | `Core/SpecBase.lean` | degree cap; condition (i) and (i)+(ii) of γ-granularity (p. 496); degree cap of the augmented full maps (p. 493) |
| `Chain.regionsIn`, `Merge.exitsIn` | `Chain/Submap.lean`, `Merge/Conformal.lean` | the regions of a chord family in a domain; the exit chords of a region |
| `Merge.Removable` | `Merge/Granularity.lean` | the contraction rule of §3.3 (p. 510): `c` separates `U ≠ V`, one of them with `< 3` exits, merged weight `≤ γ` |
| `Restore.SplitsWell`, `Restore.RoundData` | `Core/RestoreMath.lean`, `Core/RestoreRound.lean` | a new chord in `R` whose two sides keep `≥ 2` exits of `R` (Lemmas 3.2–3.3); a set of such chords, at most one per region |
| `topGrade`, `gradeStart`, `gradeLen`, `gradeCount`, `gradeGran`, `lemma41Start` | `Core/SpecPhases.lean` | the grades of §4.1: `⌈log₂(n−1)⌉`, chain `i` of grade `g` is `v_{i2^g} … v_{min(i2^g+2^g, n−1)}`, number of chains, the revised granularity schedule, `7` |
| `Cost.ceilBeta` | `Cost/UpPhase.lean` | `⌈βλ⌉` (paper's `β`), for the down-phase levels `λ ↦ ⌈βλ⌉ + 11` |
| `Host`, `HostItem`, `Host.pts`, `Host.poly`, `HostWF` | `Core/SpecNF.lean` | a host polygon described by runs of vertices of `Q` and symbolic points; its polygon; well-formedness |
| `DownHost.hostPoly Q S R` | `Core/DownPhaseHostChain.lean` (**RAM module**: down-phase math) | the host polygon `R*` of the region `R` of `S` (boundary of `R` with the exit chords tilted in, p. 519) |
| `DrvR.hostLeaves n C p H` | `Core/DownPhaseDrvRPc.lean` (**RAM module**) | a structural recursion on the host list: the leaves (pieces of at most `C` edges inside the runs) of the host; a pure list function |
| `BoxT.phi C C'` | `Core/DownPhaseBoxChain.lean` (**RAM module**: down-phase math) | the piecewise-linear stretch of the bounding box of `C` onto that of its twin `C'` |
| `Trans.pieces Q F₀` | `Core/DownPhaseTransClip.lean` | the interior chords of `Q` contained in chords of `F₀` (transition from the top chain to the interior) |
| `Extract.kept R F₁` | `Core/DownPhaseExtractCorr.lean` | the chords of `F₁` meeting the region `R` (extraction, p. 519) |
| `Visibility.hseg y a b` | `Visibility/Chord.lean` | the horizontal segment `[a, b] × {y}` |

**The decoding** (`Refinement/L41Base.lean`, `ObsIO`; `Refinement/Obs.lean`, `MergeObs`): the
registers of band `bMerge` at the entry hold the junction descriptors (`JunctionAt`, registers
`0–2`), the input normal forms (`NFAt`, registers `3, 4`, decoded by `NF.F` for the left and right
chain models) and `γ₀, γ, D` (registers `5–7`); register `8` at the exit holds the output normal
form, decoded for the whole chain.  These are the layout relations of the existing specifications
(`MergeSpec`), and the decoding is functional (`obsIO_unique`).

**Trust base.**  The statement uses `ExecH` and `Stmt.fill` (`Refinement/Hook.lean`, ~150 lines of
definitions: the rules of `Exec` plus the call rule), the marker `hook` (register `2^40 + 1`,
unused: `noHook_chzMerge`, `NoHook` of every closed part, checked by the kernel through
`chazelleStmtH_fill`), the decoding above and the model `Alg`.  Everything else is proved; axioms
`propext`, `Classical.choice`, `Quot.sound`.
