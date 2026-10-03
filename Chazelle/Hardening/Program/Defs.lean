module

public import Chazelle.Hardening.Program.SafeAssemble

/-!
# The named program and the explicit constants

`chazelleProgram : Program` is the closed, computable machine program that
`Chazelle/Hardening/Program/Correct.lean` proves correct (`chazelleProgram_correct`).
`chazelleC` and `chazelleK` are its explicit step and word constants.  The program is the
structured program `chazelleStmt`, compiled by the structured-to-flat compiler
`Machine.Stmt.compile` and followed by `halt`:

```
chazelleStmt = (Setup.prog ; chzUp ; chzDown ; Output.prog) ; Final.finalStmt
```

* `Setup.prog`: reads the input and builds the chain records (WP-A).
* `chzUp`: the up phase (Lemma 4.1: grades, normal forms, ray-shooting structures of
  Lemma 3.6).
* `chzDown`: the down phase (Lemma 4.2 recursion: merges (Lemma 3.5), conformality restoration,
  extraction, base case).
* `Output.prog`: writes the trapezoid table of the visibility map.
* `Final.finalStmt`: turns the visibility map into a triangulation (diagonals, monotone
  pieces, ear clipping of the mountains) and emits the triangles.

Every sub-program is a named `def` of the development, given by an explicit `Stmt` term.  The
recurring building blocks get local names below: the sweep `chzSweep`, the fusion `chzFuse`,
the merge `chzMerge`, the granularization `chzGran`; the oracle of Lemma 3.6 enters through its preprocessing
`OracleR.prepMainS` and its query `OracleR.qry`.
`chazelleProgram` is *the* program of the main theorem: `Correct.lean` reads the program and the
constants off the proof of `Chazelle.Core.linearTimeTriangulation` (`Extract.lean`) and checks
that the constants obtained are syntactically `chazelleC` and `chazelleK`.

`chazelleC` and `chazelleK` are explicit closed natural-number expressions over named cost
constants of the stages, written out below.  They are astronomically large: the down phase
caps its recursion depth at `2 ^ 30 + 2` levels and pays `2 ^ (2 ^ 30 + 15)` for the base case.
So they are positive by proof (`chazelleC_pos`, `chazelleK_pos`), not by evaluation.
-/

namespace Chazelle.Hardening.Program

open Chazelle Chazelle.Core Chazelle.Machine

@[expose] public section

/-! ## The program -/

/-- The event sweep of WP-D (stages 1–3), as a function of the shooter hook `sh`. -/
def chzSweepEv (sh : Stmt) : Stmt :=
  .seq SweepEv.initE
    (.seq
      (SweepEv.runProg SweepEv.prep SweepEv.start SweepEv.win SweepEv.keyProg
        (fun sh => SweepEv.slpStopP
          (SweepEv.orgProg SweepEv.m2c (SweepEv.m1cP SweepEv.stbProg)
            (SweepEv.slfFin SweepEv.parScan (SweepEv.slProg SweepEv.frProg)) sh)
          SweepEv.ssSrt)
        SweepEv.orgs SweepEv.mkG sh)
      SweepEv.fin)

/-- The sweep of WP-D (events, candidate answers, queries), as a function of the shooter hook. -/
def chzSweep (sh : Stmt) : Stmt :=
  SweepIo.asmProg (chzSweepEv sh) (SweepIo.S0C.initC SweepIo.S0C.lsearchS)
    (SweepIo.loopS
      (fun sh => SweepIo.qryP
        (SweepIo.cand0 (SweepIo.Lab0.lab0S SweepIo.S0C.lsearchS)
          (SweepIo.S0C.candQ SweepIo.S0C.lsearchS) sh)
        (SweepIo.Cand1.cand1P SweepIo.tabB SweepIo.shrB SweepIo.bruteS sh))
      sh)

/-- The fusion of Lemma 3.5 (sweep, then normal-form build). -/
def chzFuse (sh : Stmt) : Stmt := FuseAsm.fuseRun (chzSweep sh) BuildRam.buildStmt

/-- Granularization (WP-F: build and decomposition). -/
def chzGran : Stmt := Gran.granStmt BuildRam.buildStmt DecR.decompStmt

/-- The merge of Lemma 3.5 (fusion, restoration of conformality, granularization), with the
shooter of the Lemma 3.6 oracle and the arc cutter. -/
def chzMerge : Stmt :=
  MergeAsm.mergeMk chzFuse
    (fun sh cu => Restore.restoreStmt (Restore.findS sh cu) BuildRam.buildStmt) chzGran
    (ShootCut.shooter OracleR.qry) ShootCut.cutter

/-- The brute-force leaves. -/
def chzBrute : Stmt := Brute.bruteStmt BuildRam.buildStmt chzGran

/-- **The up phase** (Lemma 3.4). -/
def chzUp : Stmt := Up.upS chzBrute (L41.l41S chzMerge) chzGran OracleR.prepMainS

/-- One level of the down phase: hosts, regions, pieces, extraction, then the tail of a level
(sorted normal forms and restoration rounds). -/
def chzLevel : Stmt :=
  .seq DrvR.lvPar
    (.seq
      (DrvR.lvLoop DrvH.hostS
        (DrvG.rgS (DrvP.pieceS (L41.l41S chzMerge) chzBrute BuildRam.buildStmt chzGran) chzMerge)
        DrvX.xS)
      (DrvLT.tailS DownNF.sortedStmt
        (DrvD.roundsS
          (Restore.findS (IOrc.shI (ShootCut.shooter OracleR.qry)) (IOrc.cuI ShootCut.cutter))
          DownNF.sortedStmt)))

/-- The base case of the down phase. -/
def chzBase : Stmt :=
  DrvB.BTop.topS (DrvB.regLoopS (DrvB.regB DrvH.hostS DrvB.expS)) DownBase.dropStmt
    DownNF.sortedStmt

/-- **The down phase** (Lemma 3.5 recursion), with level cap `2 ^ 30 + 2`. -/
def chzDown : Stmt := DrvR.downS DrvT.transS chzLevel chzBase (2 ^ 30 + 2)

/-- **The visibility-map stage** (setup, up phase, down phase, output of the trapezoid table). -/
def chzCore : Stmt := .seq Setup.prog (.seq chzUp (.seq chzDown Output.prog))

/-- **The structured program**: the visibility-map stage, then the final stage. -/
def chazelleStmt : Stmt := .seq chzCore Final.finalStmt

/-- The **unguarded** program: `chazelleStmt` compiled at address `0` (`Machine.Stmt.compile`),
followed by `halt` (`chazelleProgramUnguarded_eq`).  It is correct
(`chazelleProgramUnguarded_correct`) but may read input vertices out of range (the
specification's `vtx` returns the origin there); the submitted program is the read-guarded one. -/
def chazelleProgramUnguarded : Program := chzProgf chzCore Final.finalStmt

/-- The register used by the read guards (`guard`): `2^40`, used nowhere else in `chazelleStmt`
(`StmtOK chazelleT chazelleStmt`, `Correct.lean`). -/
def chazelleT : ℕ := 1099511627776

/-- **The named program**: `chazelleStmt` with read guards (`guard chazelleT`), compiled at
address `0` (`Machine.Stmt.compile`), followed by `halt` (`chazelleProgram_eq`).  It has
5 379 788 170 instructions (`chazelleProgram_length`); its structured listing is
`docs/hardening/program-listing.txt`. -/
def chazelleProgram : Program := chzProgG chazelleT chzCore Final.finalStmt

/-! ## The constants

The constants are the ones of the proof of the main theorem, read off it (`Correct.lean`).  They
are written out verbatim, as closed natural-number expressions over the named cost constants of
the stages.  The only changes are two propositional rewritings: the real ceiling
`⌈312 * Up.K1 … + 3200⌉₊` becomes `312 * chzK1N … + 3200` (`ceil_K1_eq`), and the constants of
the noncomputable oracle structure `OracleR.lemma36Oracle` become their values
(`lemma36Oracle_κ`, `κs_lemma36Oracle`).  The structure is

* `chazelleC = chzCfG (core step constant) 10000`, i.e. `4 (core + 10000) + 1`, with
  `core = 64 + (up phase) + (down phase) + 700` (setup, up phase, down phase, output); the
  factor `4` pays for the read guards (`Exec.guard`); the unguarded program has
  `chazelleCUnguarded = chzCf core 10000 = core + 10000 + 1`;
* `chazelleK = chzKf (core word constant) (core step constant) 100`, i.e.
  `(core + 3) + core + 100 + 1`.

**Do not evaluate or unfold them** by `decide`, `rfl` or `omega` against anything that is not
syntactically identical.  The down-phase constant contains `∑ i ∈ range (2^30+3), lvCnt i` and
`2 ^ (2^30 + 15)`, and Lean's kernel would try to compute them.  Every proof about them goes
through `chz_assemble` (`Correct.lean`), where they are compared only structurally. -/

set_option linter.unusedVariables false in
/-- **The step constant** of the named (guarded) program (explicit; see the section header). -/
def chazelleC : ℕ :=
  chzCfG
    (
      64 +
            (312 *
                  Chazelle.Hardening.Program.chzK1N
                    (20000 + 30 * Chazelle.Core.BuildRam.κBuild +
                      30 * Chazelle.Core.Gran.κGran Chazelle.Core.BuildRam.κBuild 1000 4)
                    (Chazelle.Core.L41.lvK
                        (Chazelle.Core.MergeAsm.κM
                          (Chazelle.Core.FuseAsm.fuseκ
                            (Chazelle.Core.SweepIo.asmK
                              (fun D =>
                                Chazelle.Core.SweepEv.κI +
                                    (fun D =>
                                        Chazelle.Core.SweepEv.runA D (Chazelle.Core.SweepEv.κW D)
                                          (Chazelle.Core.SweepEv.κGen D) 200 56000 400
                                          ((fun D =>
                                              24 *
                                                    Chazelle.Core.SweepEv.κOrg (fun D => Chazelle.Core.SweepEv.κGen D + 40000)
                                                      (fun D =>
                                                        Chazelle.Core.SweepEv.κGen D + Chazelle.Core.SweepEv.stbK + 60000)
                                                      (fun D => 44200 + 11040 + (fun D => 11041 + (fun x => 60000) D) D) D +
                                                  45 * 40000 +
                                                400)
                                            D)
                                          ((fun x => 200000) D))
                                      D +
                                  5)
                              (Chazelle.Core.SweepIo.κ0 (fun D => (11106 + 20000000) * (D + 2)) fun D =>
                                (fun x => Chazelle.Core.SweepIo.S0C.kIn 11106) D + Chazelle.Core.SweepIo.S0C.qK 11106)
                              fun D =>
                              5 *
                                  (fun D =>
                                      Chazelle.Core.SweepIo.κ0 (fun D => (11106 + 20000000) * (D + 2))
                                            (fun D =>
                                              (fun x => Chazelle.Core.SweepIo.S0C.kIn 11106) D +
                                                Chazelle.Core.SweepIo.S0C.qK 11106)
                                            D +
                                          (fun D =>
                                              2 * Chazelle.Core.SweepEv.κGen D + Chazelle.Core.SweepIo.bruteK +
                                                    Chazelle.Core.SweepIo.tabK +
                                                  35007 +
                                                30000)
                                            D +
                                        87100)
                                    D +
                                21)
                            Chazelle.Core.BuildRam.κBuild)
                          (fun D => 7 + 4 * D * (16 * D + 65))
                          (Chazelle.Core.Restore.κRestore Chazelle.Core.Restore.findκ Chazelle.Core.BuildRam.κBuild)
                          (fun d0 x => 2 ^ (d0 + 1)) (Chazelle.Core.Gran.κGran Chazelle.Core.BuildRam.κBuild 1000)
                          (fun D => 140 * (D + 2)) 4)
                        (18900 * (2 * Chazelle.Core.OracleR.κq + 600503) + 3000000) +
                      400)
                    (Chazelle.Core.Gran.κGran Chazelle.Core.BuildRam.κBuild 1000) Chazelle.Core.OracleR.κq +
                3200 +
              300) +
          (Chazelle.Core.DrvT.κT +
                  Chazelle.Core.DrvB.BTop.topK (Chazelle.Core.DrvB.κR 3000 40 + 60)
                    (Chazelle.Core.DrvR.κSpl Chazelle.Core.DownNF.κSorted) 80 Chazelle.Core.DownNF.κSorted
                    (∑ i ∈ Finset.range (Max.max 16 (2 ^ 30 + 2 + 1)), Chazelle.Core.DrvR.lvCnt i)
                    (2 ^ (Max.max 16 (2 ^ 30 + 2 + 1) + 12)) +
                2 *
                  Chazelle.Core.DrvR.potConst
                    (Chazelle.Core.DownMath.cntMax (2 ^ (Chazelle.Core.DrvR.regCap + 4))
                      (1120 * (Chazelle.Core.DrvR.regCap + 2)))
                    (Chazelle.Core.DrvLS.κLv 3000
                        (Chazelle.Core.DrvG.rgK
                          (Chazelle.Core.DrvP.κP
                            (Chazelle.Core.L41.lvK
                                (Chazelle.Core.MergeAsm.κM
                                  (Chazelle.Core.FuseAsm.fuseκ
                                    (Chazelle.Core.SweepIo.asmK
                                      (fun D =>
                                        Chazelle.Core.SweepEv.κI +
                                            (fun D =>
                                                Chazelle.Core.SweepEv.runA D (Chazelle.Core.SweepEv.κW D)
                                                  (Chazelle.Core.SweepEv.κGen D) 200 56000 400
                                                  ((fun D =>
                                                      24 *
                                                            Chazelle.Core.SweepEv.κOrg
                                                              (fun D => Chazelle.Core.SweepEv.κGen D + 40000)
                                                              (fun D =>
                                                                Chazelle.Core.SweepEv.κGen D + Chazelle.Core.SweepEv.stbK +
                                                                  60000)
                                                              (fun D =>
                                                                44200 + 11040 + (fun D => 11041 + (fun x => 60000) D) D)
                                                              D +
                                                          45 * 40000 +
                                                        400)
                                                    D)
                                                  ((fun x => 200000) D))
                                              D +
                                          5)
                                      (Chazelle.Core.SweepIo.κ0 (fun D => (11106 + 20000000) * (D + 2)) fun D =>
                                        (fun x => Chazelle.Core.SweepIo.S0C.kIn 11106) D + Chazelle.Core.SweepIo.S0C.qK 11106)
                                      fun D =>
                                      5 *
                                          (fun D =>
                                              Chazelle.Core.SweepIo.κ0 (fun D => (11106 + 20000000) * (D + 2))
                                                    (fun D =>
                                                      (fun x => Chazelle.Core.SweepIo.S0C.kIn 11106) D +
                                                        Chazelle.Core.SweepIo.S0C.qK 11106)
                                                    D +
                                                  (fun D =>
                                                      2 * Chazelle.Core.SweepEv.κGen D + Chazelle.Core.SweepIo.bruteK +
                                                            Chazelle.Core.SweepIo.tabK +
                                                          35007 +
                                                        30000)
                                                    D +
                                                87100)
                                            D +
                                        21)
                                    Chazelle.Core.BuildRam.κBuild)
                                  (fun D => 7 + 4 * D * (16 * D + 65))
                                  (Chazelle.Core.Restore.κRestore Chazelle.Core.Restore.findκ Chazelle.Core.BuildRam.κBuild)
                                  (fun d0 x => 2 ^ (d0 + 1)) (Chazelle.Core.Gran.κGran Chazelle.Core.BuildRam.κBuild 1000)
                                  (fun D => 140 * (D + 2)) 4)
                                (18900 * (2 * Chazelle.Core.OracleR.κq + 600503) + 3000000) +
                              400)
                            (20000 + 30 * Chazelle.Core.BuildRam.κBuild +
                              30 * Chazelle.Core.Gran.κGran Chazelle.Core.BuildRam.κBuild 1000 4)
                            Chazelle.Core.BuildRam.κBuild (Chazelle.Core.Gran.κGran Chazelle.Core.BuildRam.κBuild 1000))
                          (Chazelle.Core.MergeAsm.κM
                            (Chazelle.Core.FuseAsm.fuseκ
                              (Chazelle.Core.SweepIo.asmK
                                (fun D =>
                                  Chazelle.Core.SweepEv.κI +
                                      (fun D =>
                                          Chazelle.Core.SweepEv.runA D (Chazelle.Core.SweepEv.κW D)
                                            (Chazelle.Core.SweepEv.κGen D) 200 56000 400
                                            ((fun D =>
                                                24 *
                                                      Chazelle.Core.SweepEv.κOrg
                                                        (fun D => Chazelle.Core.SweepEv.κGen D + 40000)
                                                        (fun D =>
                                                          Chazelle.Core.SweepEv.κGen D + Chazelle.Core.SweepEv.stbK + 60000)
                                                        (fun D => 44200 + 11040 + (fun D => 11041 + (fun x => 60000) D) D) D +
                                                    45 * 40000 +
                                                  400)
                                              D)
                                            ((fun x => 200000) D))
                                        D +
                                    5)
                                (Chazelle.Core.SweepIo.κ0 (fun D => (11106 + 20000000) * (D + 2)) fun D =>
                                  (fun x => Chazelle.Core.SweepIo.S0C.kIn 11106) D + Chazelle.Core.SweepIo.S0C.qK 11106)
                                fun D =>
                                5 *
                                    (fun D =>
                                        Chazelle.Core.SweepIo.κ0 (fun D => (11106 + 20000000) * (D + 2))
                                              (fun D =>
                                                (fun x => Chazelle.Core.SweepIo.S0C.kIn 11106) D +
                                                  Chazelle.Core.SweepIo.S0C.qK 11106)
                                              D +
                                            (fun D =>
                                                2 * Chazelle.Core.SweepEv.κGen D + Chazelle.Core.SweepIo.bruteK +
                                                      Chazelle.Core.SweepIo.tabK +
                                                    35007 +
                                                  30000)
                                              D +
                                          87100)
                                      D +
                                  21)
                              Chazelle.Core.BuildRam.κBuild)
                            (fun D => 7 + 4 * D * (16 * D + 65))
                            (Chazelle.Core.Restore.κRestore Chazelle.Core.Restore.findκ Chazelle.Core.BuildRam.κBuild)
                            (fun d0 x => 2 ^ (d0 + 1)) (Chazelle.Core.Gran.κGran Chazelle.Core.BuildRam.κBuild 1000)
                            (fun D => 140 * (D + 2)) 130)
                          (18900 * (2 * Chazelle.Core.OracleR.κq + 600503) + 3000000))
                        Chazelle.Core.DrvX.xKappa (200000000000 * (0 ^ 2 + 1))
                        (300 +
                              48 *
                                (200000000000 *
                                  ((172 * (18900 * (2 * Chazelle.Core.OracleR.κq + 600503) + 3000000) + 23000 + 1) ^ 2 + 1)) +
                            5 * Chazelle.Core.DrvR.κSpl Chazelle.Core.DownNF.κSorted *
                              (200000000000 *
                                ((172 * (18900 * (2 * Chazelle.Core.OracleR.κq + 600503) + 3000000) + 23000 + 1) ^ 2 + 1)) +
                          Chazelle.Core.DrvD.κR Chazelle.Core.Restore.findκ Chazelle.Core.DownNF.κSorted 134 *
                            (200000000000 *
                              ((172 * (18900 * (2 * Chazelle.Core.OracleR.κq + 600503) + 3000000) + 23000 + 1) ^ 2 + 1))) +
                      20) +
              (2 ^ 30 + 2) +
            300) +
        700)
    10000

set_option linter.unusedVariables false in
/-- The step constant of the unguarded program (explicit; see the section header). -/
def chazelleCUnguarded : ℕ :=
  chzCf
    (
      64 +
            (312 *
                  Chazelle.Hardening.Program.chzK1N
                    (20000 + 30 * Chazelle.Core.BuildRam.κBuild +
                      30 * Chazelle.Core.Gran.κGran Chazelle.Core.BuildRam.κBuild 1000 4)
                    (Chazelle.Core.L41.lvK
                        (Chazelle.Core.MergeAsm.κM
                          (Chazelle.Core.FuseAsm.fuseκ
                            (Chazelle.Core.SweepIo.asmK
                              (fun D =>
                                Chazelle.Core.SweepEv.κI +
                                    (fun D =>
                                        Chazelle.Core.SweepEv.runA D (Chazelle.Core.SweepEv.κW D)
                                          (Chazelle.Core.SweepEv.κGen D) 200 56000 400
                                          ((fun D =>
                                              24 *
                                                    Chazelle.Core.SweepEv.κOrg (fun D => Chazelle.Core.SweepEv.κGen D + 40000)
                                                      (fun D =>
                                                        Chazelle.Core.SweepEv.κGen D + Chazelle.Core.SweepEv.stbK + 60000)
                                                      (fun D => 44200 + 11040 + (fun D => 11041 + (fun x => 60000) D) D) D +
                                                  45 * 40000 +
                                                400)
                                            D)
                                          ((fun x => 200000) D))
                                      D +
                                  5)
                              (Chazelle.Core.SweepIo.κ0 (fun D => (11106 + 20000000) * (D + 2)) fun D =>
                                (fun x => Chazelle.Core.SweepIo.S0C.kIn 11106) D + Chazelle.Core.SweepIo.S0C.qK 11106)
                              fun D =>
                              5 *
                                  (fun D =>
                                      Chazelle.Core.SweepIo.κ0 (fun D => (11106 + 20000000) * (D + 2))
                                            (fun D =>
                                              (fun x => Chazelle.Core.SweepIo.S0C.kIn 11106) D +
                                                Chazelle.Core.SweepIo.S0C.qK 11106)
                                            D +
                                          (fun D =>
                                              2 * Chazelle.Core.SweepEv.κGen D + Chazelle.Core.SweepIo.bruteK +
                                                    Chazelle.Core.SweepIo.tabK +
                                                  35007 +
                                                30000)
                                            D +
                                        87100)
                                    D +
                                21)
                            Chazelle.Core.BuildRam.κBuild)
                          (fun D => 7 + 4 * D * (16 * D + 65))
                          (Chazelle.Core.Restore.κRestore Chazelle.Core.Restore.findκ Chazelle.Core.BuildRam.κBuild)
                          (fun d0 x => 2 ^ (d0 + 1)) (Chazelle.Core.Gran.κGran Chazelle.Core.BuildRam.κBuild 1000)
                          (fun D => 140 * (D + 2)) 4)
                        (18900 * (2 * Chazelle.Core.OracleR.κq + 600503) + 3000000) +
                      400)
                    (Chazelle.Core.Gran.κGran Chazelle.Core.BuildRam.κBuild 1000) Chazelle.Core.OracleR.κq +
                3200 +
              300) +
          (Chazelle.Core.DrvT.κT +
                  Chazelle.Core.DrvB.BTop.topK (Chazelle.Core.DrvB.κR 3000 40 + 60)
                    (Chazelle.Core.DrvR.κSpl Chazelle.Core.DownNF.κSorted) 80 Chazelle.Core.DownNF.κSorted
                    (∑ i ∈ Finset.range (Max.max 16 (2 ^ 30 + 2 + 1)), Chazelle.Core.DrvR.lvCnt i)
                    (2 ^ (Max.max 16 (2 ^ 30 + 2 + 1) + 12)) +
                2 *
                  Chazelle.Core.DrvR.potConst
                    (Chazelle.Core.DownMath.cntMax (2 ^ (Chazelle.Core.DrvR.regCap + 4))
                      (1120 * (Chazelle.Core.DrvR.regCap + 2)))
                    (Chazelle.Core.DrvLS.κLv 3000
                        (Chazelle.Core.DrvG.rgK
                          (Chazelle.Core.DrvP.κP
                            (Chazelle.Core.L41.lvK
                                (Chazelle.Core.MergeAsm.κM
                                  (Chazelle.Core.FuseAsm.fuseκ
                                    (Chazelle.Core.SweepIo.asmK
                                      (fun D =>
                                        Chazelle.Core.SweepEv.κI +
                                            (fun D =>
                                                Chazelle.Core.SweepEv.runA D (Chazelle.Core.SweepEv.κW D)
                                                  (Chazelle.Core.SweepEv.κGen D) 200 56000 400
                                                  ((fun D =>
                                                      24 *
                                                            Chazelle.Core.SweepEv.κOrg
                                                              (fun D => Chazelle.Core.SweepEv.κGen D + 40000)
                                                              (fun D =>
                                                                Chazelle.Core.SweepEv.κGen D + Chazelle.Core.SweepEv.stbK +
                                                                  60000)
                                                              (fun D =>
                                                                44200 + 11040 + (fun D => 11041 + (fun x => 60000) D) D)
                                                              D +
                                                          45 * 40000 +
                                                        400)
                                                    D)
                                                  ((fun x => 200000) D))
                                              D +
                                          5)
                                      (Chazelle.Core.SweepIo.κ0 (fun D => (11106 + 20000000) * (D + 2)) fun D =>
                                        (fun x => Chazelle.Core.SweepIo.S0C.kIn 11106) D + Chazelle.Core.SweepIo.S0C.qK 11106)
                                      fun D =>
                                      5 *
                                          (fun D =>
                                              Chazelle.Core.SweepIo.κ0 (fun D => (11106 + 20000000) * (D + 2))
                                                    (fun D =>
                                                      (fun x => Chazelle.Core.SweepIo.S0C.kIn 11106) D +
                                                        Chazelle.Core.SweepIo.S0C.qK 11106)
                                                    D +
                                                  (fun D =>
                                                      2 * Chazelle.Core.SweepEv.κGen D + Chazelle.Core.SweepIo.bruteK +
                                                            Chazelle.Core.SweepIo.tabK +
                                                          35007 +
                                                        30000)
                                                    D +
                                                87100)
                                            D +
                                        21)
                                    Chazelle.Core.BuildRam.κBuild)
                                  (fun D => 7 + 4 * D * (16 * D + 65))
                                  (Chazelle.Core.Restore.κRestore Chazelle.Core.Restore.findκ Chazelle.Core.BuildRam.κBuild)
                                  (fun d0 x => 2 ^ (d0 + 1)) (Chazelle.Core.Gran.κGran Chazelle.Core.BuildRam.κBuild 1000)
                                  (fun D => 140 * (D + 2)) 4)
                                (18900 * (2 * Chazelle.Core.OracleR.κq + 600503) + 3000000) +
                              400)
                            (20000 + 30 * Chazelle.Core.BuildRam.κBuild +
                              30 * Chazelle.Core.Gran.κGran Chazelle.Core.BuildRam.κBuild 1000 4)
                            Chazelle.Core.BuildRam.κBuild (Chazelle.Core.Gran.κGran Chazelle.Core.BuildRam.κBuild 1000))
                          (Chazelle.Core.MergeAsm.κM
                            (Chazelle.Core.FuseAsm.fuseκ
                              (Chazelle.Core.SweepIo.asmK
                                (fun D =>
                                  Chazelle.Core.SweepEv.κI +
                                      (fun D =>
                                          Chazelle.Core.SweepEv.runA D (Chazelle.Core.SweepEv.κW D)
                                            (Chazelle.Core.SweepEv.κGen D) 200 56000 400
                                            ((fun D =>
                                                24 *
                                                      Chazelle.Core.SweepEv.κOrg
                                                        (fun D => Chazelle.Core.SweepEv.κGen D + 40000)
                                                        (fun D =>
                                                          Chazelle.Core.SweepEv.κGen D + Chazelle.Core.SweepEv.stbK + 60000)
                                                        (fun D => 44200 + 11040 + (fun D => 11041 + (fun x => 60000) D) D) D +
                                                    45 * 40000 +
                                                  400)
                                              D)
                                            ((fun x => 200000) D))
                                        D +
                                    5)
                                (Chazelle.Core.SweepIo.κ0 (fun D => (11106 + 20000000) * (D + 2)) fun D =>
                                  (fun x => Chazelle.Core.SweepIo.S0C.kIn 11106) D + Chazelle.Core.SweepIo.S0C.qK 11106)
                                fun D =>
                                5 *
                                    (fun D =>
                                        Chazelle.Core.SweepIo.κ0 (fun D => (11106 + 20000000) * (D + 2))
                                              (fun D =>
                                                (fun x => Chazelle.Core.SweepIo.S0C.kIn 11106) D +
                                                  Chazelle.Core.SweepIo.S0C.qK 11106)
                                              D +
                                            (fun D =>
                                                2 * Chazelle.Core.SweepEv.κGen D + Chazelle.Core.SweepIo.bruteK +
                                                      Chazelle.Core.SweepIo.tabK +
                                                    35007 +
                                                  30000)
                                              D +
                                          87100)
                                      D +
                                  21)
                              Chazelle.Core.BuildRam.κBuild)
                            (fun D => 7 + 4 * D * (16 * D + 65))
                            (Chazelle.Core.Restore.κRestore Chazelle.Core.Restore.findκ Chazelle.Core.BuildRam.κBuild)
                            (fun d0 x => 2 ^ (d0 + 1)) (Chazelle.Core.Gran.κGran Chazelle.Core.BuildRam.κBuild 1000)
                            (fun D => 140 * (D + 2)) 130)
                          (18900 * (2 * Chazelle.Core.OracleR.κq + 600503) + 3000000))
                        Chazelle.Core.DrvX.xKappa (200000000000 * (0 ^ 2 + 1))
                        (300 +
                              48 *
                                (200000000000 *
                                  ((172 * (18900 * (2 * Chazelle.Core.OracleR.κq + 600503) + 3000000) + 23000 + 1) ^ 2 + 1)) +
                            5 * Chazelle.Core.DrvR.κSpl Chazelle.Core.DownNF.κSorted *
                              (200000000000 *
                                ((172 * (18900 * (2 * Chazelle.Core.OracleR.κq + 600503) + 3000000) + 23000 + 1) ^ 2 + 1)) +
                          Chazelle.Core.DrvD.κR Chazelle.Core.Restore.findκ Chazelle.Core.DownNF.κSorted 134 *
                            (200000000000 *
                              ((172 * (18900 * (2 * Chazelle.Core.OracleR.κq + 600503) + 3000000) + 23000 + 1) ^ 2 + 1))) +
                      20) +
              (2 ^ 30 + 2) +
            300) +
        700)
    10000

set_option linter.unusedVariables false in
/-- **The word constant** (explicit; see the section header). -/
def chazelleK : ℕ :=
  chzKf
    (
      64 +
              (312 *
                    Chazelle.Hardening.Program.chzK1N
                      (20000 + 30 * Chazelle.Core.BuildRam.κBuild +
                        30 * Chazelle.Core.Gran.κGran Chazelle.Core.BuildRam.κBuild 1000 4)
                      (Chazelle.Core.L41.lvK
                          (Chazelle.Core.MergeAsm.κM
                            (Chazelle.Core.FuseAsm.fuseκ
                              (Chazelle.Core.SweepIo.asmK
                                (fun D =>
                                  Chazelle.Core.SweepEv.κI +
                                      (fun D =>
                                          Chazelle.Core.SweepEv.runA D (Chazelle.Core.SweepEv.κW D)
                                            (Chazelle.Core.SweepEv.κGen D) 200 56000 400
                                            ((fun D =>
                                                24 *
                                                      Chazelle.Core.SweepEv.κOrg
                                                        (fun D => Chazelle.Core.SweepEv.κGen D + 40000)
                                                        (fun D =>
                                                          Chazelle.Core.SweepEv.κGen D + Chazelle.Core.SweepEv.stbK + 60000)
                                                        (fun D => 44200 + 11040 + (fun D => 11041 + (fun x => 60000) D) D) D +
                                                    45 * 40000 +
                                                  400)
                                              D)
                                            ((fun x => 200000) D))
                                        D +
                                    5)
                                (Chazelle.Core.SweepIo.κ0 (fun D => (11106 + 20000000) * (D + 2)) fun D =>
                                  (fun x => Chazelle.Core.SweepIo.S0C.kIn 11106) D + Chazelle.Core.SweepIo.S0C.qK 11106)
                                fun D =>
                                5 *
                                    (fun D =>
                                        Chazelle.Core.SweepIo.κ0 (fun D => (11106 + 20000000) * (D + 2))
                                              (fun D =>
                                                (fun x => Chazelle.Core.SweepIo.S0C.kIn 11106) D +
                                                  Chazelle.Core.SweepIo.S0C.qK 11106)
                                              D +
                                            (fun D =>
                                                2 * Chazelle.Core.SweepEv.κGen D + Chazelle.Core.SweepIo.bruteK +
                                                      Chazelle.Core.SweepIo.tabK +
                                                    35007 +
                                                  30000)
                                              D +
                                          87100)
                                      D +
                                  21)
                              Chazelle.Core.BuildRam.κBuild)
                            (fun D => 7 + 4 * D * (16 * D + 65))
                            (Chazelle.Core.Restore.κRestore Chazelle.Core.Restore.findκ Chazelle.Core.BuildRam.κBuild)
                            (fun d0 x => 2 ^ (d0 + 1)) (Chazelle.Core.Gran.κGran Chazelle.Core.BuildRam.κBuild 1000)
                            (fun D => 140 * (D + 2)) 4)
                          (18900 * (2 * Chazelle.Core.OracleR.κq + 600503) + 3000000) +
                        400)
                      (Chazelle.Core.Gran.κGran Chazelle.Core.BuildRam.κBuild 1000) Chazelle.Core.OracleR.κq +
                  3200 +
                300) +
            (Chazelle.Core.DrvT.κT +
                    Chazelle.Core.DrvB.BTop.topK (Chazelle.Core.DrvB.κR 3000 40 + 60)
                      (Chazelle.Core.DrvR.κSpl Chazelle.Core.DownNF.κSorted) 80 Chazelle.Core.DownNF.κSorted
                      (∑ i ∈ Finset.range (Max.max 16 (2 ^ 30 + 2 + 1)), Chazelle.Core.DrvR.lvCnt i)
                      (2 ^ (Max.max 16 (2 ^ 30 + 2 + 1) + 12)) +
                  2 *
                    Chazelle.Core.DrvR.potConst
                      (Chazelle.Core.DownMath.cntMax (2 ^ (Chazelle.Core.DrvR.regCap + 4))
                        (1120 * (Chazelle.Core.DrvR.regCap + 2)))
                      (Chazelle.Core.DrvLS.κLv 3000
                          (Chazelle.Core.DrvG.rgK
                            (Chazelle.Core.DrvP.κP
                              (Chazelle.Core.L41.lvK
                                  (Chazelle.Core.MergeAsm.κM
                                    (Chazelle.Core.FuseAsm.fuseκ
                                      (Chazelle.Core.SweepIo.asmK
                                        (fun D =>
                                          Chazelle.Core.SweepEv.κI +
                                              (fun D =>
                                                  Chazelle.Core.SweepEv.runA D (Chazelle.Core.SweepEv.κW D)
                                                    (Chazelle.Core.SweepEv.κGen D) 200 56000 400
                                                    ((fun D =>
                                                        24 *
                                                              Chazelle.Core.SweepEv.κOrg
                                                                (fun D => Chazelle.Core.SweepEv.κGen D + 40000)
                                                                (fun D =>
                                                                  Chazelle.Core.SweepEv.κGen D + Chazelle.Core.SweepEv.stbK +
                                                                    60000)
                                                                (fun D =>
                                                                  44200 + 11040 + (fun D => 11041 + (fun x => 60000) D) D)
                                                                D +
                                                            45 * 40000 +
                                                          400)
                                                      D)
                                                    ((fun x => 200000) D))
                                                D +
                                            5)
                                        (Chazelle.Core.SweepIo.κ0 (fun D => (11106 + 20000000) * (D + 2)) fun D =>
                                          (fun x => Chazelle.Core.SweepIo.S0C.kIn 11106) D +
                                            Chazelle.Core.SweepIo.S0C.qK 11106)
                                        fun D =>
                                        5 *
                                            (fun D =>
                                                Chazelle.Core.SweepIo.κ0 (fun D => (11106 + 20000000) * (D + 2))
                                                      (fun D =>
                                                        (fun x => Chazelle.Core.SweepIo.S0C.kIn 11106) D +
                                                          Chazelle.Core.SweepIo.S0C.qK 11106)
                                                      D +
                                                    (fun D =>
                                                        2 * Chazelle.Core.SweepEv.κGen D + Chazelle.Core.SweepIo.bruteK +
                                                              Chazelle.Core.SweepIo.tabK +
                                                            35007 +
                                                          30000)
                                                      D +
                                                  87100)
                                              D +
                                          21)
                                      Chazelle.Core.BuildRam.κBuild)
                                    (fun D => 7 + 4 * D * (16 * D + 65))
                                    (Chazelle.Core.Restore.κRestore Chazelle.Core.Restore.findκ Chazelle.Core.BuildRam.κBuild)
                                    (fun d0 x => 2 ^ (d0 + 1)) (Chazelle.Core.Gran.κGran Chazelle.Core.BuildRam.κBuild 1000)
                                    (fun D => 140 * (D + 2)) 4)
                                  (18900 * (2 * Chazelle.Core.OracleR.κq + 600503) + 3000000) +
                                400)
                              (20000 + 30 * Chazelle.Core.BuildRam.κBuild +
                                30 * Chazelle.Core.Gran.κGran Chazelle.Core.BuildRam.κBuild 1000 4)
                              Chazelle.Core.BuildRam.κBuild (Chazelle.Core.Gran.κGran Chazelle.Core.BuildRam.κBuild 1000))
                            (Chazelle.Core.MergeAsm.κM
                              (Chazelle.Core.FuseAsm.fuseκ
                                (Chazelle.Core.SweepIo.asmK
                                  (fun D =>
                                    Chazelle.Core.SweepEv.κI +
                                        (fun D =>
                                            Chazelle.Core.SweepEv.runA D (Chazelle.Core.SweepEv.κW D)
                                              (Chazelle.Core.SweepEv.κGen D) 200 56000 400
                                              ((fun D =>
                                                  24 *
                                                        Chazelle.Core.SweepEv.κOrg
                                                          (fun D => Chazelle.Core.SweepEv.κGen D + 40000)
                                                          (fun D =>
                                                            Chazelle.Core.SweepEv.κGen D + Chazelle.Core.SweepEv.stbK + 60000)
                                                          (fun D => 44200 + 11040 + (fun D => 11041 + (fun x => 60000) D) D)
                                                          D +
                                                      45 * 40000 +
                                                    400)
                                                D)
                                              ((fun x => 200000) D))
                                          D +
                                      5)
                                  (Chazelle.Core.SweepIo.κ0 (fun D => (11106 + 20000000) * (D + 2)) fun D =>
                                    (fun x => Chazelle.Core.SweepIo.S0C.kIn 11106) D + Chazelle.Core.SweepIo.S0C.qK 11106)
                                  fun D =>
                                  5 *
                                      (fun D =>
                                          Chazelle.Core.SweepIo.κ0 (fun D => (11106 + 20000000) * (D + 2))
                                                (fun D =>
                                                  (fun x => Chazelle.Core.SweepIo.S0C.kIn 11106) D +
                                                    Chazelle.Core.SweepIo.S0C.qK 11106)
                                                D +
                                              (fun D =>
                                                  2 * Chazelle.Core.SweepEv.κGen D + Chazelle.Core.SweepIo.bruteK +
                                                        Chazelle.Core.SweepIo.tabK +
                                                      35007 +
                                                    30000)
                                                D +
                                            87100)
                                        D +
                                    21)
                                Chazelle.Core.BuildRam.κBuild)
                              (fun D => 7 + 4 * D * (16 * D + 65))
                              (Chazelle.Core.Restore.κRestore Chazelle.Core.Restore.findκ Chazelle.Core.BuildRam.κBuild)
                              (fun d0 x => 2 ^ (d0 + 1)) (Chazelle.Core.Gran.κGran Chazelle.Core.BuildRam.κBuild 1000)
                              (fun D => 140 * (D + 2)) 130)
                            (18900 * (2 * Chazelle.Core.OracleR.κq + 600503) + 3000000))
                          Chazelle.Core.DrvX.xKappa (200000000000 * (0 ^ 2 + 1))
                          (300 +
                                48 *
                                  (200000000000 *
                                    ((172 * (18900 * (2 * Chazelle.Core.OracleR.κq + 600503) + 3000000) + 23000 + 1) ^ 2 +
                                      1)) +
                              5 * Chazelle.Core.DrvR.κSpl Chazelle.Core.DownNF.κSorted *
                                (200000000000 *
                                  ((172 * (18900 * (2 * Chazelle.Core.OracleR.κq + 600503) + 3000000) + 23000 + 1) ^ 2 + 1)) +
                            Chazelle.Core.DrvD.κR Chazelle.Core.Restore.findκ Chazelle.Core.DownNF.κSorted 134 *
                              (200000000000 *
                                ((172 * (18900 * (2 * Chazelle.Core.OracleR.κq + 600503) + 3000000) + 23000 + 1) ^ 2 + 1))) +
                        20) +
                (2 ^ 30 + 2) +
              300) +
          700 +
        3)
    (
      64 +
            (312 *
                  Chazelle.Hardening.Program.chzK1N
                    (20000 + 30 * Chazelle.Core.BuildRam.κBuild +
                      30 * Chazelle.Core.Gran.κGran Chazelle.Core.BuildRam.κBuild 1000 4)
                    (Chazelle.Core.L41.lvK
                        (Chazelle.Core.MergeAsm.κM
                          (Chazelle.Core.FuseAsm.fuseκ
                            (Chazelle.Core.SweepIo.asmK
                              (fun D =>
                                Chazelle.Core.SweepEv.κI +
                                    (fun D =>
                                        Chazelle.Core.SweepEv.runA D (Chazelle.Core.SweepEv.κW D)
                                          (Chazelle.Core.SweepEv.κGen D) 200 56000 400
                                          ((fun D =>
                                              24 *
                                                    Chazelle.Core.SweepEv.κOrg (fun D => Chazelle.Core.SweepEv.κGen D + 40000)
                                                      (fun D =>
                                                        Chazelle.Core.SweepEv.κGen D + Chazelle.Core.SweepEv.stbK + 60000)
                                                      (fun D => 44200 + 11040 + (fun D => 11041 + (fun x => 60000) D) D) D +
                                                  45 * 40000 +
                                                400)
                                            D)
                                          ((fun x => 200000) D))
                                      D +
                                  5)
                              (Chazelle.Core.SweepIo.κ0 (fun D => (11106 + 20000000) * (D + 2)) fun D =>
                                (fun x => Chazelle.Core.SweepIo.S0C.kIn 11106) D + Chazelle.Core.SweepIo.S0C.qK 11106)
                              fun D =>
                              5 *
                                  (fun D =>
                                      Chazelle.Core.SweepIo.κ0 (fun D => (11106 + 20000000) * (D + 2))
                                            (fun D =>
                                              (fun x => Chazelle.Core.SweepIo.S0C.kIn 11106) D +
                                                Chazelle.Core.SweepIo.S0C.qK 11106)
                                            D +
                                          (fun D =>
                                              2 * Chazelle.Core.SweepEv.κGen D + Chazelle.Core.SweepIo.bruteK +
                                                    Chazelle.Core.SweepIo.tabK +
                                                  35007 +
                                                30000)
                                            D +
                                        87100)
                                    D +
                                21)
                            Chazelle.Core.BuildRam.κBuild)
                          (fun D => 7 + 4 * D * (16 * D + 65))
                          (Chazelle.Core.Restore.κRestore Chazelle.Core.Restore.findκ Chazelle.Core.BuildRam.κBuild)
                          (fun d0 x => 2 ^ (d0 + 1)) (Chazelle.Core.Gran.κGran Chazelle.Core.BuildRam.κBuild 1000)
                          (fun D => 140 * (D + 2)) 4)
                        (18900 * (2 * Chazelle.Core.OracleR.κq + 600503) + 3000000) +
                      400)
                    (Chazelle.Core.Gran.κGran Chazelle.Core.BuildRam.κBuild 1000) Chazelle.Core.OracleR.κq +
                3200 +
              300) +
          (Chazelle.Core.DrvT.κT +
                  Chazelle.Core.DrvB.BTop.topK (Chazelle.Core.DrvB.κR 3000 40 + 60)
                    (Chazelle.Core.DrvR.κSpl Chazelle.Core.DownNF.κSorted) 80 Chazelle.Core.DownNF.κSorted
                    (∑ i ∈ Finset.range (Max.max 16 (2 ^ 30 + 2 + 1)), Chazelle.Core.DrvR.lvCnt i)
                    (2 ^ (Max.max 16 (2 ^ 30 + 2 + 1) + 12)) +
                2 *
                  Chazelle.Core.DrvR.potConst
                    (Chazelle.Core.DownMath.cntMax (2 ^ (Chazelle.Core.DrvR.regCap + 4))
                      (1120 * (Chazelle.Core.DrvR.regCap + 2)))
                    (Chazelle.Core.DrvLS.κLv 3000
                        (Chazelle.Core.DrvG.rgK
                          (Chazelle.Core.DrvP.κP
                            (Chazelle.Core.L41.lvK
                                (Chazelle.Core.MergeAsm.κM
                                  (Chazelle.Core.FuseAsm.fuseκ
                                    (Chazelle.Core.SweepIo.asmK
                                      (fun D =>
                                        Chazelle.Core.SweepEv.κI +
                                            (fun D =>
                                                Chazelle.Core.SweepEv.runA D (Chazelle.Core.SweepEv.κW D)
                                                  (Chazelle.Core.SweepEv.κGen D) 200 56000 400
                                                  ((fun D =>
                                                      24 *
                                                            Chazelle.Core.SweepEv.κOrg
                                                              (fun D => Chazelle.Core.SweepEv.κGen D + 40000)
                                                              (fun D =>
                                                                Chazelle.Core.SweepEv.κGen D + Chazelle.Core.SweepEv.stbK +
                                                                  60000)
                                                              (fun D =>
                                                                44200 + 11040 + (fun D => 11041 + (fun x => 60000) D) D)
                                                              D +
                                                          45 * 40000 +
                                                        400)
                                                    D)
                                                  ((fun x => 200000) D))
                                              D +
                                          5)
                                      (Chazelle.Core.SweepIo.κ0 (fun D => (11106 + 20000000) * (D + 2)) fun D =>
                                        (fun x => Chazelle.Core.SweepIo.S0C.kIn 11106) D + Chazelle.Core.SweepIo.S0C.qK 11106)
                                      fun D =>
                                      5 *
                                          (fun D =>
                                              Chazelle.Core.SweepIo.κ0 (fun D => (11106 + 20000000) * (D + 2))
                                                    (fun D =>
                                                      (fun x => Chazelle.Core.SweepIo.S0C.kIn 11106) D +
                                                        Chazelle.Core.SweepIo.S0C.qK 11106)
                                                    D +
                                                  (fun D =>
                                                      2 * Chazelle.Core.SweepEv.κGen D + Chazelle.Core.SweepIo.bruteK +
                                                            Chazelle.Core.SweepIo.tabK +
                                                          35007 +
                                                        30000)
                                                    D +
                                                87100)
                                            D +
                                        21)
                                    Chazelle.Core.BuildRam.κBuild)
                                  (fun D => 7 + 4 * D * (16 * D + 65))
                                  (Chazelle.Core.Restore.κRestore Chazelle.Core.Restore.findκ Chazelle.Core.BuildRam.κBuild)
                                  (fun d0 x => 2 ^ (d0 + 1)) (Chazelle.Core.Gran.κGran Chazelle.Core.BuildRam.κBuild 1000)
                                  (fun D => 140 * (D + 2)) 4)
                                (18900 * (2 * Chazelle.Core.OracleR.κq + 600503) + 3000000) +
                              400)
                            (20000 + 30 * Chazelle.Core.BuildRam.κBuild +
                              30 * Chazelle.Core.Gran.κGran Chazelle.Core.BuildRam.κBuild 1000 4)
                            Chazelle.Core.BuildRam.κBuild (Chazelle.Core.Gran.κGran Chazelle.Core.BuildRam.κBuild 1000))
                          (Chazelle.Core.MergeAsm.κM
                            (Chazelle.Core.FuseAsm.fuseκ
                              (Chazelle.Core.SweepIo.asmK
                                (fun D =>
                                  Chazelle.Core.SweepEv.κI +
                                      (fun D =>
                                          Chazelle.Core.SweepEv.runA D (Chazelle.Core.SweepEv.κW D)
                                            (Chazelle.Core.SweepEv.κGen D) 200 56000 400
                                            ((fun D =>
                                                24 *
                                                      Chazelle.Core.SweepEv.κOrg
                                                        (fun D => Chazelle.Core.SweepEv.κGen D + 40000)
                                                        (fun D =>
                                                          Chazelle.Core.SweepEv.κGen D + Chazelle.Core.SweepEv.stbK + 60000)
                                                        (fun D => 44200 + 11040 + (fun D => 11041 + (fun x => 60000) D) D) D +
                                                    45 * 40000 +
                                                  400)
                                              D)
                                            ((fun x => 200000) D))
                                        D +
                                    5)
                                (Chazelle.Core.SweepIo.κ0 (fun D => (11106 + 20000000) * (D + 2)) fun D =>
                                  (fun x => Chazelle.Core.SweepIo.S0C.kIn 11106) D + Chazelle.Core.SweepIo.S0C.qK 11106)
                                fun D =>
                                5 *
                                    (fun D =>
                                        Chazelle.Core.SweepIo.κ0 (fun D => (11106 + 20000000) * (D + 2))
                                              (fun D =>
                                                (fun x => Chazelle.Core.SweepIo.S0C.kIn 11106) D +
                                                  Chazelle.Core.SweepIo.S0C.qK 11106)
                                              D +
                                            (fun D =>
                                                2 * Chazelle.Core.SweepEv.κGen D + Chazelle.Core.SweepIo.bruteK +
                                                      Chazelle.Core.SweepIo.tabK +
                                                    35007 +
                                                  30000)
                                              D +
                                          87100)
                                      D +
                                  21)
                              Chazelle.Core.BuildRam.κBuild)
                            (fun D => 7 + 4 * D * (16 * D + 65))
                            (Chazelle.Core.Restore.κRestore Chazelle.Core.Restore.findκ Chazelle.Core.BuildRam.κBuild)
                            (fun d0 x => 2 ^ (d0 + 1)) (Chazelle.Core.Gran.κGran Chazelle.Core.BuildRam.κBuild 1000)
                            (fun D => 140 * (D + 2)) 130)
                          (18900 * (2 * Chazelle.Core.OracleR.κq + 600503) + 3000000))
                        Chazelle.Core.DrvX.xKappa (200000000000 * (0 ^ 2 + 1))
                        (300 +
                              48 *
                                (200000000000 *
                                  ((172 * (18900 * (2 * Chazelle.Core.OracleR.κq + 600503) + 3000000) + 23000 + 1) ^ 2 + 1)) +
                            5 * Chazelle.Core.DrvR.κSpl Chazelle.Core.DownNF.κSorted *
                              (200000000000 *
                                ((172 * (18900 * (2 * Chazelle.Core.OracleR.κq + 600503) + 3000000) + 23000 + 1) ^ 2 + 1)) +
                          Chazelle.Core.DrvD.κR Chazelle.Core.Restore.findκ Chazelle.Core.DownNF.κSorted 134 *
                            (200000000000 *
                              ((172 * (18900 * (2 * Chazelle.Core.OracleR.κq + 600503) + 3000000) + 23000 + 1) ^ 2 + 1))) +
                      20) +
              (2 ^ 30 + 2) +
            300) +
        700)
    100

end

/-- The named program is the compilation of the guarded structured program. -/
public theorem chazelleProgram_eq :
    chazelleProgram = Stmt.compile (guard chazelleT chazelleStmt) 0 ++ [Instr.halt] := rfl

/-- The unguarded program is the compilation of the structured program. -/
public theorem chazelleProgramUnguarded_eq :
    chazelleProgramUnguarded = Stmt.compile chazelleStmt 0 ++ [Instr.halt] := rfl

end Chazelle.Hardening.Program
