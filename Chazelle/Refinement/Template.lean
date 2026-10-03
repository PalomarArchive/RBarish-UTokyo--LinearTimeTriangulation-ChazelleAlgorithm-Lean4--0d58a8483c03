module

public import Chazelle.Hardening.Program.Defs
public import Chazelle.Refinement.HookLoop
public meta import Chazelle.Refinement.HookTac

/-!
# Refinement, part 5: the template of the program

The template `chazelleStmtH` is the structured program `chazelleStmt`
(`Chazelle/Hardening/Program/Defs.lean`) with the marker `hook` at every call site of the merge
procedure `chzMerge` (design `docs/hardening/refinement-design.md` §3):

```
chzLevelH := chzLevel with hook for chzMerge  (rgS (pieceS (l41S hook) …) hook, …)
chzUpH    := Up.upS chzBrute (L41.l41S hook) chzGran OracleR.prepMainS
chzDownH  := DrvR.downS DrvT.transS chzLevelH chzBase (2^30 + 2)
chzCoreH  := Setup.prog ; chzUpH ; chzDownH ; Output.prog
chazelleStmtH := chzCoreH ; Final.finalStmt
```

* `chazelleStmtH_fill : chazelleStmtH.fill chzMerge = chazelleStmt`, proved by `fill_dag`: the
  template and the program are walked in parallel as DAGs; they agree everywhere except that the
  template has a marker exactly where the program has `chzMerge`.  The closed parts get
  `NoHook.fill_eq` with a DAG-shaped `NoHook` proof.  Nothing is unfolded by `rfl` or `decide`.
* The generic drivers commute with filling (`l41S_fill`, `upS_fill`, `rgS_fill`, `pieceS_fill`,
  `lvLoop_fill`, `downS_fill`, …), and the closed parts have no marker (`noHook_chzMerge`,
  `noHook_chzBrute`, …): these are the lemmas the ports use.
-/

namespace Chazelle.Refinement

open Chazelle Chazelle.Core Chazelle.Machine Chazelle.Hardening.Program

@[expose] public section

/-! ## The template -/

/-- One level of the down phase, with the marker for the merges (`DrvG.rgS`, merging the pieces
along `R*`, and Lemma 4.1 inside the pieces, `DrvP.pieceS`). -/
def chzLevelH : Stmt :=
  .seq DrvR.lvPar
    (.seq
      (DrvR.lvLoop DrvH.hostS
        (DrvG.rgS (DrvP.pieceS (L41.l41S hook) chzBrute BuildRam.buildStmt chzGran) hook)
        DrvX.xS)
      (DrvLT.tailS DownNF.sortedStmt
        (DrvD.roundsS
          (Restore.findS (IOrc.shI (ShootCut.shooter OracleR.qry)) (IOrc.cuI ShootCut.cutter))
          DownNF.sortedStmt)))

/-- The up phase, with the marker for the merges of Lemma 4.1. -/
def chzUpH : Stmt := Up.upS chzBrute (L41.l41S hook) chzGran OracleR.prepMainS

/-- The down phase, with the marker for the merges. -/
def chzDownH : Stmt := DrvR.downS DrvT.transS chzLevelH chzBase (2 ^ 30 + 2)

/-- The visibility-map stage, with the marker for the merges. -/
def chzCoreH : Stmt := .seq Setup.prog (.seq chzUpH (.seq chzDownH Output.prog))

/-- **The template of the program**: `chazelleStmt` with the marker at the merge calls. -/
def chazelleStmtH : Stmt := .seq chzCoreH Final.finalStmt

/-! ## The closed parts -/

theorem noHook_chzMerge : NoHook chzMerge := by no_hook
theorem noHook_chzBrute : NoHook chzBrute := by no_hook
theorem noHook_chzGran : NoHook chzGran := by no_hook
theorem noHook_buildStmt : NoHook BuildRam.buildStmt := by no_hook
theorem noHook_setup : NoHook Setup.prog := by no_hook
theorem noHook_output : NoHook Output.prog := by no_hook
theorem noHook_final : NoHook Final.finalStmt := by no_hook
theorem noHook_prepMainS : NoHook OracleR.prepMainS := by no_hook
theorem noHook_transS : NoHook DrvT.transS := by no_hook
theorem noHook_chzBase : NoHook chzBase := by no_hook
theorem noHook_hostS : NoHook DrvH.hostS := by no_hook
theorem noHook_xS : NoHook DrvX.xS := by no_hook
theorem noHook_lvPar : NoHook DrvR.lvPar := by no_hook

/-! ## The drivers commute with filling -/

theorem l41S_fill (sM h : Stmt) : (L41.l41S sM).fill h = L41.l41S (sM.fill h) := by fill_dag

theorem pairS_fill (sM h : Stmt) : (L41.pairS sM).fill h = L41.pairS (sM.fill h) := by fill_dag

theorem upS_fill (sB sL sG sP h : Stmt) :
    (Up.upS sB sL sG sP).fill h = Up.upS (sB.fill h) (sL.fill h) (sG.fill h) (sP.fill h) := by
  fill_dag

theorem pieceS_fill (sL sB sBd sG h : Stmt) :
    (DrvP.pieceS sL sB sBd sG).fill h =
      DrvP.pieceS (sL.fill h) (sB.fill h) (sBd.fill h) (sG.fill h) := by
  fill_dag

theorem rgS_fill (sp sM h : Stmt) : (DrvG.rgS sp sM).fill h = DrvG.rgS (sp.fill h) (sM.fill h) := by
  fill_dag

theorem mgStep_fill (sM h : Stmt) : (DrvR.mgStep sM).fill h = DrvR.mgStep (sM.fill h) := by
  fill_dag

theorem lvLoop_fill (sH sR sX h : Stmt) :
    (DrvR.lvLoop sH sR sX).fill h = DrvR.lvLoop (sH.fill h) (sR.fill h) (sX.fill h) := by
  fill_dag

theorem downS_fill (sT sL sB h : Stmt) (n₀ : ℕ) :
    (DrvR.downS sT sL sB n₀).fill h = DrvR.downS (sT.fill h) (sL.fill h) (sB.fill h) n₀ := by
  fill_dag

/-! ## Filling the template gives the program -/

theorem chzUpH_fill : chzUpH.fill chzMerge = chzUp := by fill_dag

theorem chzLevelH_fill : chzLevelH.fill chzMerge = chzLevel := by fill_dag

theorem chzDownH_fill : chzDownH.fill chzMerge = chzDown := by fill_dag

theorem chzCoreH_fill : chzCoreH.fill chzMerge = chzCore := by fill_dag

/-- **Filling the template with the merge procedure gives the program.** -/
theorem chazelleStmtH_fill : chazelleStmtH.fill chzMerge = chazelleStmt := by fill_dag

end

end Chazelle.Refinement
