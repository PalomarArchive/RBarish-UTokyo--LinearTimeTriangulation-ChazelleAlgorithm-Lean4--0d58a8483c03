module

public import Chazelle.Hardening.Program.Defs
public meta import Chazelle.Hardening.Program.Extract
public meta import Chazelle.Hardening.Program.SafeAssemble
public meta import Chazelle.Hardening.Program.StmtOKGen
import all Chazelle.Core.BruteMain
import all Chazelle.Core.DownPhaseBaseMain
import all Chazelle.Core.DownPhaseDrvBExpD
import all Chazelle.Core.DownPhaseDrvBLoopMain
import all Chazelle.Core.DownPhaseDrvBRegB
import all Chazelle.Core.DownPhaseDrvBRegC
import all Chazelle.Core.DownPhaseDrvBTopMain
import all Chazelle.Core.DownPhaseDrvDMain
import all Chazelle.Core.DownPhaseDrvGMain
import all Chazelle.Core.DownPhaseDrvGPiece
import all Chazelle.Core.DownPhaseDrvHMain
import all Chazelle.Core.DownPhaseDrvLCMain
import all Chazelle.Core.DownPhaseDrvLSMain
import all Chazelle.Core.DownPhaseDrvLSOf
import all Chazelle.Core.DownPhaseDrvLTMain
import all Chazelle.Core.DownPhaseDrvMain
import all Chazelle.Core.DownPhaseDrvPCalls
import all Chazelle.Core.DownPhaseDrvPMain
import all Chazelle.Core.DownPhaseDrvPOf
import all Chazelle.Core.DownPhaseDrvRLvC
import all Chazelle.Core.DownPhaseDrvRMain
import all Chazelle.Core.DownPhaseDrvRSplF
import all Chazelle.Core.DownPhaseDrvTMain
import all Chazelle.Core.DownPhaseDrvXFinal
import all Chazelle.Core.DownPhaseDrvXMain
import all Chazelle.Core.DownPhaseNFSorted
import all Chazelle.Core.DownPhaseOracleIO
import all Chazelle.Core.FactsL23
import all Chazelle.Core.FuseAsmBuild
import all Chazelle.Core.FuseAsmSpec
import all Chazelle.Core.FuseAsmSweep
import all Chazelle.Core.FuseDeg
import all Chazelle.Core.GranBD
import all Chazelle.Core.GranTop
import all Chazelle.Core.Granularize
import all Chazelle.Core.Lemma41Merge
import all Chazelle.Core.Lemma41Of
import all Chazelle.Core.MainTheorem
import all Chazelle.Core.MergeAsmSpec
import all Chazelle.Core.NFBuildMain
import all Chazelle.Core.NFBuildSpec
import all Chazelle.Core.NFDecompMain
import all Chazelle.Core.OraclePrepMain
import all Chazelle.Core.Output
import all Chazelle.Core.ReductionNow
import all Chazelle.Core.ReductionNow2
import all Chazelle.Core.ReductionNow3
import all Chazelle.Core.ReductionNow4
import all Chazelle.Core.RestoreDrvMain
import all Chazelle.Core.RestoreFindOK
import all Chazelle.Core.RestoreSpecMain
import all Chazelle.Core.Setup
import all Chazelle.Core.ShootCutMain
import all Chazelle.Core.SpecAssembly
import all Chazelle.Core.SweepEvAsm
import all Chazelle.Core.SweepEvGen
import all Chazelle.Core.SweepEvInit5
import all Chazelle.Core.SweepEvKey2Main
import all Chazelle.Core.SweepEvLoopStart
import all Chazelle.Core.SweepEvMain
import all Chazelle.Core.SweepEvOrgs2
import all Chazelle.Core.SweepEvPrep
import all Chazelle.Core.SweepEvRest
import all Chazelle.Core.SweepEvRun2
import all Chazelle.Core.SweepEvStopBrute2
import all Chazelle.Core.SweepEvStopFace4
import all Chazelle.Core.SweepEvStopFin6
import all Chazelle.Core.SweepEvStopFin8
import all Chazelle.Core.SweepEvStopFinS2
import all Chazelle.Core.SweepEvStopLoop
import all Chazelle.Core.SweepEvStopM1C2
import all Chazelle.Core.SweepEvStopM1C5
import all Chazelle.Core.SweepEvStopM2C3
import all Chazelle.Core.SweepEvStopPar
import all Chazelle.Core.SweepEvStopRF
import all Chazelle.Core.SweepEvStopSort6
import all Chazelle.Core.SweepEvWin
import all Chazelle.Core.SweepIoAsm5
import all Chazelle.Core.SweepIoBrute
import all Chazelle.Core.SweepIoCand0Main
import all Chazelle.Core.SweepIoCand0T
import all Chazelle.Core.SweepIoCand1
import all Chazelle.Core.SweepIoCand1B
import all Chazelle.Core.SweepIoCand1Shr
import all Chazelle.Core.SweepIoCand1Tab
import all Chazelle.Core.SweepIoLab0
import all Chazelle.Core.SweepIoLab0A
import all Chazelle.Core.SweepIoLoop
import all Chazelle.Core.SweepIoMain
import all Chazelle.Core.SweepIoQry
import all Chazelle.Core.SweepIoS0CandBsMain
import all Chazelle.Core.SweepIoS0CandFinal
import all Chazelle.Core.SweepIoS0CandInitFull
import all Chazelle.Core.SweepIoS0CandInitMain
import all Chazelle.Core.SweepIoS0CandQ5
import all Chazelle.Core.UpPhaseCost2
import all Chazelle.Core.UpPhaseOf
import all Chazelle.Final.Driver
import all Init.Core
import all Init.Prelude

/-!
# The named program is correct

**`chazelleProgram_correct`**: the named, computable program `chazelleProgram` with the explicit
constants `chazelleC`, `chazelleK` (`Defs.lean`) meets the target specification
`Chazelle.LinearTimeTriangulation` *for these particular objects*.  The existential target is
re-derived from it as a corollary (`linear_time_triangulation_named`).

## How the proof is built

The proof of `Chazelle.Core.linearTimeTriangulation` is constructive along its spine.  The
tactic `chz_build` below does the following:

1. It reduces that proof lazily (`Extract.lean`) until the final assembly
   `linear_of_core hcore hfin hsh` is reached, and takes its three arguments.
2. It peels the existentials `∃ s C K` off `hcore` (the visibility-map stage, `CoreStageSpec`)
   and off `hfin` (the final stage, `FinalStageSpec`).  This gives the stage programs, the
   stage constants, and the closed proofs of the stage bodies.
3. It applies `chz_assemble` (`Assemble.lean`) to them.
4. It rewrites propositionally (`Eq.mp`/`congrArg`, `chzRewrite`) with the equations
   `lemma36Oracle_query`, `lemma36Oracle_prep`, `κs_lemma36Oracle`, `lemma36Oracle_κ` (the
   noncomputable oracle structure is replaced by its programs and constants) and `ceil_K1_eq`
   (the real ceiling is replaced by a natural-number expression), so that the program and the
   constants become computable.
5. It checks that the values of `chazelleC` and `chazelleK` are *syntactically* the constants
   obtained, and closes the goal with the term.

The kernel type-checks the whole term when the theorem is added.  Nothing is trusted from the
tactic; only syntactic (structural) comparisons of the constants are left to the kernel, which
never has to evaluate them.

**Why `import all`.**  Under the module system an imported theorem is seen without its proof.
The lazy reduction must unfold the bodies of the theorems on the spine of the main proof: 143
theorems in the modules imported with `all`, plus `Iff.mp`, `Iff.refl`, `Iff.rfl`, `And.right`
from `Init.Core`/`Init.Prelude`.  These imports add no axioms and no declarations.
-/

namespace Chazelle.Hardening.Program

open Lean Elab Tactic Meta in
/-- Rewrite the proof `p : T` along the closed equation `e : lhs = rhs` (all occurrences of
`lhs`, which must occur), by `Eq.mp (congrArg (fun x => T[x]) e) p`; returns the new proof and
type (`T[rhs]`, checked to be the instantiated motive). -/
meta def chzRewrite (p T e : Expr) : MetaM (Expr × Expr) := do
  let some (α, lhs, rhs) := (← inferType e).eq? | throwError "not an equation: {e}"
  let body ← kabstract T lhs
  unless body.hasLooseBVars do return (p, T)
  let T' := body.instantiate1 rhs
  let u ← getLevel α
  let e' := mkAppN (mkConst ``congrArg [u, 1]) #[α, mkSort Level.zero, lhs, rhs,
    .lam `x α body .default, e]
  return (mkAppN (mkConst ``Eq.mp [Level.zero]) #[T, T', e', p], T')

open Lean Elab Tactic Meta in
/-- Build the proof of the assembled statement (see the module docstring); returns the proof
and its type. -/
meta def chzBuildProof (asm : Name) (pre post : Array Expr) : MetaM (Expr × Expr) := do
  let args ← (lazyFindArgs (mkConst ``Chazelle.Core.linearTimeTriangulation)
    ``Chazelle.Core.linear_of_core).run' {}
  unless args.size == 3 do throwError "unexpected application of linear_of_core"
  let (wsC, hC) ← (lazyPeelN args[0]! 3).run' {}
  let (wsF, hF) ← (lazyPeelN args[1]! 3).run' {}
  -- the visibility-map stage is passed as the readable `chzCore`; the kernel checks that the
  -- extracted stage proof is about it (comparison of statements, no arithmetic)
  let asmArgs := pre ++ #[mkConst ``chzCore, wsC[1]!, wsC[2]!, hC, wsF[0]!, wsF[1]!, wsF[2]!, hF,
    args[2]!] ++ post
  let p := mkAppN (mkConst asm) asmArgs
  let T ← instantiateForall (← getConstInfo asm).type asmArgs
  -- 1. the oracle of Lemma 3.6: its programs and constants
  let (p, T) ← chzRewrite p T (mkConst ``lemma36Oracle_query)
  let (p, T) ← chzRewrite p T (mkConst ``lemma36Oracle_prep)
  let (p, T) ← chzRewrite p T (mkConst ``κs_lemma36Oracle)
  let (p, T) ← chzRewrite p T (mkConst ``lemma36Oracle_κ)
  if (T.find? (· == mkConst ``Chazelle.Core.OracleR.lemma36Oracle)).isSome then
    throwError "the oracle remains"
  -- 2. the ceiling: `⌈312 * K1 a b g o + 3200⌉₊ = 312 * chzK1N a b g o + 3200`
  let some occ := T.find? (fun e => e.isAppOfArity ``Nat.ceil 5)
    | throwError "no ceiling in the assembled constants"
  let k1 := occ.appArg!.appFn!.appArg!.appArg!
  unless k1.isAppOfArity ``Chazelle.Core.Up.K1 4 do throwError "unexpected ceiling {occ}"
  let e := mkAppN (mkConst ``ceil_K1_eq) k1.getAppArgs
  let some (_, lhs, _) := (← inferType e).eq? | throwError "ceil_K1_eq"
  unless lhs == occ do throwError "ceil_K1_eq does not match the ceiling syntactically"
  let (p, T) ← chzRewrite p T e
  if (T.find? (fun e => e.isAppOfArity ``Nat.ceil 5)).isSome then
    throwError "a second ceiling remains"
  return (p, T)

open Lean Elab Tactic Meta in
/-- Check that the named constants
`cName`, `kName` unfold *syntactically* to the assembled constants of `T` (the kernel then
compares them structurally, never evaluating them). -/
meta def chzCheck (T : Expr) (cName kName : Name) : MetaM Unit := do
  let some (pc, rest) := T.and? | throwError "unexpected statement"
  let some (pk, _) := rest.and? | throwError "unexpected statement"
  unless (← getConstInfo cName).value! == pc.appArg! do
    throwError "{cName} is not syntactically the assembled step constant"
  unless (← getConstInfo kName).value! == pk.appArg! do
    throwError "{kName} is not syntactically the assembled word constant"

open Lean Elab Tactic Meta in
/-- The unguarded assembly (`chz_assemble`). -/
elab "chz_build" : tactic => do
  let (p, T) ← chzBuildProof ``chz_assemble #[] #[]
  chzCheck T ``chazelleCUnguarded ``chazelleK
  (← getMainGoal).assign p
  replaceMainGoal []

open Lean Elab Tactic Meta in
/-- The guarded assembly (`chz_assemble_safe`), with the syntactic side condition
`StmtOK chazelleT (chzCore ; finalStmt)` proved by a DAG-shaped proof (`genStmtOK`). -/
elab "chz_build_safe" : tactic => do
  let t := mkConst ``chazelleT
  let s := mkApp2 (mkConst ``Chazelle.Machine.Stmt.seq) (mkConst ``chzCore)
    (mkConst ``Chazelle.Final.finalStmt)
  let (hok, _) ← (genStmtOK t s).run {}
  let (p, T) ← chzBuildProof ``chz_assemble_safe #[t] #[hok]
  let some (T1, _) := T.and? | throwError "unexpected statement"
  -- the goal is `(…) ∧ wellFormed chazelleProgram = true`; check the first part's constants
  chzCheck T1 ``chazelleC ``chazelleK
  (← getMainGoal).assign p
  replaceMainGoal []

/-- The unguarded program meets the specification (with its own step constant). -/
public theorem chazelleProgramUnguarded_correct : 0 < chazelleCUnguarded ∧ 0 < chazelleK ∧
    ∀ P : Polygon, P.Simple → ∃ out : List Polygon.Triangle,
      RunsWithin chazelleProgramUnguarded P (chazelleK * (P.n + 1))
        (chazelleCUnguarded * (P.n + 1)) out ∧ P.Triangulates out := by
  chz_build

/-- **The named program: safe runs, linear time, triangulation, and static well-formedness.** -/
public theorem chazelleProgram_spec : (0 < chazelleC ∧ 0 < chazelleK ∧
    ∀ P : Polygon, P.Simple → ∃ out : List Polygon.Triangle,
      Hardening.SafeRun chazelleProgram P (chazelleK * (P.n + 1)) (chazelleC * (P.n + 1)) out ∧
        P.Triangulates out) ∧ Hardening.wellFormed chazelleProgram = true := by
  chz_build_safe

/-- **The named program runs safely.**  On every simple polygon its run in the
guarded semantics (`Chazelle.Hardening.SafeRun`) succeeds within `chazelleC (n + 1)` steps, with
natural words `≤ chazelleK (n + 1)`: no invalid instruction fetch, no division by zero, no
out-of-range input read (`SafeRun.stepSafe`); and its output triangulates the polygon. -/
public theorem chazelleProgram_safe : ∀ P : Polygon, P.Simple → ∃ out : List Polygon.Triangle,
    Hardening.SafeRun chazelleProgram P (chazelleK * (P.n + 1)) (chazelleC * (P.n + 1)) out ∧
      P.Triangulates out :=
  chazelleProgram_spec.1.2.2

/-- **The named program is statically well-formed** (all jump targets in range, ends in
`halt`). -/
public theorem chazelleProgram_wellFormed : Hardening.wellFormed chazelleProgram = true :=
  chazelleProgram_spec.2

/-- `chazelleC` is positive. -/
public theorem chazelleC_pos : 0 < chazelleC := chazelleProgram_spec.1.1

/-- `chazelleK` is positive. -/
public theorem chazelleK_pos : 0 < chazelleK := chazelleProgram_spec.1.2.1

/-- **The named program meets the specification.**  On every simple polygon,
`chazelleProgram` halts within `chazelleC · (n + 1)` steps, with every natural word of every
intermediate configuration at most `chazelleK · (n + 1)`, and its output triangulates the
polygon; the constants are positive. -/
public theorem chazelleProgram_correct : 0 < chazelleC ∧ 0 < chazelleK ∧
    ∀ P : Polygon, P.Simple → ∃ out : List Polygon.Triangle,
      RunsWithin chazelleProgram P (chazelleK * (P.n + 1)) (chazelleC * (P.n + 1)) out ∧
        P.Triangulates out :=
  ⟨chazelleC_pos, chazelleK_pos, fun P hP =>
    (chazelleProgram_safe P hP).imp fun _ h => ⟨h.1.runsWithin, h.2⟩⟩

/-- **The target, re-derived from the named program**: `LinearTimeTriangulation` with the
witnesses `chazelleProgram`, `chazelleC`, `chazelleK`. -/
public theorem linear_time_triangulation_named : LinearTimeTriangulation :=
  ⟨chazelleProgram, chazelleC, chazelleK, chazelleProgram_correct⟩

end Chazelle.Hardening.Program
