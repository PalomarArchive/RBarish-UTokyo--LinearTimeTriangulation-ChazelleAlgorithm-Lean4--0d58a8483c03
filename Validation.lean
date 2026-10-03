module

import Solution
import Chazelle.Hardening.Geometry.Adequacy
import Chazelle.Hardening.Geometry.Traversal
import Chazelle.Hardening.Rational.Certified
import Chazelle.Hardening.Rational.Check
import Chazelle.Hardening.Program.Correct
import Chazelle.Hardening.Program.Length
import Chazelle.Hardening.Rational.ChazelleCertified
import Chazelle.Hardening.Rational.ChazelleRun
import Chazelle.Hardening.Rational.StmtInterp
import Chazelle.Hardening.Machine.Tests
import Chazelle.Hardening.Combinatorics.UsesAll
import Chazelle.Hardening.Combinatorics.Incidence
import Chazelle.Hardening.Invariance.Affine
import Chazelle.Hardening.Invariance.Shift
import Chazelle.Hardening.Invariance.Nonvacuity
import Chazelle.Hardening.Examples.Positive
import Chazelle.Hardening.Examples.Negative
import Chazelle.Hardening.Constants.Bounds
import Chazelle.Refinement.Final
public meta import Lean.Elab.Command
public meta import Lean.Compiler.NoncomputableAttr

/-!
# Validation: organizer-side acceptance checks

This module is written from the *organizer's* side.  It imports the submitted solution and
states, for every required result, the exact type the organizer expects, written out here
independently of the solution.  `lake build Validation` fails unless every check passes:

* `#require_theorem n : T from M` — `n` is a theorem without universe parameters, declared in
  module `M`, whose type is *syntactically* (`Expr` equality up to α-equivalence, after
  elaboration of `T` in this file) the expected `T` — not merely definitionally equal — and
  whose axiom closure (`Lean.collectAxioms`) is contained in `propext`, `Classical.choice`,
  `Quot.sound`.  In particular `sorryAx`, `Lean.ofReduceBool` and `Lean.trustCompiler`
  (native evaluation) are rejected.
* `#require_def n : T from M` — `n` is a computable definition (no `noncomputable`) of type
  exactly `T`, declared in `M`, with the same axiom allowlist.  Computability is read from the
  environment's `noncomputable` flag; the definition is never evaluated or unfolded (some
  required constants, e.g. `chazelleC`, are astronomically large closed `Nat` terms).
* `#require_spec_closure n` — every `Chazelle.*` constant in the transitive closure of the type
  of `n` is declared in `Chazelle.Spec` (so the statement is about the authoritative
  specification and about nothing the solution introduced), and the closure's instances
  are reported.
* `example`s pinning the inferred instances the specification relies on.
* `#print axioms` with `#guard_msgs` for the headline theorem.

`scripts/validate.sh` builds this module with the pinned toolchain, replays it with
`leanchecker --fresh Validation`, runs the axiom audit and the external kernels, and records
logs and hashes in `docs/verification/`.  `Checks/SpecIdentity.lean` (run by the same script)
checks that `Challenge.lean` declares exactly the constants of `Chazelle/Spec.lean`.

The sections follow `docs/hardening/acceptance-manifest.md`.
-/

namespace Validation

open Lean Elab Command Term Meta

/-- The axiom allowlist (Palomar's `permitted_axioms`). -/
meta def allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- The module that declares `n`, if any. -/
meta def moduleOf (env : Environment) (n : Name) : Option Name :=
  (env.getModuleIdxFor? n).map fun i => env.header.moduleNames[i.toNat]!

/-- Check that the axiom closure of `n` is within the allowlist; return it. -/
meta def checkAxioms (n : Name) : CommandElabM (Array Name) := do
  let axs ← Lean.collectAxioms n
  for a in axs do
    unless allowedAxioms.contains a do
      throwError m!"{n} depends on the forbidden axiom {a} (all axioms: {axs})"
  return axs

/-- Elaborate an expected type written in this file; it must be closed and mvar-free. -/
meta def elabExpected (t : Syntax) : CommandElabM Expr := liftTermElabM do
  let e ← elabType t
  synthesizeSyntheticMVarsNoPostponing
  let e ← instantiateMVars e
  if e.hasMVar then throwError m!"expected type {e} still has metavariables"
  return e

/-- Render an axiom list on one line. -/
meta def showAxioms (axs : Array Name) : String := ", ".intercalate (axs.map toString).toList

/-- Check the declaring module of `n`. -/
meta def checkModule (n : Name) (m? : Option Name) : CommandElabM Unit := do
  if let some m := m? then
    let actual := moduleOf (← getEnv) n
    unless actual == some m do
      throwError m!"{n} is declared in {actual}, expected {m}"

/-- `#require_theorem n : T from M`; see the module docstring. -/
syntax (name := requireTheorem) "#require_theorem " ident " : " term (" from " ident)? : command

/-- `#require_def n : T from M`; see the module docstring. -/
syntax (name := requireDef) "#require_def " ident " : " term (" from " ident)? : command

/-- `#require_spec_closure n`; see the module docstring. -/
syntax (name := requireSpecClosure) "#require_spec_closure " ident : command

@[command_elab requireTheorem] public meta def elabRequireTheorem : CommandElab := fun stx => do
  let n := stx[1].getId
  let expected ← elabExpected stx[3]
  let m? := if stx[4].isNone then none else some stx[4][1].getId
  let some ci := (← getEnv).find? n | throwError m!"required theorem {n} is not declared"
  -- Under the module system an imported theorem is seen through its module's public interface,
  -- where its proof is not loaded and it is presented as an `axiomInfo`.  A genuine axiom is
  -- then still rejected by `checkAxioms` (its axiom closure contains itself).
  let (kind, t) ← match ci with
    | .thmInfo t => pure ("theorem", t.toConstantVal)
    | .axiomInfo t => pure ("theorem (imported, proof not loaded)", t.toConstantVal)
    | _ => throwError m!"{n} is not a theorem"
  unless t.levelParams.isEmpty do throwError m!"{n} has universe parameters {t.levelParams}"
  unless t.type == expected do
    throwError m!"{n} has type{indentExpr t.type}\nbut the organizer expects{indentExpr expected}"
  checkModule n m?
  let axs ← checkAxioms n
  if axs.contains n then throwError m!"{n} is an axiom"
  logInfo m!"VALIDATED {kind} {n} (module {(moduleOf (← getEnv) n).getD .anonymous}); \
    axioms [{showAxioms axs}]"

@[command_elab requireDef] public meta def elabRequireDef : CommandElab := fun stx => do
  let n := stx[1].getId
  let expected ← elabExpected stx[3]
  let m? := if stx[4].isNone then none else some stx[4][1].getId
  let env ← getEnv
  let some ci := env.find? n | throwError m!"required definition {n} is not declared"
  let .defnInfo d := ci | throwError m!"{n} is not a definition"
  unless d.levelParams.isEmpty do throwError m!"{n} has universe parameters {d.levelParams}"
  unless d.type == expected do
    throwError m!"{n} has type{indentExpr d.type}\nbut the organizer expects{indentExpr expected}"
  if isNoncomputable env n then throwError m!"{n} is noncomputable"
  checkModule n m?
  let axs ← checkAxioms n
  logInfo m!"VALIDATED computable definition {n} (module {(moduleOf env n).getD .anonymous}); \
    axioms [{showAxioms axs}]"

@[command_elab requireSpecClosure] public meta def elabRequireSpecClosure : CommandElab := fun stx => do
  let n := stx[1].getId
  let env ← getEnv
  let some ci := env.find? n | throwError m!"{n} is not declared"
  -- Constants reachable from the *statement*: the type of `n`, then types and values of
  -- definitions, constructors and inductive types (not proofs of theorems).
  let mut work : Array Name := ci.type.getUsedConstants
  let mut seen : NameSet := {}
  let mut spec : Array Name := #[]
  let mut insts : Array Name := #[]
  while h : 0 < work.size do
    let c := work[work.size - 1]
    work := work.pop
    if seen.contains c then continue
    seen := seen.insert c
    let some info := env.find? c | throwError m!"closure of {n}: {c} not found"
    if (`Chazelle).isPrefixOf c then
      unless moduleOf env c == some `Chazelle.Spec do
        throwError m!"the statement of {n} uses {c}, declared in {moduleOf env c}, \
          not in Chazelle.Spec"
      spec := spec.push c
    if isInstanceCore env c then insts := insts.push c
    let mut used := info.type.getUsedConstants
    match info with
    | .defnInfo d => used := used ++ d.value.getUsedConstants
    | .inductInfo i => used := used ++ i.ctors.toArray
    | .ctorInfo i => used := used.push i.induct
    | _ => pure ()
    for u in used do
      unless seen.contains u do work := work.push u
  logInfo m!"VALIDATED statement closure of {n}: {seen.size} constants; the {spec.size} \
    Chazelle.* constants all come from Chazelle.Spec: {spec.qsort Name.lt}"

end Validation

/-! ## The authoritative target

`Chazelle.LinearTimeTriangulation` is the proposition of `Chazelle/Spec.lean` (identical,
constant by constant, to the one in `Challenge.lean`: `Checks/SpecIdentity.lean` and
`lake comparator`). -/

#require_theorem Chazelle.linear_time_triangulation : Chazelle.LinearTimeTriangulation
  from Solution

#require_theorem Chazelle.Core.linearTimeTriangulation : Chazelle.LinearTimeTriangulation
  from Chazelle.Core.MainTheorem

#require_spec_closure Chazelle.linear_time_triangulation

/-- The target, restated by the organizer with its definition unfolded one level: a fixed
program and positive constants `C`, `K` such that every simple polygon is triangulated within
`C·(n+1)` steps with natural words at most `K·(n+1)`. -/
example : ∃ (prog : Chazelle.Program) (C K : ℕ), 0 < C ∧ 0 < K ∧
    ∀ P : Chazelle.Polygon, P.Simple →
      ∃ out : List Chazelle.Polygon.Triangle,
        Chazelle.RunsWithin prog P (K * (P.n + 1)) (C * (P.n + 1)) out ∧ P.Triangulates out :=
  Chazelle.linear_time_triangulation

/--
info: 'Chazelle.linear_time_triangulation' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms Chazelle.linear_time_triangulation

/-! ## The inferred instances the specification relies on

The plane is `ℝ × ℝ` with the product topology of the order/metric topology of `ℝ`;
`convexHull ℝ` uses the standard `ℝ`-module structure on the product; `interior` and
`connectedComponentIn` are taken in that topology. -/

example : Chazelle.Point = (ℝ × ℝ) := rfl
example : (inferInstance : TopologicalSpace Chazelle.Point) = instTopologicalSpaceProd := rfl
example : (inferInstance : TopologicalSpace ℝ) =
    (inferInstance : PseudoMetricSpace ℝ).toUniformSpace.toTopologicalSpace := rfl
example : (inferInstance : Module ℝ Chazelle.Point) = Prod.instModule := rfl
example (a b : Chazelle.Point) : a + b = (a.1 + b.1, a.2 + b.2) := rfl
example (r : ℝ) (a : Chazelle.Point) : r • a = (r * a.1, r * a.2) := rfl

/-! ## The named program, explicit constants, safety

The organizer's statement for the named objects is the body of `LinearTimeTriangulation` with
the witnesses replaced by `chazelleProgram`, `chazelleC`, `chazelleK`; the existential target
is re-derived here from it.  `chazelleProgram` is the read-guarded compilation of the
structured program `chazelleStmt` (`chazelleProgram_eq`); its length is a proved number.

**Never evaluate `chazelleC` / `chazelleK`.**  They are closed natural-number terms containing
e.g. `2 ^ (2 ^ 30 + 15)`; the kernel evaluates closed `Nat` arithmetic whenever it compares such
a term with a non-identical one and runs out of memory (13 GB measured).  So nothing here uses
`rfl`, `decide`, `omega`, `norm_num`, `#reduce` or `#eval` on them: types are compared
syntactically, computability is the environment's `noncomputable` flag, axioms come from
`collectAxioms`, and positivity is a proved theorem. -/

section NamedProgram
open Chazelle Chazelle.Hardening Chazelle.Hardening.Program

#require_def Chazelle.Hardening.Program.chazelleProgram : Program
  from Chazelle.Hardening.Program.Defs
#require_def Chazelle.Hardening.Program.chazelleC : ℕ from Chazelle.Hardening.Program.Defs
#require_def Chazelle.Hardening.Program.chazelleK : ℕ from Chazelle.Hardening.Program.Defs
#require_def Chazelle.Hardening.Program.chazelleStmt : Chazelle.Machine.Stmt
  from Chazelle.Hardening.Program.Defs
#require_def Chazelle.Hardening.Program.chazelleT : ℕ from Chazelle.Hardening.Program.Defs
#require_def Chazelle.Hardening.Program.guard : ℕ → Chazelle.Machine.Stmt → Chazelle.Machine.Stmt
  from Chazelle.Hardening.Program.Guard
#require_def Chazelle.Machine.Stmt.compile : Chazelle.Machine.Stmt → ℕ → Program
  from Chazelle.Machine.Structured

#require_theorem Chazelle.Hardening.Program.chazelleProgram_eq :
  chazelleProgram = (Program.guard chazelleT chazelleStmt).compile 0 ++ [Instr.halt]
  from Chazelle.Hardening.Program.Defs
#require_theorem Chazelle.Hardening.Program.chazelleProgram_length :
  chazelleProgram.length = 5379788170 from Chazelle.Hardening.Program.Length

#require_theorem Chazelle.Hardening.Program.chazelleC_pos : 0 < chazelleC
  from Chazelle.Hardening.Program.Correct
#require_theorem Chazelle.Hardening.Program.chazelleK_pos : 0 < chazelleK
  from Chazelle.Hardening.Program.Correct
#require_theorem Chazelle.Hardening.Program.chazelleProgram_correct :
  0 < chazelleC ∧ 0 < chazelleK ∧
    ∀ P : Polygon, P.Simple → ∃ out : List Polygon.Triangle,
      RunsWithin chazelleProgram P (chazelleK * (P.n + 1)) (chazelleC * (P.n + 1)) out ∧
        P.Triangulates out
  from Chazelle.Hardening.Program.Correct
#require_theorem Chazelle.Hardening.Program.linear_time_triangulation_named :
  LinearTimeTriangulation from Chazelle.Hardening.Program.Correct

/-- The existential target as a corollary of the named theorem (organizer-side). -/
example : LinearTimeTriangulation :=
  ⟨chazelleProgram, chazelleC, chazelleK, chazelleProgram_correct⟩

-- Safety of the submitted program: every valid-input run is safe in the guarded semantics (no
-- out-of-range input read, no invalid fetch, no division by zero), and the program is
-- statically well formed.
#require_theorem Chazelle.Hardening.Program.chazelleProgram_safe :
  ∀ P : Polygon, P.Simple → ∃ out : List Polygon.Triangle,
    SafeRun chazelleProgram P (chazelleK * (P.n + 1)) (chazelleC * (P.n + 1)) out ∧
      P.Triangulates out
  from Chazelle.Hardening.Program.Correct
#require_theorem Chazelle.Hardening.Program.chazelleProgram_wellFormed :
  wellFormed chazelleProgram = true from Chazelle.Hardening.Program.Correct

end NamedProgram

/-! ## Explicit interior region

The helper definitions are pinned by `Iff.rfl`/`rfl` against organizer-written bodies, so the
companion theorems below are about the intended notions. -/

section InteriorRegion
open Chazelle

example (P : Polygon) (p : Point) :
    P.InteriorRegion p ↔ p ∉ P.boundary ∧ IsBoundedSet (connectedComponentIn (P.boundary)ᶜ p) :=
  Iff.rfl
example (P : Polygon) : P.filled' = P.boundary ∪ {p | P.InteriorRegion p} := rfl

#require_theorem Chazelle.Hardening.filled'_eq_filled :
  ∀ (P : Polygon), P.filled' = P.filled from Chazelle.Hardening.Geometry.Interior
#require_theorem Chazelle.Hardening.mem_filled_iff_interiorRegion :
  ∀ (P : Polygon) {p : Point}, p ∉ P.boundary → (p ∈ P.filled ↔ P.InteriorRegion p)
  from Chazelle.Hardening.Geometry.Interior
#require_theorem Chazelle.Hardening.interiorRegion_eq :
  ∀ (P : Polygon), {p | P.InteriorRegion p} = P.filled \ P.boundary
  from Chazelle.Hardening.Geometry.Interior
#require_theorem Chazelle.Hardening.isBoundedSet_iff_isBounded :
  ∀ (S : Set Point), IsBoundedSet S ↔ Bornology.IsBounded S
  from Chazelle.Hardening.Geometry.Interior

end InteriorRegion

/-! ## Geometric adequacy of `Simple` and `filled`

The traversal `trav P : ℝ → Point` is a helper definition; it is pinned down completely by the
two required characterisation theorems (`n`-periodic; affine from vertex `i` to vertex
`(i+1) mod n` on `[i, i+1]`). -/

section Adequacy
open Chazelle Chazelle.Hardening Set Function

#require_theorem Chazelle.Hardening.trav_nat_add_smul :
  ∀ (P : Polygon) {i : ℕ}, i < P.n → ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) 1 →
    trav P (i + t) = (1 - t) • P.vtx i + t • P.vtx ((i + 1) % P.n)
  from Chazelle.Hardening.Geometry.Traversal
#require_theorem Chazelle.Hardening.trav_periodic :
  ∀ (P : Polygon), Periodic (trav P) (P.n : ℝ) from Chazelle.Hardening.Geometry.Traversal
#require_theorem Chazelle.Hardening.range_trav :
  ∀ (P : Polygon), 0 < P.n → range (trav P) = P.boundary
  from Chazelle.Hardening.Geometry.Traversal
#require_theorem Chazelle.Hardening.simple_iff_injOn :
  ∀ (P : Polygon), P.Simple ↔ 3 ≤ P.n ∧ InjOn (trav P) (Ico (0 : ℝ) P.n)
  from Chazelle.Hardening.Geometry.Traversal
#require_theorem Chazelle.Hardening.simple_iff_injOn_Icc :
  ∀ (P : Polygon), P.Simple ↔ 3 ≤ P.n ∧ ∀ s ∈ Icc (0 : ℝ) P.n, ∀ s' ∈ Icc (0 : ℝ) P.n,
      trav P s = trav P s' → s = s' ∨ (s = 0 ∧ s' = P.n) ∨ (s = P.n ∧ s' = 0)
  from Chazelle.Hardening.Geometry.Traversal
#require_theorem Chazelle.Hardening.simple_iff_injective_travCircle :
  ∀ (P : Polygon), P.Simple ↔ 3 ≤ P.n ∧ Injective (travCircle P)
  from Chazelle.Hardening.Geometry.Traversal
#require_theorem Chazelle.Hardening.simple_homeomorph_boundary :
  ∀ {P : Polygon}, P.Simple →
    ∃ e : AddCircle (P.n : ℝ) ≃ₜ P.boundary, ∀ x, (e x : Point) = travCircle P x
  from Chazelle.Hardening.Geometry.Traversal
#require_theorem Chazelle.Hardening.simple_boundary_homeomorph_circle :
  ∀ {P : Polygon}, P.Simple → Nonempty (P.boundary ≃ₜ Circle)
  from Chazelle.Hardening.Geometry.Traversal
example (P : Polygon) (s : ℝ) : travCircle P (s : AddCircle (P.n : ℝ)) = trav P s :=
  travCircle_coe P s

#require_theorem Chazelle.Hardening.simple_components :
  ∀ {P : Polygon}, P.Simple →
    boundaryComplComponents P = {interior P.filled, P.filledᶜ} ∧ interior P.filled ≠ P.filledᶜ ∧
      Bornology.IsBounded (interior P.filled) ∧ ¬ Bornology.IsBounded P.filledᶜ
  from Chazelle.Hardening.Geometry.Adequacy
example (P : Polygon) : boundaryComplComponents P =
    {C | ∃ p, p ∉ P.boundary ∧ connectedComponentIn P.boundaryᶜ p = C} := rfl
#require_theorem Chazelle.Hardening.simple_components_encard :
  ∀ {P : Polygon}, P.Simple → (boundaryComplComponents P).encard = 2 ∧
      {C ∈ boundaryComplComponents P | Bornology.IsBounded C}.encard = 1
  from Chazelle.Hardening.Geometry.Adequacy
#require_theorem Chazelle.Hardening.simple_card_connectedComponents :
  ∀ {P : Polygon}, P.Simple → Nat.card (ConnectedComponents (P.boundaryᶜ : Set Point)) = 2
  from Chazelle.Hardening.Geometry.Adequacy
#require_theorem Chazelle.Hardening.simple_interior_filled_nonempty :
  ∀ {P : Polygon}, P.Simple → (interior P.filled).Nonempty
  from Chazelle.Hardening.Geometry.Adequacy
#require_theorem Chazelle.Hardening.isCompact_filled' :
  ∀ (P : Polygon), IsCompact P.filled from Chazelle.Hardening.Geometry.Adequacy
#require_theorem Chazelle.Hardening.simple_frontier_filled :
  ∀ {P : Polygon}, P.Simple → frontier P.filled = P.boundary
  from Chazelle.Hardening.Geometry.Adequacy
#require_theorem Chazelle.Hardening.simple_closure_interior_filled :
  ∀ {P : Polygon}, P.Simple → closure (interior P.filled) = P.filled
  from Chazelle.Hardening.Geometry.Adequacy

end Adequacy

/-! ## Every input vertex is used -/

section UsesAllVertices
open Chazelle

example (P : Polygon) (T : List Polygon.Triangle) :
    P.UsesAllVertices T ↔ ∀ i < P.n, ∃ t ∈ T, i = t.1 ∨ i = t.2.1 ∨ i = t.2.2 := Iff.rfl
example (P : Polygon) (T : List Polygon.Triangle) :
    P.TriangulatesAll T ↔ P.Triangulates T ∧ P.UsesAllVertices T := Iff.rfl

#require_theorem Chazelle.Hardening.triangulates_iff_triangulatesAll :
  ∀ {P : Polygon}, P.Simple → ∀ {T : List Polygon.Triangle},
    P.Triangulates T ↔ P.TriangulatesAll T
  from Chazelle.Hardening.Combinatorics.UsesAll
#require_theorem Chazelle.Hardening.usesAllVertices_of_triangulates :
  ∀ {P : Polygon}, P.Simple → ∀ {T : List Polygon.Triangle},
    P.Triangulates T → P.UsesAllVertices T
  from Chazelle.Hardening.Combinatorics.UsesAll

end UsesAllVertices

/-! ## Edge incidence and combinatorics of `Triangulates`

Sides are unordered index pairs (`Sym2 ℕ`) counted with multiplicity over the triangle
occurrences; the helper definitions are pinned below. -/

section Combinatorics
open Chazelle Chazelle.Hardening.Combinatorics

example (t : Polygon.Triangle) : triSides t = [s(t.1, t.2.1), s(t.2.1, t.2.2), s(t.2.2, t.1)] := rfl
example (T : List Polygon.Triangle) : sideList T = T.flatMap triSides := rfl
example (T : List Polygon.Triangle) : cornerList T = T.flatMap fun t => [t.1, t.2.1, t.2.2] := rfl
example (P : Polygon) (i : ℕ) : P.cycleEdge i = s(i, (i + 1) % P.n) := rfl
example (P : Polygon) : P.cycleEdges = (Finset.range P.n).image P.cycleEdge := rfl
example (P : Polygon) (a b : ℕ) : sideSeg P s(a, b) = segment (P.vtx a) (P.vtx b) := rfl
example (T : List Polygon.Triangle) (i j : Fin T.length) :
    (dualGraph T).Adj i j ↔ i ≠ j ∧ ∃ e ∈ triSides T[i.1], e ∈ triSides T[j.1] := Iff.rfl

#require_theorem Chazelle.Hardening.Combinatorics.count_cycleEdge :
  ∀ {P : Polygon} {T : List Polygon.Triangle}, P.Simple → P.Triangulates T →
    ∀ {k : ℕ}, k < P.n → (sideList T).count (P.cycleEdge k) = 1
  from Chazelle.Hardening.Combinatorics.Incidence
#require_theorem Chazelle.Hardening.Combinatorics.count_of_not_mem_cycleEdges :
  ∀ {P : Polygon} {T : List Polygon.Triangle}, P.Simple → P.Triangulates T →
    ∀ {e : Sym2 ℕ}, e ∈ sideList T → e ∉ P.cycleEdges → (sideList T).count e = 2
  from Chazelle.Hardening.Combinatorics.Incidence
#require_theorem Chazelle.Hardening.Combinatorics.card_interiorSides :
  ∀ {P : Polygon} {T : List Polygon.Triangle}, P.Simple → P.Triangulates T →
    {x ∈ (sideList T).toFinset | x ∉ P.cycleEdges}.card = P.n - 3
  from Chazelle.Hardening.Combinatorics.Incidence
#require_theorem Chazelle.Hardening.Combinatorics.card_sides :
  ∀ {P : Polygon} {T : List Polygon.Triangle}, P.Simple → P.Triangulates T →
    (sideList T).toFinset.card = 2 * P.n - 3
  from Chazelle.Hardening.Combinatorics.Incidence
#require_theorem Chazelle.Hardening.Combinatorics.usedVertices_eq :
  ∀ {P : Polygon} {T : List Polygon.Triangle}, P.Simple → P.Triangulates T →
    (cornerList T).toFinset = Finset.range P.n
  from Chazelle.Hardening.Combinatorics.Incidence
#require_theorem Chazelle.Hardening.Combinatorics.euler_characteristic :
  ∀ {P : Polygon} {T : List Polygon.Triangle}, P.Simple → P.Triangulates T →
    ((cornerList T).toFinset.card : ℤ) - ((sideList T).toFinset.card : ℤ) + (T.length : ℤ) = 1
  from Chazelle.Hardening.Combinatorics.Incidence
#require_theorem Chazelle.Hardening.Combinatorics.boundary_sides_eq :
  ∀ {P : Polygon} {T : List Polygon.Triangle}, P.Simple → P.Triangulates T →
    {e ∈ (sideList T).toFinset | (sideList T).count e = 1} = P.cycleEdges
  from Chazelle.Hardening.Combinatorics.Incidence
#require_theorem Chazelle.Hardening.Combinatorics.union_boundary_sides :
  ∀ {P : Polygon} {T : List Polygon.Triangle}, P.Simple → P.Triangulates T →
    {p | ∃ e ∈ sideList T, (sideList T).count e = 1 ∧ p ∈ sideSeg P e} = P.boundary
  from Chazelle.Hardening.Combinatorics.Incidence
#require_theorem Chazelle.Hardening.Combinatorics.dualGraph_connected :
  ∀ {P : Polygon} {T : List Polygon.Triangle}, P.Simple → P.Triangulates T →
    (dualGraph T).Connected
  from Chazelle.Hardening.Combinatorics.Incidence
#require_theorem Chazelle.Hardening.Combinatorics.card_edgeSet_dualGraph :
  ∀ {P : Polygon} {T : List Polygon.Triangle}, P.Simple → P.Triangulates T →
    Nat.card (dualGraph T).edgeSet = P.n - 3
  from Chazelle.Hardening.Combinatorics.Incidence
#require_theorem Chazelle.Hardening.Combinatorics.dualGraph_isTree :
  ∀ {P : Polygon} {T : List Polygon.Triangle}, P.Simple → P.Triangulates T →
    (dualGraph T).IsTree
  from Chazelle.Hardening.Combinatorics.Incidence

end Combinatorics

/-! ## Invariance and nonvacuity

Shift and reversal: the forward transports hold for every output list; the `iff` forms need the
indices in range (`TriInRange`), since the index maps send out-of-range indices to valid ones. -/

section Invariance
open Chazelle Chazelle.Hardening.Invariance

example (P : Polygon) (s : ℕ) : shiftPoly P s = ⟨P.vertices.rotate s⟩ := rfl
example (P : Polygon) : reversePoly P = ⟨P.vertices.reverse⟩ := rfl
example (f : Point → Point) (P : Polygon) : mapPoly f P = ⟨P.vertices.map f⟩ := rfl
example (σ : ℕ → ℕ) (t : Polygon.Triangle) : triMap σ t = (σ t.1, σ t.2.1, σ t.2.2) := rfl
example (n : ℕ) (t : Polygon.Triangle) : TriInRange n t ↔ t.1 < n ∧ t.2.1 < n ∧ t.2.2 < n :=
  Iff.rfl
example (t t' : Polygon.Triangle) : TriPerm t t' ↔ [t.1, t.2.1, t.2.2].Perm [t'.1, t'.2.1, t'.2.2] :=
  Iff.rfl

#require_theorem Chazelle.Hardening.Invariance.triangulates_perm_iff :
  ∀ {P : Polygon} {T T' : List Polygon.Triangle}, T.Perm T' → (P.Triangulates T ↔ P.Triangulates T')
  from Chazelle.Hardening.Invariance.Transport
#require_theorem Chazelle.Hardening.Invariance.triangulates_triPerm_iff :
  ∀ {P : Polygon} {T T' : List Polygon.Triangle},
    List.Forall₂ TriPerm T T' → (P.Triangulates T ↔ P.Triangulates T')
  from Chazelle.Hardening.Invariance.Transport
#require_theorem Chazelle.Hardening.Invariance.simple_shiftPoly_iff :
  ∀ (P : Polygon) (s : ℕ), (shiftPoly P s).Simple ↔ P.Simple
  from Chazelle.Hardening.Invariance.Shift
#require_theorem Chazelle.Hardening.Invariance.triangulates_shiftPoly :
  ∀ (P : Polygon) (s : ℕ) {T : List Polygon.Triangle}, P.Triangulates T →
    (shiftPoly P s).Triangulates (T.map (triMap fun i => (i + P.n - s % P.n) % P.n))
  from Chazelle.Hardening.Invariance.Shift
#require_theorem Chazelle.Hardening.Invariance.triangulates_shiftPoly_iff_of_lt :
  ∀ (P : Polygon) {s : ℕ}, s < P.n → ∀ {T : List Polygon.Triangle},
    (∀ t ∈ T, TriInRange P.n t) →
      (P.Triangulates T ↔ (shiftPoly P s).Triangulates (T.map (triMap fun i => (i + P.n - s) % P.n)))
  from Chazelle.Hardening.Invariance.Shift
#require_theorem Chazelle.Hardening.Invariance.triangulates_shiftPoly_iff :
  ∀ (P : Polygon) (s : ℕ) {T : List Polygon.Triangle}, (∀ t ∈ T, TriInRange P.n t) →
    (P.Triangulates T ↔
      (shiftPoly P s).Triangulates (T.map (triMap fun i => (i + P.n - s % P.n) % P.n)))
  from Chazelle.Hardening.Invariance.Shift
#require_theorem Chazelle.Hardening.Invariance.triangulates_of_triangulates_shiftPoly :
  ∀ (P : Polygon) (s : ℕ) {T : List Polygon.Triangle}, (shiftPoly P s).Triangulates T →
    P.Triangulates (T.map (triMap fun i => (i + s) % P.n))
  from Chazelle.Hardening.Invariance.Shift
#require_theorem Chazelle.Hardening.Invariance.triangulates_reversePoly :
  ∀ (P : Polygon) {T : List Polygon.Triangle}, P.Triangulates T →
    (reversePoly P).Triangulates (T.map (triMap fun i => P.n - 1 - i))
  from Chazelle.Hardening.Invariance.Shift
#require_theorem Chazelle.Hardening.Invariance.triangulates_of_triangulates_reversePoly :
  ∀ (P : Polygon) {T : List Polygon.Triangle}, (reversePoly P).Triangulates T →
    P.Triangulates (T.map (triMap fun i => P.n - 1 - i))
  from Chazelle.Hardening.Invariance.Shift
#require_theorem Chazelle.Hardening.Invariance.simple_reversePoly_iff :
  ∀ (P : Polygon), (reversePoly P).Simple ↔ P.Simple
  from Chazelle.Hardening.Invariance.Shift
#require_theorem Chazelle.Hardening.Invariance.triangulates_reversePoly_iff :
  ∀ (P : Polygon) {T : List Polygon.Triangle}, (∀ t ∈ T, TriInRange P.n t) →
    (P.Triangulates T ↔ (reversePoly P).Triangulates (T.map (triMap fun i => P.n - 1 - i)))
  from Chazelle.Hardening.Invariance.Shift
#require_theorem Chazelle.Hardening.Invariance.simple_mapPoly_iff :
  ∀ (A : Point ≃ᵃ[ℝ] Point) (P : Polygon), (mapPoly A P).Simple ↔ P.Simple
  from Chazelle.Hardening.Invariance.Affine
#require_theorem Chazelle.Hardening.Invariance.triangulates_mapPoly_iff :
  ∀ (A : Point ≃ᵃ[ℝ] Point) (P : Polygon) {T : List Polygon.Triangle},
    (mapPoly A P).Triangulates T ↔ P.Triangulates T
  from Chazelle.Hardening.Invariance.Affine
#require_theorem Chazelle.Hardening.Invariance.filled_mapPoly :
  ∀ (A : Point ≃ᵃ[ℝ] Point) (P : Polygon), (mapPoly A P).filled = A '' P.filled
  from Chazelle.Hardening.Invariance.Affine
#require_theorem Chazelle.Hardening.Invariance.exists_simple_polygon :
  ∀ n ≥ 3, ∃ P : Polygon, P.n = n ∧ P.Simple
  from Chazelle.Hardening.Invariance.Nonvacuity
#require_theorem Chazelle.Hardening.Invariance.exists_simple_polygon_triangulates :
  ∀ n ≥ 3, ∃ (P : Polygon) (T : List Polygon.Triangle), P.n = n ∧ P.Simple ∧ P.Triangulates T
  from Chazelle.Hardening.Invariance.Nonvacuity
example (n : ℕ) :
    parabolaPoly n = ⟨(List.range n).map fun i : ℕ => ((i : ℝ), (i : ℝ) ^ 2)⟩ := rfl
#require_theorem Chazelle.Hardening.Invariance.parabolaPoly_simple :
  ∀ {n : ℕ}, 3 ≤ n → (parabolaPoly n).Simple
  from Chazelle.Hardening.Invariance.Nonvacuity
#require_theorem Chazelle.Hardening.Invariance.parabolaPoly_integer :
  ∀ (n i : ℕ), i < (parabolaPoly n).n → ∃ a b : ℤ, (parabolaPoly n).vtx i = ((a : ℝ), (b : ℝ))
  from Chazelle.Hardening.Invariance.Nonvacuity

end Invariance

/-! ## Geometric regression suite

Each example polygon is pinned to an organizer-written vertex list by `rfl`; the required
theorems state simplicity / an explicit triangulation (positive examples) or non-simplicity
(negative examples). -/

section Examples
open Chazelle Chazelle.Hardening.Examples

example : exTriangle = ⟨[(0, 0), (1, 0), (0, 1)]⟩ := rfl
example : exArrowhead = ⟨[(2, 1), (4, 0), (2, 4), (0, 0)]⟩ := rfl
example : exLShape = ⟨[(1, 1), (1, 2), (0, 2), (0, 0), (2, 0), (2, 1)]⟩ := rfl
example : exLShapeT = [(0, 1, 2), (2, 3, 0), (3, 4, 0), (4, 5, 0)] := rfl
example : exCollinear = ⟨[(0, 2), (0, 0), (1, 0), (2, 0), (3, 0), (3, 2)]⟩ := rfl
example : exLShapeRev = ⟨[(2, 1), (2, 0), (0, 0), (0, 2), (1, 2), (1, 1)]⟩ := rfl
example : exLShapeShift = ⟨[(0, 2), (0, 0), (2, 0), (2, 1), (1, 1), (1, 2)]⟩ := rfl
example : exAffineImage = ⟨[(4, 2), (5, 5), (3, 5), (1, -1), (5, -1), (6, 2)]⟩ := rfl
example : exBowTie = ⟨[(0, 0), (1, 1), (1, 0), (0, 1)]⟩ := rfl
example : exPinched = ⟨[(0, 0), (1, 1), (2, 0), (2, 2), (1, 1), (0, 2)]⟩ := rfl
example : exSpike = ⟨[(0, 0), (2, 0), (1, 0), (1, 1)]⟩ := rfl
example : exTouching = ⟨[(0, 0), (4, 0), (4, 4), (2, 0), (0, 4)]⟩ := rfl
example : exDigon = ⟨[(0, 0), (1, 0)]⟩ := rfl

-- triangle
#require_theorem Chazelle.Hardening.Examples.exTriangle_simple : exTriangle.Simple
  from Chazelle.Hardening.Examples.Positive
#require_theorem Chazelle.Hardening.Examples.exTriangle_triangulates :
  exTriangle.Triangulates [(0, 1, 2)] from Chazelle.Hardening.Examples.Positive
-- concave
#require_theorem Chazelle.Hardening.Examples.exArrowhead_simple : exArrowhead.Simple
  from Chazelle.Hardening.Examples.Positive
#require_theorem Chazelle.Hardening.Examples.exArrowhead_triangulates :
  exArrowhead.Triangulates [(0, 1, 2), (2, 3, 0)] from Chazelle.Hardening.Examples.Positive
-- concave, axis-parallel edges, repeated coordinate values
#require_theorem Chazelle.Hardening.Examples.exLShape_simple : exLShape.Simple
  from Chazelle.Hardening.Examples.Positive
#require_theorem Chazelle.Hardening.Examples.exLShape_triangulates :
  exLShape.Triangulates exLShapeT from Chazelle.Hardening.Examples.Positive
-- a chain of consecutive collinear (straight-angle) vertices, all retained
#require_theorem Chazelle.Hardening.Examples.exCollinear_straight :
  det (exCollinear.vtx 1) (exCollinear.vtx 2) (exCollinear.vtx 3) = 0 ∧
    det (exCollinear.vtx 2) (exCollinear.vtx 3) (exCollinear.vtx 4) = 0 ∧
    exCollinear.vtx 2 ∈ segment (exCollinear.vtx 1) (exCollinear.vtx 3) ∧
    exCollinear.vtx 3 ∈ segment (exCollinear.vtx 2) (exCollinear.vtx 4)
  from Chazelle.Hardening.Examples.Positive
#require_theorem Chazelle.Hardening.Examples.exCollinear_simple : exCollinear.Simple
  from Chazelle.Hardening.Examples.Positive
#require_theorem Chazelle.Hardening.Examples.exCollinear_triangulates :
  exCollinear.Triangulates [(0, 1, 2), (2, 3, 0), (3, 4, 0), (4, 5, 0)]
  from Chazelle.Hardening.Examples.Positive
-- reversed orientation, cyclic shift, affine image
#require_theorem Chazelle.Hardening.Examples.exLShapeRev_simple : exLShapeRev.Simple
  from Chazelle.Hardening.Examples.Positive
#require_theorem Chazelle.Hardening.Examples.exLShapeRev_triangulates :
  exLShapeRev.Triangulates [(5, 4, 3), (3, 2, 5), (2, 1, 5), (1, 0, 5)]
  from Chazelle.Hardening.Examples.Positive
#require_theorem Chazelle.Hardening.Examples.exLShapeShift_simple : exLShapeShift.Simple
  from Chazelle.Hardening.Examples.Positive
#require_theorem Chazelle.Hardening.Examples.exLShapeShift_triangulates :
  exLShapeShift.Triangulates [(4, 5, 0), (0, 1, 4), (1, 2, 4), (2, 3, 4)]
  from Chazelle.Hardening.Examples.Positive
#require_theorem Chazelle.Hardening.Examples.exAffineImage_simple : exAffineImage.Simple
  from Chazelle.Hardening.Examples.Positive
#require_theorem Chazelle.Hardening.Examples.exAffineImage_triangulates :
  exAffineImage.Triangulates exLShapeT from Chazelle.Hardening.Examples.Positive
-- negative examples
#require_theorem Chazelle.Hardening.Examples.exBowTie_not_simple : ¬ exBowTie.Simple
  from Chazelle.Hardening.Examples.Negative
#require_theorem Chazelle.Hardening.Examples.exPinched_not_simple : ¬ exPinched.Simple
  from Chazelle.Hardening.Examples.Negative
#require_theorem Chazelle.Hardening.Examples.exSpike_not_simple : ¬ exSpike.Simple
  from Chazelle.Hardening.Examples.Negative
#require_theorem Chazelle.Hardening.Examples.exTouching_not_simple : ¬ exTouching.Simple
  from Chazelle.Hardening.Examples.Negative
#require_theorem Chazelle.Hardening.Examples.exDigon_not_simple : ¬ exDigon.Simple
  from Chazelle.Hardening.Examples.Negative

end Examples

/-! ## Machine semantics

Helper notions are pinned against organizer-written bodies (`RunsExactly`, `OutOfRangeRead`);
the explicit-outcome (`step₂`), guarded (`stepG`, `SafeRun`) and trace (`IsTrace`) semantics are
connected to the specification's `step`/`RunsWithin` by the required equivalences. -/

section Machine
open Chazelle Chazelle.Hardening

example (prog : Program) (P : Polygon) (W k : ℕ) (out : List Polygon.Triangle) :
    RunsExactly prog P W k out ↔
      (∀ i, i ≤ k → ∃ c, run prog P i initConfig = some c ∧ WordsBounded W c) ∧
      ∃ c, run prog P k initConfig = some c ∧ AtHalt prog c ∧ c.output = out := Iff.rfl
example (prog : Program) (P : Polygon) (c : Config) :
    OutOfRangeRead prog P c ↔
      ∃ r a, (prog[c.pc]? = some (.readX r a) ∨ prog[c.pc]? = some (.readY r a)) ∧
        P.n ≤ c.nreg a := Iff.rfl

-- Explicit outcomes `continue | halted | fault reason`
#require_theorem Chazelle.Hardening.step_eq_cont? :
  ∀ (prog : Program) (P : Polygon) (c : Config), step prog P c = (step₂ prog P c).cont?
  from Chazelle.Hardening.Machine.Outcome
#require_theorem Chazelle.Hardening.runsWithin_iff_succeedsWithin₂ :
  ∀ {prog : Program} {P : Polygon} {W : ℕ} {out : List Polygon.Triangle} {steps : ℕ},
    RunsWithin prog P W steps out ↔ SucceedsWithin₂ prog P W steps out
  from Chazelle.Hardening.Machine.Outcome
-- Guarded input reads
#require_theorem Chazelle.Hardening.stepG_eq_step₂ :
  ∀ {prog : Program} {P : Polygon} {c : Config},
    ¬ OutOfRangeRead prog P c → stepG prog P c = step₂ prog P c
  from Chazelle.Hardening.Machine.Guarded
#require_theorem Chazelle.Hardening.safeRun_iff :
  ∀ {prog : Program} {P : Polygon} {W steps : ℕ} {out : List Polygon.Triangle},
    SafeRun prog P W steps out ↔
      RunsWithin prog P W steps out ∧
        ∀ (i : ℕ) (c : Config), run prog P i initConfig = some c → ¬ OutOfRangeRead prog P c
  from Chazelle.Hardening.Machine.Guarded
#require_theorem Chazelle.Hardening.wellFormed_run_pc_lt :
  ∀ {prog : Program} {P : Polygon}, wellFormed prog = true →
    ∀ {i : ℕ} {c : Config}, run prog P i initConfig = some c → c.pc < prog.length
  from Chazelle.Hardening.Machine.Guarded
#require_def Chazelle.Hardening.wellFormed : Program → Bool from Chazelle.Hardening.Machine.Guarded
-- Traces and execution laws
#require_theorem Chazelle.Hardening.runsWithin_iff_trace :
  ∀ {prog : Program} {P : Polygon} {W steps : ℕ} {out : List Polygon.Triangle},
    RunsWithin prog P W steps out ↔ ∃ cs, IsTrace prog P W cs out ∧ cs.length ≤ steps
  from Chazelle.Hardening.Machine.Trace
#require_theorem Chazelle.Hardening.run_deterministic :
  ∀ {prog : Program} {P : Polygon} {k : ℕ} {c c₁ c₂ : Config},
    run prog P k c = some c₁ → run prog P k c = some c₂ → c₁ = c₂
  from Chazelle.Hardening.Machine.Trace
#require_theorem Chazelle.Hardening.RunsExactly.unique :
  ∀ {prog : Program} {P : Polygon} {W k k' W' : ℕ} {out out' : List Polygon.Triangle},
    RunsExactly prog P W k out → RunsExactly prog P W' k' out' → k = k' ∧ out = out'
  from Chazelle.Hardening.Machine.Trace
#require_theorem Chazelle.Hardening.IsTrace.unique :
  ∀ {prog : Program} {P : Polygon} {W : ℕ} {cs cs' : List Config} {W' : ℕ}
    {out out' : List Polygon.Triangle},
    IsTrace prog P W cs out → IsTrace prog P W' cs' out' → cs = cs' ∧ out = out'
  from Chazelle.Hardening.Machine.Trace
#require_theorem Chazelle.Hardening.runsWithin_mono :
  ∀ {prog : Program} {P : Polygon} {W W' steps steps' : ℕ} {out : List Polygon.Triangle},
    RunsWithin prog P W steps out → W ≤ W' → steps ≤ steps' → RunsWithin prog P W' steps' out
  from Chazelle.Hardening.Machine.Trace
#require_theorem Chazelle.Hardening.RunsWithin.n_sub_one_le :
  ∀ {prog : Program} {P : Polygon} {W steps : ℕ} {out : List Polygon.Triangle},
    RunsWithin prog P W steps out → P.Triangulates out → P.n - 1 ≤ steps
  from Chazelle.Hardening.Machine.Trace
-- Resources
#require_theorem Chazelle.Hardening.RunsWithin.mem_zero_of_lt :
  ∀ {prog : Program} {P : Polygon} {W steps : ℕ} {out : List Polygon.Triangle},
    RunsWithin prog P W steps out → ∀ {i : ℕ} {c : Config}, run prog P i initConfig = some c →
      ∀ {a : ℕ}, W < a → c.nmem a = 0 ∧ c.rmem a = 0
  from Chazelle.Hardening.Machine.Resources
#require_theorem Chazelle.Hardening.RunsWithin.size_le :
  ∀ {prog : Program} {P : Polygon} {K steps : ℕ} {out : List Polygon.Triangle},
    RunsWithin prog P (K * (P.n + 1)) steps out → ∀ {i : ℕ} {c : Config},
      run prog P i initConfig = some c →
        (∀ r, Nat.size (c.nreg r) ≤ Nat.size K + Nat.size (P.n + 1)) ∧
          ∀ a, Nat.size (c.nmem a) ≤ Nat.size K + Nat.size (P.n + 1)
  from Chazelle.Hardening.Machine.Resources

end Machine

/-! ## Executable exact-rational interpreter

`QPolygon.toPolygon` (the embedding) is pinned by `rfl`; the interpreter entry points are
required to be computable definitions; the simulation/decision theorems are stated against
the specification's `run`, `AtHalt`, `RunsWithin`. -/

section RationalInterpreter
open Chazelle Chazelle.Hardening.Rational

example (P : QPolygon) :
    P.toPolygon = ⟨P.vertices.map fun p => ((p.1 : ℝ), (p.2 : ℝ))⟩ := rfl

#require_def Chazelle.Hardening.Rational.qexec :
  Program → QPolygon → ℕ → Option (ℕ × List Polygon.Triangle)
  from Chazelle.Hardening.Rational.Interp
#require_def Chazelle.Hardening.Rational.qexecW :
  Program → QPolygon → ℕ → Option (ℕ × List Polygon.Triangle × ℕ)
  from Chazelle.Hardening.Rational.Words
#require_def Chazelle.Hardening.Rational.checkRunsWithin :
  Program → QPolygon → ℕ → ℕ → List Polygon.Triangle → Bool
  from Chazelle.Hardening.Rational.Words
#require_theorem Chazelle.Hardening.Rational.qexec_eq_some_iff :
  ∀ {prog : Program} {P : QPolygon} {fuel k : ℕ} {out : List Polygon.Triangle},
    qexec prog P fuel = some (k, out) ↔
      k ≤ fuel ∧ ∃ c, run prog P.toPolygon k initConfig = some c ∧ AtHalt prog c ∧ c.output = out
  from Chazelle.Hardening.Rational.Interp
#require_theorem Chazelle.Hardening.Rational.qexec_eq_none_iff :
  ∀ {prog : Program} {P : QPolygon} {fuel : ℕ},
    qexec prog P fuel = none ↔
      ∀ k, k ≤ fuel → ∀ c, run prog P.toPolygon k initConfig = some c → ¬ AtHalt prog c
  from Chazelle.Hardening.Rational.Interp
#require_theorem Chazelle.Hardening.Rational.step_toConfig :
  ∀ (prog : Program) (P : QPolygon) (c : QConfig),
    step prog P.toPolygon (toConfig c) = (qstep prog P c).map toConfig
  from Chazelle.Hardening.Rational.Interp
#require_theorem Chazelle.Hardening.Rational.run_toConfig :
  ∀ (prog : Program) (P : QPolygon) (k : ℕ) (c : QConfig),
    run prog P.toPolygon k (toConfig c) = (qrun prog P k c).map toConfig
  from Chazelle.Hardening.Rational.Interp
#require_theorem Chazelle.Hardening.Rational.runsWithin_iff_qexecW :
  ∀ {prog : Program} {P : QPolygon} {W S : ℕ} {out : List Polygon.Triangle},
    RunsWithin prog P.toPolygon W S out ↔
      ∃ k w, qexecW prog P S = some (k, out, w) ∧ k + 1 ≤ S ∧ w ≤ W
  from Chazelle.Hardening.Rational.Words
#require_theorem Chazelle.Hardening.Rational.checkRunsWithin_iff :
  ∀ {prog : Program} {P : QPolygon} {W S : ℕ} {out : List Polygon.Triangle},
    checkRunsWithin prog P W S out = true ↔ RunsWithin prog P.toPolygon W S out
  from Chazelle.Hardening.Rational.Words

end RationalInterpreter

/-! ## The submitted program: certified rational runs

A halting run of the structured rational interpreter on the read-guarded `chazelleStmt` is a
`RunsWithin` run of `chazelleProgram` itself; on a simple input its output triangulates the
polygon and the run is safe and within the proved bounds.  (The observed runs on seven polygons
are recorded in `docs/hardening/rational-interpreter.md`; they are `#eval` evidence, not
proofs.) -/

section D18Chazelle
open Chazelle Chazelle.Hardening Chazelle.Hardening.Program Chazelle.Hardening.Rational

#require_def Chazelle.Hardening.Rational.qexecStmtG :
  ℕ → Chazelle.Machine.Stmt → QPolygon → QConfig → ℕ → SOutcome
  from Chazelle.Hardening.Rational.StmtInterp
#require_theorem Chazelle.Hardening.Rational.qexecStmtG_runsWithin :
  ∀ {t : ℕ} {s : Chazelle.Machine.Stmt} {P : QPolygon} {limit : ℕ} {c' : QConfig} {k w : ℕ},
    qexecStmtG t s P qinit limit = SOutcome.ok c' k w →
      RunsWithin ((Program.guard t s).compile 0 ++ [Instr.halt]) P.toPolygon w (k + 1) c'.output
  from Chazelle.Hardening.Rational.StmtInterp
#require_theorem Chazelle.Hardening.Rational.qexecStmt_runsWithin :
  ∀ {s : Chazelle.Machine.Stmt} {P : QPolygon} {limit : ℕ} {c' : QConfig} {k w : ℕ},
    qexecStmt s P qinit limit = SOutcome.ok c' k w →
      RunsWithin (s.compile 0 ++ [Instr.halt]) P.toPolygon w (k + 1) c'.output
  from Chazelle.Hardening.Rational.StmtInterp
#require_theorem Chazelle.Hardening.Rational.chazelle_runsWithin_of_qexecStmtG :
  ∀ {P : QPolygon} {limit : ℕ} {c' : QConfig} {k w : ℕ},
    qexecStmtG chazelleT chazelleStmt P qinit limit = SOutcome.ok c' k w →
      RunsWithin chazelleProgram P.toPolygon w (k + 1) c'.output
  from Chazelle.Hardening.Rational.ChazelleRun
#require_theorem Chazelle.Hardening.Rational.chazelle_meetsSpec :
  MeetsSpec chazelleProgram chazelleC chazelleK
  from Chazelle.Hardening.Rational.ChazelleCertified
#require_theorem Chazelle.Hardening.Rational.chazelle_safe_of_runsWithin :
  ∀ {P : Polygon}, P.Simple → ∀ {W S : ℕ} {out : List Polygon.Triangle},
    RunsWithin chazelleProgram P W S out →
      P.Triangulates out ∧
        SafeRun chazelleProgram P (chazelleK * (P.n + 1)) (chazelleC * (P.n + 1)) out
  from Chazelle.Hardening.Rational.ChazelleCertified
#require_theorem Chazelle.Hardening.Rational.chazelle_qexecStmtG_triangulates :
  ∀ {P : QPolygon}, P.toPolygon.Simple → ∀ {limit : ℕ} {c' : QConfig} {k w : ℕ},
    qexecStmtG chazelleT chazelleStmt P qinit limit = SOutcome.ok c' k w →
      P.toPolygon.Triangulates c'.output ∧
        SafeRun chazelleProgram P.toPolygon (chazelleK * (P.toPolygon.n + 1))
          (chazelleC * (P.toPolygon.n + 1)) c'.output ∧
        RunsWithin chazelleProgram P.toPolygon w (k + 1) c'.output
  from Chazelle.Hardening.Rational.ChazelleCertified
#require_theorem Chazelle.Hardening.Rational.runsWithin_output_unique :
  ∀ {prog : Program} {P : Polygon} {W W' S S' : ℕ} {out out' : List Polygon.Triangle},
    RunsWithin prog P W S out → RunsWithin prog P W' S' out' → out = out'
  from Chazelle.Hardening.Rational.Certified

end D18Chazelle

/-! ## Certified bounds on the explicit constants

`chazelleC` and `chazelleK` are explicit, but astronomically large; these theorems certify their
size without evaluating them (`docs/hardening/time-accounting.md` §4).  Both have exactly
646 642 932 decimal digits.  They bound the constants of the proof, not the program's actual
cost. -/

section A2sizes
open Chazelle Chazelle.Hardening.Program

#require_theorem Chazelle.Hardening.Program.chazelleC_log_bounds :
  2 ^ (2 ^ 31 + 617673) ≤ chazelleC ∧ chazelleC < 2 ^ (2 ^ 31 + 617675)
  from Chazelle.Hardening.Constants.Bounds
#require_theorem Chazelle.Hardening.Program.chazelleK_log_bounds :
  2 ^ (2 ^ 31 + 617672) ≤ chazelleK ∧ chazelleK < 2 ^ (2 ^ 31 + 617674)
  from Chazelle.Hardening.Constants.Bounds
#require_theorem Chazelle.Hardening.Program.two_pow_two_pow_31_lt_chazelleC :
  2 ^ (2 ^ 31) < chazelleC
  from Chazelle.Hardening.Constants.Bounds
#require_theorem Chazelle.Hardening.Program.chazelleC_lt_two_pow_two_pow_32 :
  chazelleC < 2 ^ (2 ^ 32)
  from Chazelle.Hardening.Constants.Bounds
#require_theorem Chazelle.Hardening.Program.two_pow_two_pow_31_lt_chazelleK :
  2 ^ (2 ^ 31) < chazelleK
  from Chazelle.Hardening.Constants.Bounds
#require_theorem Chazelle.Hardening.Program.chazelleK_lt_two_pow_two_pow_32 :
  chazelleK < 2 ^ (2 ^ 32)
  from Chazelle.Hardening.Constants.Bounds

end A2sizes

/-! ## The merge-level refinement theorem

`docs/hardening/refinement-design.md`.  For every simple polygon the run of the submitted program
is, at the granularity of merges, a run of the abstract model `Alg` of Chazelle's algorithm: the
template `chazelleStmtH` (the program with the marker `hook` at every call site of the merge
procedure `chzMerge`) runs from `initConfig` with calls of `chzMerge` (`ExecH`), its log of calls
is unique, decodes call by call (`MergeObs`) into the merge list of a valid `Alg.Run` on `Qof P`
in which every merge is one of Lemma 3.5 (`Alg.MergeStep`), and the same merges are calls of the
guarded merge code inside the run of `chazelleProgram`.  The model `Alg` (`Refinement/Alg/*.lean`)
is the part a reviewer checks against the paper; the definitions are pinned below by
organizer-written bodies.  With the program's threshold `chzN₀ = 2^30 + 2` the down phase has no
merge for `n < 2^30 + 2` (finding R1). -/

section Refinement
open Chazelle Chazelle.Machine Chazelle.Core Chazelle.Refinement

-- the marker, filling, the template
#require_def Chazelle.Refinement.hookReg : ℕ from Chazelle.Refinement.Hook
#require_def Chazelle.Refinement.hook : Chazelle.Machine.Stmt from Chazelle.Refinement.Hook
#require_def Chazelle.Machine.Stmt.fill :
  Chazelle.Machine.Stmt → Chazelle.Machine.Stmt → Chazelle.Machine.Stmt
  from Chazelle.Refinement.Hook
#require_def Chazelle.Refinement.chazelleStmtH : Chazelle.Machine.Stmt
  from Chazelle.Refinement.Template

example : hookReg = 1099511627777 := rfl
example : hook = .instr (.constN hookReg 0) := rfl
example : chazelleStmtH = .seq chzCoreH Final.finalStmt := rfl

#require_theorem Chazelle.Refinement.chazelleStmtH_fill :
  chazelleStmtH.fill Chazelle.Hardening.Program.chzMerge = Chazelle.Hardening.Program.chazelleStmt
  from Chazelle.Refinement.Template

-- the observed semantics: filling, determinism
#require_theorem Chazelle.Refinement.exec_fill_iff :
  ∀ {P : Polygon} {W : ℕ} {h s : Stmt} {c c' : Config} {k : ℕ},
    Exec P W (s.fill h) c c' k ↔ ∃ L, ExecH P W (Exec P W h) s c c' k L
  from Chazelle.Refinement.Hook
#require_theorem Chazelle.Refinement.ExecH.det :
  ∀ {P : Polygon} {W : ℕ} {R : Config → Config → ℕ → Prop}, CallFun R →
    ∀ {s : Stmt} {c c₁ c₂ : Config} {k₁ k₂ : ℕ} {L₁ L₂ : List Call},
      ExecH P W R s c c₁ k₁ L₁ → ExecH P W R s c c₂ k₂ L₂ → c₁ = c₂ ∧ k₁ = k₂ ∧ L₁ = L₂
  from Chazelle.Refinement.HookDet

example (R : Config → Config → ℕ → Prop) :
    CallFun R ↔ ∀ c c₁ c₂ k₁ k₂, R c c₁ k₁ → R c c₂ k₂ → c₁ = c₂ ∧ k₁ = k₂ := Iff.rfl

-- the decoding of a merge call
example (P : Polygon) (e : Call) (ev : Alg.MergeEv) : MergeObs P e ev ↔ ObsIO P (e.c, e.c') ev :=
  Iff.rfl
example (P : Polygon) (x : Config × Config) (ev : Alg.MergeEv) :
    ObsIO P x ev ↔
      (∃ Hs, JunctionAt x.1.nmem (rd x.1 bMerge 0) (rd x.1 bMerge 1) (rd x.1 bMerge 2) (Qof P) Hs
          ev.J) ∧
        (∃ N, NFAt x.1.nmem (rd x.1 bMerge 3) N ∧ N.F (chainModel ev.J.left) (Qof P) = ev.S₁) ∧
        (∃ N, NFAt x.1.nmem (rd x.1 bMerge 4) N ∧ N.F (chainModel ev.J.right) (Qof P) = ev.S₂) ∧
        rd x.1 bMerge 5 = ev.γ₀ ∧ rd x.1 bMerge 6 = ev.γ ∧ rd x.1 bMerge 7 = ev.D ∧
        (∃ N, NFAt x.2.nmem (rd x.2 bMerge 8) N ∧ N.F (chainModel ev.J.whole) (Qof P) = ev.S') :=
  Iff.rfl

-- one merge (Lemma 3.5) and a run of the model
example (Q : Polygon) (J : Merge.Junction) (S₁ S₂ : Set (Set Point)) (γ₀ γ D : ℕ)
    (S' : Set (Set Point)) :
    Alg.MergeStep Q J S₁ S₂ γ₀ γ D S' ↔
      Alg.MergeIn Q J S₁ S₂ γ₀ γ D ∧
        ∃ T, Alg.Restored Q J (J.fusion S₁ S₂ ∪ glueChords J) T (γ₀ + fuseLoss) D ∧
          Alg.Enforced Q J T S' γ D := Iff.rfl
example (Q : Polygon) (J : Merge.Junction) (F T : Set (Set Point)) (γ D : ℕ) :
    Alg.Restored Q J F T γ D ↔
      F ⊆ T ∧ (chainModel J.whole).ChordFamily Q T ∧ (chainModel J.whole).DegLe T D ∧
        (chainModel J.whole).Semigranular T γ ∧
        (∃ d₀, (chainModel J.whole).DegLe F d₀ ∧ T.ncard ≤ 2 ^ (d₀ + 1) * (F.ncard + 1)) ∧
        Alg.RestoreRounds (chainModel J.whole) D F T := Iff.rfl
example (Q : Polygon) (J : Merge.Junction) (T S' : Set (Set Point)) (γ D : ℕ) :
    Alg.Enforced Q J T S' γ D ↔
      S' ⊆ T ∧ Alg.Canonical (chainModel J.whole) Q S' γ D ∧
        Alg.Contracts (chainModel J.whole) γ T S' := Iff.rfl
example (M : Model) (Q : Polygon) (S : Set (Set Point)) (γ D : ℕ) :
    Alg.Canonical M Q S γ D ↔ M.ChordFamily Q S ∧ M.DegLe S D ∧ M.Granular S γ := Iff.rfl
example (Q : Polygon) (e : Alg.MergeEv) :
    e.Valid Q ↔ Alg.MergeStep Q e.J e.S₁ e.S₂ e.γ₀ e.γ e.D e.S' := Iff.rfl
example (Q : Polygon) (A : Alg.Run Q) : A.merges = A.up ++ A.down := rfl
example (Q : Polygon) (n₀ : ℕ) (A : Alg.Run Q) :
    A.Valid Q n₀ ↔ Alg.UpRun (Alg.MergeEv.Valid Q) Q A.T A.up ∧
      Alg.DownRun (Alg.MergeEv.Valid Q) Q A.T n₀ (A.T (topGrade Q.n) 0) A.down := Iff.rfl
example : chzN₀ = 2 ^ 30 + 2 := rfl

-- the theorem
#require_def Chazelle.Config.atPc : Config → ℕ → Config from Chazelle.Refinement.Final
example (c : Config) (p : ℕ) : c.atPc p = { c with pc := p } := rfl

#require_theorem Chazelle.Refinement.chazelleProgram_refines :
  ∀ (P : Polygon), P.Simple →
    ∃ (W k : ℕ) (cf : Config) (L : List Call) (A : Alg.Run (Qof P)),
      ExecH P W (Exec P W Chazelle.Hardening.Program.chzMerge) chazelleStmtH initConfig cf k L ∧
      (∀ W' k' cf' L', ExecH P W' (Exec P W' Chazelle.Hardening.Program.chzMerge) chazelleStmtH
          initConfig cf' k' L' → cf' = cf ∧ k' = k ∧ L' = L) ∧
      A.Valid (Qof P) chzN₀ ∧ List.Forall₂ (MergeObs P) L A.merges ∧
      (∀ ev ∈ A.merges, ev.Valid (Qof P)) ∧ P.Triangulates cf.output ∧
      ∃ L' : List Call, List.Forall₂ (MergeObs P) L' A.merges ∧
        L'.Pairwise (fun x y => x.t + x.k ≤ y.t) ∧
        ∀ x ∈ L', ∃ site, SubAt (Stmt.compile (Chazelle.Hardening.Program.guard
              Chazelle.Hardening.Program.chazelleT Chazelle.Hardening.Program.chzMerge) site)
            Chazelle.Hardening.Program.chazelleProgram site ∧
          run Chazelle.Hardening.Program.chazelleProgram P x.t initConfig = some (x.c.atPc site) ∧
          run Chazelle.Hardening.Program.chazelleProgram P (x.t + x.k) initConfig =
            some (x.c'.atPc (site + Stmt.codeSize (Chazelle.Hardening.Program.guard
              Chazelle.Hardening.Program.chazelleT Chazelle.Hardening.Program.chzMerge)))
  from Chazelle.Refinement.Final

/--
info: 'Chazelle.Refinement.chazelleProgram_refines' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms Chazelle.Refinement.chazelleProgram_refines

end Refinement
