module

public import Chazelle.Hardening.Program.Defs
public meta import Chazelle.Hardening.Program.StmtOKGen
public meta import Chazelle.Hardening.Program.Defs

/-!
# The instruction listing of the named program

Not imported by the library; run it with

    lake env lean Checks/ProgramListing.lean

It writes `docs/hardening/program-listing.txt`, the **structured listing** of
`Chazelle.Hardening.Program.chazelleProgram`, and prints the exact program length.

**Why a structured listing.**  `chazelleProgram` is
`Stmt.compile (guard chazelleT chazelleStmt) 0 ++ [Instr.halt]` (`chazelleProgram_eq`).  There
are no subroutine calls, so the structured-to-flat compiler inlines every use of a building
block (the oracle query, the shooter, the sweep, the merge, …).  As a result the flat program has
**5 379 788 170** instructions (`chazelleProgram_length`, kernel-checked).  The unguarded
program `chazelleProgramUnguarded` has **4 161 197 326**.  A flat listing (one line per
instruction) would take more than 100 GB.  The statement, however, is a DAG of only about
27 000 distinct nodes, and that is what is listed.  Each node is one constructor of
`Machine.Stmt`:

    N<k> = instr <instruction>                       -- one machine instruction
    N<k> = seq N<i> N<j>                             -- code of N<i>, then code of N<j>
    N<k> = ifLtN a b N<then> N<else>                 -- brLtN a b; else; jump; then
    N<k> = whileLtN a b N<body>                      -- brLtN; jump; body; jump back
    (and ifLtR / whileLtR for real tests)

Each line also gives the size of the node's compiled code and, when the node is a named
definition of the development, its name.  The flat program is exactly `Stmt.compile` of the
root, followed by `halt`.  The compiler is defined in `Chazelle/Machine/Structured.lean`, and
its layout for each constructor is the one shown above.

**Kernel-checked connection.**  The listing is generated from the term
`guard chazelleT chazelleStmt` itself: the nodes are the `whnf`-normal forms of its subterms.
`chazelleProgram_eq` states, by `rfl`, that the named program is the compilation of that term.
`chazelleProgram_length` states its exact length; it is proved by a proof term shaped like the
same DAG (`code_size`).  The printing itself is not proved; the listing is for inspection.
-/

namespace Chazelle.Hardening.Program.Listing

open Lean Meta Elab Command Chazelle.Hardening.Program

/-- A natural-number argument, evaluated by the kernel. -/
meta def natArg (e : Expr) : MetaM String := do
  match Kernel.whnf (← getEnv) {} e with
  | .ok (.lit (.natVal n)) => return toString n
  | .ok r => return s!"{← ppExpr r}"
  | .error _ => return s!"{← ppExpr e}"

/-- An integer argument. -/
meta def intArg (e : Expr) : MetaM String := do
  match Kernel.whnf (← getEnv) {} e with
  | .ok r =>
    if r.isAppOfArity ``Int.ofNat 1 then natArg r.appArg!
    else if r.isAppOfArity ``Int.negSucc 1 then return s!"-(1+{← natArg r.appArg!})"
    else return s!"{← ppExpr r}"
  | .error _ => return s!"{← ppExpr e}"

/-- One instruction. -/
meta def instrStr (e : Expr) : MetaM String := do
  let w ← whnf e
  let some n := w.getAppFn.constName? | return s!"?{← ppExpr w}"
  let args := w.getAppArgs
  let name := n.componentsRev.head!.toString
  let strs ← args.mapIdxM fun i a => do
    if n == ``Chazelle.Instr.constR && i == 1 then intArg a else natArg a
  return " ".intercalate (name :: strs.toList)

/-- State of the listing: node numbers and lines. -/
structure LSt where
  ids : Std.HashMap Expr Nat := {}
  lines : Array String := #[]

/-- List the node `e`, returning its number. -/
meta partial def listNode (cs : Std.HashMap Expr (Nat × Expr)) (e : Expr) :
    StateRefT LSt MetaM Nat := do
  if let some i := (← get).ids.get? e then return i
  let w ← whnf e
  let args := w.getAppArgs
  -- the name of the definition the node comes from (under `guard t`, the guarded one)
  let src := if e.isAppOfArity ``guard 2 then e.appArg! else e
  let env ← getEnv
  let label := match src.getAppFn.constName? with
    | some c => if c == ``guard || !((env.find? c).any ConstantInfo.isDefinition) then "" else s!"   -- {c}"
    | none => ""
  let body ← match w.getAppFn.constName?, args.size with
    | some ``Chazelle.Machine.Stmt.skip, 0 => pure "skip"
    | some ``Chazelle.Machine.Stmt.instr, 1 => do pure s!"instr ({← instrStr args[0]!})"
    | some ``Chazelle.Machine.Stmt.seq, 2 => do
      let a ← listNode cs args[0]!; let b ← listNode cs args[1]!; pure s!"seq N{a} N{b}"
    | some ``Chazelle.Machine.Stmt.ifLtN, 4 => do
      let a ← listNode cs args[2]!; let b ← listNode cs args[3]!
      pure s!"ifLtN {← natArg args[0]!} {← natArg args[1]!} N{a} N{b}"
    | some ``Chazelle.Machine.Stmt.ifLtR, 4 => do
      let a ← listNode cs args[2]!; let b ← listNode cs args[3]!
      pure s!"ifLtR {← natArg args[0]!} {← natArg args[1]!} N{a} N{b}"
    | some ``Chazelle.Machine.Stmt.whileLtN, 3 => do
      let a ← listNode cs args[2]!; pure s!"whileLtN {← natArg args[0]!} {← natArg args[1]!} N{a}"
    | some ``Chazelle.Machine.Stmt.whileLtR, 3 => do
      let a ← listNode cs args[2]!; pure s!"whileLtR {← natArg args[0]!} {← natArg args[1]!} N{a}"
    | _, _ => throwError m!"not a statement: {w}"
  let sz := (cs.get? e).map (·.1) |>.getD 0
  let i := (← get).lines.size
  modify fun s => { s with ids := s.ids.insert e i, lines := s.lines.push s!"N{i} = {body}   [size {sz}]{label}" }
  return i

/-- Write the structured listing of `guard chazelleT chazelleStmt`. -/
elab "#write_program_listing " path:str : command => liftTermElabM do
  let root := mkApp2 (mkConst ``guard) (mkConst ``chazelleT) (mkConst ``chazelleStmt)
  let ((total, _), cs) ← (genCodeSize root).run {}
  let (r, st) ← (listNode cs root).run {}
  let header := #[
    "# Structured listing of Chazelle.Hardening.Program.chazelleProgram",
    "#   chazelleProgram = Stmt.compile (guard chazelleT chazelleStmt) 0 ++ [Instr.halt]",
    s!"#   {st.lines.size} distinct statement nodes; codeSize of the root = {total};",
    s!"#   program length = {total + 1} (the root's code, then halt at address {total}).",
    "# Generated by Checks/ProgramListing.lean from the term itself; see its header for the format.",
    s!"ROOT = N{r}"]
  IO.FS.writeFile path.getString ("\n".intercalate (header ++ st.lines).toList ++ "\n")
  logInfo m!"wrote {st.lines.size} nodes; program length {total + 1}"

#write_program_listing "docs/hardening/program-listing.txt"

#code_size chazelleStmt
#code_size guard chazelleT chazelleStmt

end Chazelle.Hardening.Program.Listing
