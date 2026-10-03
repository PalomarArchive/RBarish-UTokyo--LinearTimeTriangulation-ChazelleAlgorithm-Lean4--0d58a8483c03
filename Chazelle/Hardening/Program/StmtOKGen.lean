module

public import Chazelle.Hardening.Program.Guard
public meta import Lean.Elab.Tactic.Basic
public meta import Lean.Elab.Command

/-!
# Proving `StmtOK t s` for a closed structured program

The tactic `stmt_ok` proves a goal `StmtOK t s`, where `t` is a numeral and `s` is a closed
statement (`Chazelle/Hardening/Program/Guard.lean`).  It walks the statement as a DAG:

* each distinct subterm is unfolded to a `Stmt` constructor by `whnf`;
* the corresponding `StmtOK` constructor is applied, the proof being shared for equal
  subterms;
* the instruction conditions `instrOK t i = true` and the test conditions `(a != t) = true` are
  closed by `Eq.refl true`, and are checked by the kernel by evaluation of these small Boolean
  expressions.

The compiled program can be enormous (billions of instructions) while the statement DAG is
small (`Checks/ProgramListing.lean`).  The proof term has the size of the DAG.  The kernel
checks every node once, and no term of the size of the compiled program is ever built.
-/

public meta section

namespace Chazelle.Hardening.Program

open Lean Meta Elab Tactic

/-- Evaluate a closed Boolean term with the kernel; `true` iff it reduces to `Bool.true`. -/
def kernelIsTrue (e : Expr) : MetaM Bool := do
  match Kernel.whnf (← getEnv) {} e with
  | .ok r => return r.isConstOf ``Bool.true
  | .error _ => return false

/-- Build a proof of `StmtOK t e` (memoised on `e`). -/
partial def genStmtOK (t : Expr) (e : Expr) : StateRefT (Std.HashMap Expr Expr) MetaM Expr := do
  if let some p := (← get).get? e then return p
  let w ← whnf e
  let args := w.getAppArgs
  let refl := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true)
  let bneT (a : Expr) : MetaM Expr := do
    let c ← mkAppM ``bne #[a, t]
    unless ← kernelIsTrue c do throwError m!"stmt_ok: a test register equals {t}: {a}"
    return refl
  let p ← match w.getAppFn.constName?, args.size with
    | some ``Chazelle.Machine.Stmt.skip, 0 => pure (mkApp (mkConst ``StmtOK.skip) t)
    | some ``Chazelle.Machine.Stmt.instr, 1 => do
      let c := mkApp2 (mkConst ``instrOK) t args[0]!
      unless ← kernelIsTrue c do
        throwError m!"stmt_ok: instruction not straight-line or using register {t}: {args[0]!}"
      pure (mkApp3 (mkConst ``StmtOK.instr) t args[0]! refl)
    | some ``Chazelle.Machine.Stmt.seq, 2 => do
      let p₁ ← genStmtOK t args[0]!
      let p₂ ← genStmtOK t args[1]!
      pure (mkAppN (mkConst ``StmtOK.seq) #[t, args[0]!, args[1]!, p₁, p₂])
    | some ``Chazelle.Machine.Stmt.ifLtN, 4 => do
      let ha ← bneT args[0]!
      let hb ← bneT args[1]!
      let p₁ ← genStmtOK t args[2]!
      let p₂ ← genStmtOK t args[3]!
      pure (mkAppN (mkConst ``StmtOK.ifLtN) #[t, args[0]!, args[1]!, args[2]!, args[3]!, ha, hb, p₁, p₂])
    | some ``Chazelle.Machine.Stmt.ifLtR, 4 => do
      let p₁ ← genStmtOK t args[2]!
      let p₂ ← genStmtOK t args[3]!
      pure (mkAppN (mkConst ``StmtOK.ifLtR) #[t, args[0]!, args[1]!, args[2]!, args[3]!, p₁, p₂])
    | some ``Chazelle.Machine.Stmt.whileLtN, 3 => do
      let ha ← bneT args[0]!
      let hb ← bneT args[1]!
      let p ← genStmtOK t args[2]!
      pure (mkAppN (mkConst ``StmtOK.whileLtN) #[t, args[0]!, args[1]!, args[2]!, ha, hb, p])
    | some ``Chazelle.Machine.Stmt.whileLtR, 3 => do
      let p ← genStmtOK t args[2]!
      pure (mkAppN (mkConst ``StmtOK.whileLtR) #[t, args[0]!, args[1]!, args[2]!, p])
    | _, _ => throwError m!"stmt_ok: not a statement constructor: {w}"
  modify (·.insert e p)
  return p

/-- Compute `codeSize e` and a proof of `Stmt.codeSize e = n` (memoised on `e`). -/
partial def genCodeSize (e : Expr) :
    StateRefT (Std.HashMap Expr (Nat × Expr)) MetaM (Nat × Expr) := do
  if let some r := (← get).get? e then return r
  let w ← whnf e
  let args := w.getAppArgs
  let cs (x : Expr) := mkApp (mkConst ``Chazelle.Machine.Stmt.codeSize) x
  let nat := mkConst ``Nat
  let r ← match w.getAppFn.constName?, args.size with
    | some ``Chazelle.Machine.Stmt.skip, 0 =>
      pure (0, mkApp2 (mkConst ``Eq.refl [1]) nat (mkNatLit 0))
    | some ``Chazelle.Machine.Stmt.instr, 1 =>
      pure (1, mkApp (mkConst ``Chazelle.Machine.Stmt.codeSize_instr) args[0]!)
    | some ``Chazelle.Machine.Stmt.seq, 2 => do
      let (na, pa) ← genCodeSize args[0]!
      let (nb, pb) ← genCodeSize args[1]!
      let n := na + nb
      let h1 := mkApp2 (mkConst ``Chazelle.Machine.Stmt.codeSize_seq) args[0]! args[1]!
      let h2 := mkAppN (mkConst ``add_eq_lit) #[cs args[0]!, cs args[1]!, mkNatLit na, mkNatLit nb,
        mkNatLit n, pa, pb, mkApp2 (mkConst ``Eq.refl [1]) nat (mkNatLit n)]
      let mid ← mkAppM ``HAdd.hAdd #[cs args[0]!, cs args[1]!]
      pure (n, mkAppN (mkConst ``Eq.trans [1]) #[nat, cs e, mid, mkNatLit n, h1, h2])
    | some ``Chazelle.Machine.Stmt.ifLtN, 4 | some ``Chazelle.Machine.Stmt.ifLtR, 4 => do
      let (na, pa) ← genCodeSize args[2]!
      let (nb, pb) ← genCodeSize args[3]!
      let n := na + nb + 2
      let lem := if w.getAppFn.constName? == some ``Chazelle.Machine.Stmt.ifLtN then
        ``Chazelle.Machine.Stmt.codeSize_ifLtN else ``Chazelle.Machine.Stmt.codeSize_ifLtR
      let h1 := mkAppN (mkConst lem) #[args[0]!, args[1]!, args[2]!, args[3]!]
      let h2 := mkAppN (mkConst ``add2_eq_lit) #[cs args[2]!, cs args[3]!, mkNatLit na,
        mkNatLit nb, mkNatLit n, pa, pb, mkApp2 (mkConst ``Eq.refl [1]) nat (mkNatLit n)]
      let mid ← mkAppM ``HAdd.hAdd #[← mkAppM ``HAdd.hAdd #[cs args[2]!, cs args[3]!], mkNatLit 2]
      pure (n, mkAppN (mkConst ``Eq.trans [1]) #[nat, cs e, mid, mkNatLit n, h1, h2])
    | some ``Chazelle.Machine.Stmt.whileLtN, 3 | some ``Chazelle.Machine.Stmt.whileLtR, 3 => do
      let (na, pa) ← genCodeSize args[2]!
      let n := na + 3
      let lem := if w.getAppFn.constName? == some ``Chazelle.Machine.Stmt.whileLtN then
        ``Chazelle.Machine.Stmt.codeSize_whileLtN else ``Chazelle.Machine.Stmt.codeSize_whileLtR
      let h1 := mkAppN (mkConst lem) #[args[0]!, args[1]!, args[2]!]
      let h2 := mkAppN (mkConst ``add3_eq_lit) #[cs args[2]!, mkNatLit na, mkNatLit n, pa,
        mkApp2 (mkConst ``Eq.refl [1]) nat (mkNatLit n)]
      let mid ← mkAppM ``HAdd.hAdd #[cs args[2]!, mkNatLit 3]
      pure (n, mkAppN (mkConst ``Eq.trans [1]) #[nat, cs e, mid, mkNatLit n, h1, h2])
    | _, _ => throwError m!"code_size: not a statement constructor: {w}"
  modify (·.insert e r)
  return r

/-- `code_size`: prove a goal `Stmt.codeSize s = n` for a closed statement `s` and a numeral
`n`, by a proof shaped like the DAG of `s`. -/
elab "code_size" : tactic => do
  let g ← getMainGoal
  let ty ← instantiateMVars (← g.getType)
  let some (_, lhs, rhs) := ty.eq? | throwError "code_size: goal is not an equation"
  unless lhs.isAppOfArity ``Chazelle.Machine.Stmt.codeSize 1 do
    throwError "code_size: goal is not `Stmt.codeSize s = n`"
  let ((n, p), _) ← (genCodeSize lhs.appArg!).run {}
  let some m := rhs.nat? | throwError "code_size: right-hand side is not a numeral; codeSize = {n}"
  unless m == n do throwError "code_size: codeSize is {n}, not {m}"
  g.assign p
  replaceMainGoal []

/-- `#code_size s`: print `Stmt.codeSize s` (memoised count on the DAG of `s`). -/
elab "#code_size " t:term : command => Command.liftTermElabM do
  let e ← Term.elabTerm t (some (mkConst ``Chazelle.Machine.Stmt))
  let e ← instantiateMVars e
  let ((n, _), m) ← (genCodeSize e).run {}
  logInfo m!"codeSize = {n} ({m.size} distinct statement nodes)"

/-- `stmt_ok`: prove a goal `StmtOK t s` for a closed statement `s` (see the module docstring). -/
elab "stmt_ok" : tactic => do
  let g ← getMainGoal
  let ty ← instantiateMVars (← g.getType)
  unless ty.isAppOfArity ``StmtOK 2 do throwError "stmt_ok: goal is not `StmtOK t s`"
  let (p, m) ← (genStmtOK ty.appFn!.appArg! ty.appArg!).run {}
  trace[debug] "stmt_ok: {m.size} distinct nodes"
  g.assign p
  replaceMainGoal []

end Chazelle.Hardening.Program

end
