module

public import Chazelle.Refinement.HookLoop
public meta import Lean.Elab.Tactic.Basic
public meta import Lean.Elab.Command

/-!
# Refinement, part 4: the DAG tactics `no_hook` and `fill_dag`

Modelled on `stmt_ok` (`Chazelle/Hardening/Program/StmtOKGen.lean`).  Both walk a closed
statement as a DAG: each distinct subterm is unfolded to a `Stmt` constructor by `whnf`, and the
proof is shared between equal subterms.  The proof term has the size of the DAG, never of the
compiled program, and the kernel checks each node once.

* `no_hook` proves `NoHook s`: every instruction `i` of `s` satisfies `isHook i = false`
  (closed by `Eq.refl false`, checked by the kernel on two numerals).
* `fill_dag` proves `T.fill h = F` for a template `T`: it walks `T` and `F` in parallel.  Where
  they are syntactically equal it uses `NoHook.fill_eq` (with a `no_hook` proof); where `T` is the
  marker, `F` must be `h`; where `F` is literally `T.fill h` (a statement parameter of a generic
  driver) it uses `rfl`; otherwise both are unfolded to the same constructor and the walk
  recurses (`fill_seq_eq`, …).  So it checks that the template has a marker exactly where the
  program has `h`.
-/

public meta section

namespace Chazelle.Refinement

open Lean Meta Elab Tactic

/-- Evaluate a closed Boolean term with the kernel; `some b` if it reduces to a literal. -/
def hookKernelBool (e : Expr) : MetaM (Option Bool) := do
  match Kernel.whnf (← getEnv) {} e with
  | .ok r =>
    if r.isConstOf ``Bool.true then return some true
    else if r.isConstOf ``Bool.false then return some false
    else return none
  | .error _ => return none

/-- `Eq.refl false : false = false`. -/
def reflFalse : Expr :=
  mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.false)

/-- `Eq.refl true : true = true`. -/
def reflTrue : Expr :=
  mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true)

/-- Build a proof of `NoHook e` (memoised on `e`). -/
partial def genNoHook (e : Expr) : StateRefT (Std.HashMap Expr Expr) MetaM Expr := do
  if let some p := (← get).get? e then return p
  let w ← whnf e
  let args := w.getAppArgs
  let p ← match w.getAppFn.constName?, args.size with
    | some ``Chazelle.Machine.Stmt.skip, 0 => pure (mkConst ``NoHook.skip)
    | some ``Chazelle.Machine.Stmt.instr, 1 => do
      let c := mkApp (mkConst ``isHook) args[0]!
      unless (← hookKernelBool c) == some false do
        throwError m!"no_hook: the instruction is (or may be) the marker: {args[0]!}"
      pure (mkApp2 (mkConst ``NoHook.instr) args[0]! reflFalse)
    | some ``Chazelle.Machine.Stmt.seq, 2 => do
      let p₁ ← genNoHook args[0]!
      let p₂ ← genNoHook args[1]!
      pure (mkAppN (mkConst ``NoHook.seq) #[args[0]!, args[1]!, p₁, p₂])
    | some ``Chazelle.Machine.Stmt.ifLtN, 4 => do
      let p₁ ← genNoHook args[2]!
      let p₂ ← genNoHook args[3]!
      pure (mkAppN (mkConst ``NoHook.ifLtN) #[args[0]!, args[1]!, args[2]!, args[3]!, p₁, p₂])
    | some ``Chazelle.Machine.Stmt.ifLtR, 4 => do
      let p₁ ← genNoHook args[2]!
      let p₂ ← genNoHook args[3]!
      pure (mkAppN (mkConst ``NoHook.ifLtR) #[args[0]!, args[1]!, args[2]!, args[3]!, p₁, p₂])
    | some ``Chazelle.Machine.Stmt.whileLtN, 3 => do
      let p ← genNoHook args[2]!
      pure (mkAppN (mkConst ``NoHook.whileLtN) #[args[0]!, args[1]!, args[2]!, p])
    | some ``Chazelle.Machine.Stmt.whileLtR, 3 => do
      let p ← genNoHook args[2]!
      pure (mkAppN (mkConst ``NoHook.whileLtR) #[args[0]!, args[1]!, args[2]!, p])
    | _, _ => throwError m!"no_hook: not a statement constructor: {w}"
  modify (·.insert e p)
  return p

/-- The state of `fill_dag`: the `NoHook` proofs and the fill proofs, both memoised. -/
structure FillSt where
  /-- `NoHook` proofs. -/
  nh : Std.HashMap Expr Expr := {}
  /-- Fill proofs, keyed by the pair (template, filled). -/
  fl : Std.HashMap (Expr × Expr) Expr := {}

/-- The closed case of `fill_dag`: `NoHook T`, so `T.fill h = T`. -/
def fillClosed (h T : Expr) : StateRefT FillSt MetaM Expr := do
  let st ← get
  let (pn, nh) ← (genNoHook T).run st.nh
  set { st with nh := nh }
  return mkAppN (mkConst ``NoHook.fill_eq) #[T, pn, h]

/-- Two test registers must agree. -/
def fillSameNum (x y : Expr) : MetaM Unit := do
  unless x == y || (← isDefEq x y) do
    throwError m!"fill_dag: different test registers {x} and {y}"

mutual

/-- Build a proof of `T.fill h = F` (see the module docstring), memoised on `(T, F)`. -/
partial def genFill (h : Expr) (T F : Expr) : StateRefT FillSt MetaM Expr := do
  if let some p := (← get).fl.get? (T, F) then return p
  let p ← genFillCore h T F
  modify fun s => { s with fl := s.fl.insert (T, F) p }
  return p

/-- One node of `genFill`. -/
partial def genFillCore (h : Expr) (T F : Expr) : StateRefT FillSt MetaM Expr := do
  if T == F then return ← fillClosed h T
  -- a parameter of a generic driver: `F = T.fill h`
  if F == mkApp2 (mkConst ``Chazelle.Machine.Stmt.fill) T h then
    return mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Chazelle.Machine.Stmt) F
  let Tw ← whnf T
  let Ta := Tw.getAppArgs
  -- the marker
  if Tw.isAppOfArity ``Chazelle.Machine.Stmt.instr 1 then
    if (← hookKernelBool (mkApp (mkConst ``isHook) Ta[0]!)) == some true then
      unless F == h || (← isDefEq F h) do
        throwError m!"fill_dag: a marker where the program has{indentExpr F}"
      return mkAppN (mkConst ``fill_instr_hook) #[Ta[0]!, reflTrue, h]
  let Fw ← whnf F
  if Tw == Fw then return ← fillClosed h Tw
  let Fa := Fw.getAppArgs
  match Tw.getAppFn.constName?, Fw.getAppFn.constName?, Ta.size with
  | some ``Chazelle.Machine.Stmt.seq, some ``Chazelle.Machine.Stmt.seq, 2 => do
    let p₁ ← genFill h Ta[0]! Fa[0]!
    let p₂ ← genFill h Ta[1]! Fa[1]!
    return mkAppN (mkConst ``fill_seq_eq) #[h, Ta[0]!, Ta[1]!, Fa[0]!, Fa[1]!, p₁, p₂]
  | some ``Chazelle.Machine.Stmt.ifLtN, some ``Chazelle.Machine.Stmt.ifLtN, 4 => do
    fillSameNum Ta[0]! Fa[0]!; fillSameNum Ta[1]! Fa[1]!
    let p₁ ← genFill h Ta[2]! Fa[2]!
    let p₂ ← genFill h Ta[3]! Fa[3]!
    return mkAppN (mkConst ``fill_ifLtN_eq)
      #[h, Ta[0]!, Ta[1]!, Ta[2]!, Ta[3]!, Fa[2]!, Fa[3]!, p₁, p₂]
  | some ``Chazelle.Machine.Stmt.ifLtR, some ``Chazelle.Machine.Stmt.ifLtR, 4 => do
    fillSameNum Ta[0]! Fa[0]!; fillSameNum Ta[1]! Fa[1]!
    let p₁ ← genFill h Ta[2]! Fa[2]!
    let p₂ ← genFill h Ta[3]! Fa[3]!
    return mkAppN (mkConst ``fill_ifLtR_eq)
      #[h, Ta[0]!, Ta[1]!, Ta[2]!, Ta[3]!, Fa[2]!, Fa[3]!, p₁, p₂]
  | some ``Chazelle.Machine.Stmt.whileLtN, some ``Chazelle.Machine.Stmt.whileLtN, 3 => do
    fillSameNum Ta[0]! Fa[0]!; fillSameNum Ta[1]! Fa[1]!
    let p ← genFill h Ta[2]! Fa[2]!
    return mkAppN (mkConst ``fill_whileLtN_eq) #[h, Ta[0]!, Ta[1]!, Ta[2]!, Fa[2]!, p]
  | some ``Chazelle.Machine.Stmt.whileLtR, some ``Chazelle.Machine.Stmt.whileLtR, 3 => do
    fillSameNum Ta[0]! Fa[0]!; fillSameNum Ta[1]! Fa[1]!
    let p ← genFill h Ta[2]! Fa[2]!
    return mkAppN (mkConst ``fill_whileLtR_eq) #[h, Ta[0]!, Ta[1]!, Ta[2]!, Fa[2]!, p]
  | some ``Chazelle.Machine.Stmt.instr, some ``Chazelle.Machine.Stmt.instr, 1 => do
    unless ← isDefEq Ta[0]! Fa[0]! do
      throwError m!"fill_dag: different instructions{indentExpr Ta[0]!}\nand{indentExpr Fa[0]!}"
    fillClosed h Tw
  | _, _, _ => throwError m!"fill_dag: the template{indentExpr Tw}\ndoes not match{indentExpr Fw}"

end

/-- `no_hook`: prove a goal `NoHook s` for a closed statement `s` (a DAG-shaped proof). -/
elab "no_hook" : tactic => do
  let g ← getMainGoal
  let ty ← instantiateMVars (← g.getType)
  unless ty.isAppOfArity ``NoHook 1 do throwError "no_hook: goal is not `NoHook s`"
  let (p, m) ← (genNoHook ty.appArg!).run {}
  trace[debug] "no_hook: {m.size} distinct nodes"
  g.assign p
  replaceMainGoal []

/-- `fill_dag`: prove a goal `Stmt.fill T h = F` for a template `T` (see the module
docstring). -/
elab "fill_dag" : tactic => do
  let g ← getMainGoal
  let ty ← instantiateMVars (← g.getType)
  let some (_, lhs, rhs) := ty.eq? | throwError "fill_dag: goal is not an equation"
  unless lhs.isAppOfArity ``Chazelle.Machine.Stmt.fill 2 do
    throwError "fill_dag: goal is not `Stmt.fill T h = F`"
  let T := lhs.appFn!.appArg!
  let h := lhs.appArg!
  let (p, st) ← (genFill h T rhs).run {}
  trace[debug] "fill_dag: {st.fl.size} fill nodes, {st.nh.size} closed nodes"
  g.assign p
  replaceMainGoal []

end Chazelle.Refinement

end
