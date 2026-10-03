module

public import Chazelle.Spec
public meta import Lean.Elab.Tactic.Basic
public meta import Lean.Elab.Term

/-!
# Reading the witnesses of a constructive existence proof

The existence proof `Chazelle.Core.linearTimeTriangulation : LinearTimeTriangulation` is
constructive along its spine: every `∃` on the way from the stage specifications to the target
is introduced by an explicit anonymous constructor `⟨prog, C, K, proof⟩` (programs and constants
are explicit terms built from named stage definitions; `Classical.choose` is never used for
them).  Hence the kernel's head normal form of the proof term is
`Exists.intro prog (Exists.intro C (Exists.intro K h))`.

This file provides two elaborators that *read* that normal form by a lazy head reduction
(below; it unfolds theorem bodies, so the modules whose theorem bodies lie on the spine must be
imported with `import all`):

* the term elaborator `exists_witness% thm i` elaborates to the `i`-th witness (`i = 0, 1, …`)
  of the nested existential proved by the theorem `thm`;
* the tactic `exists_body thm k` closes the goal with the proof component left after peeling
  `k` existentials off `thm`.

Both only *build* terms: the definitions and theorems that use them are type-checked by the
kernel as usual when they are added to the environment (and by every external checker on
replay), exactly like any other proof term.  No `ofReduceBool`, no native evaluation, no trust
in the elaborator is involved.
-/

public meta section

namespace Chazelle.Hardening.Program

open Lean Elab Meta Term Tactic

/-! ## Lazy head reduction

The kernel's own head normaliser (`Lean.Kernel.whnf`) would do: its normal form
`Exists.intro w h` is correct, but in `h` the witnesses have been *substituted* into the bodies
of the spine theorems, which were originally checked with the witnesses as free variables.
Re-checking such a body with closed, astronomically large natural-number constants in place of
the variables makes the kernel try to evaluate them (its `Nat` literal extension only fires on
terms without free variables).  We therefore reduce *lazily*:

* a β-redex `(fun x => b) a` met on the way is not contracted when `x` is value-level (a
  program, a constant, a proof): `x` becomes a free variable whose value `a` is remembered, and
  the reduction proceeds in `b`; a type-level `x` (a type, a predicate, a motive) is
  instantiated at once;
* a free variable met as the major premise of an elimination is replaced by its value;
  eliminations (`Exists`, `And`, `Iff`, …) are reduced by applying the minor premise to the
  constructor fields, projections by taking the field;
* at the end, the proof found is closed by **one** β-redex `(fun xs => p) vs` over the free
  variables `xs` it mentions (and those their types mention), with their values `vs` (closed
  the same way, recursively).  The kernel then checks `p` with `xs` free — exactly as in the
  original proof — and the arguments `vs` against the binder types, which only requires their
  types to agree.  Data values (the witnesses) are instead fully instantiated. -/

/-- State of the lazy reducer. -/
structure LazySt where
  /-- The local context of the opened binders. -/
  lctx : LocalContext := {}
  /-- Values of opened binders. -/
  vals : Std.HashMap FVarId Expr := {}
  /-- Opened binders that are proofs. -/
  proofs : Std.HashSet FVarId := {}
  /-- Creation order of opened binders. -/
  idx : Std.HashMap FVarId Nat := {}
  /-- Memo of closed values. -/
  closed : Std.HashMap FVarId Expr := {}
  /-- Stop when this constant is met at the head (see `lazyFindArgs`). -/
  stopAt : Option Name := none
  /-- The arguments of the application of `stopAt` found. -/
  found : Option (Array Expr) := none

/-- The lazy reducer monad. -/
abbrev LazyM := StateRefT LazySt MetaM

/-- Run a `MetaM` computation in the local context of the opened binders. -/
def inLCtx {α : Type} (x : MetaM α) : LazyM α := do
  let lctx := (← get).lctx
  withLCtx lctx {} x

/-- Is a binder of type `t` type-level (a type, a predicate, a motive: `t` is a sort or a
function type into a sort)? -/
def isTypeLevelType (t : Expr) : LazyM Bool :=
  inLCtx <| forallTelescope t fun _ b => return b.isSort

mutual

/-- Lazily reduce a proof `e` to a constructor application; returns the constructor and its
arguments (which may mention opened binders). -/
partial def lazyCtor (e : Expr) : LazyM (Name × Array Expr) := do
  let e := e.consumeMData
  let f := e.getAppFn.consumeMData
  let args := e.getAppArgs
  match f with
  | .lam .. =>
    if args.isEmpty then throwError m!"lazy reduction reached a λ-abstraction, not a constructor"
    openApply f args.toList
  | .letE n t v b _ => openApply (.lam n t b .default) (v :: args.toList)
  | .fvar fid =>
    match (← get).vals.get? fid with
    | some v => lazyCtor (mkAppN v args)
    | none => throwError m!"lazy reduction is stuck at a free variable"
  | .proj S i m =>
    let (_, margs) ← lazyCtor m
    let some (.inductInfo ii) := (← getEnv).find? S | throwError m!"{S} is not an inductive type"
    lazyCtor (mkAppN margs[ii.numParams + i]! args)
  | .const n ls =>
    if (← get).stopAt == some n then
      modify fun s => { s with found := some args }
      throwError m!"lazy reduction reached {n}"
    match (← getEnv).find? n with
    | some (.ctorInfo _) => return (n, args)
    | some (.thmInfo v) => lazyCtor (mkAppN (v.value.instantiateLevelParams v.levelParams ls) args)
    | some (.defnInfo v) => lazyCtor (mkAppN (v.value.instantiateLevelParams v.levelParams ls) args)
    | some (.recInfo r) =>
      let majorIdx := r.numParams + r.numMotives + r.numMinors + r.numIndices
      unless majorIdx < args.size do throwError m!"under-applied recursor {n}"
      let post := args.extract (majorIdx + 1) args.size
      if r.k then
        lazyCtor (mkAppN args[r.numParams + r.numMotives]! post)
      else
        let (cn, margs) ← lazyCtor args[majorIdx]!
        let some ruleIdx := r.rules.findIdx? (·.ctor == cn)
          | throwError m!"recursor {n}: no rule for {cn}"
        let rule := r.rules[ruleIdx]!
        let fields := margs.extract (margs.size - rule.nfields) margs.size
        let minor := args[r.numParams + r.numMotives + ruleIdx]!
        lazyCtor (mkAppN (mkAppN minor fields) post)
    | some _ => throwError m!"lazy reduction is stuck at {n}: its body is not loaded"
    | none => throwError m!"unknown constant {n}"
  | _ => throwError m!"lazy reduction is stuck at {f}"

/-- Open the binders of the λ `f` for the arguments `args` and reduce the body. -/
partial def openApply (f : Expr) (args : List Expr) : LazyM (Name × Array Expr) := do
  match f.consumeMData, args with
  | .lam n t b bi, a :: rest =>
    if ← isTypeLevelType t then
      openApply (b.instantiate1 a) rest
    else
      let fid ← mkFreshFVarId
      let isPf ← inLCtx (isProp t)
      modify fun s => { s with
        lctx := s.lctx.mkLocalDecl fid n t bi
        vals := s.vals.insert fid a
        proofs := if isPf then s.proofs.insert fid else s.proofs
        idx := s.idx.insert fid s.idx.size }
      openApply (b.instantiate1 (.fvar fid)) rest
  | f', _ => lazyCtor (mkAppN f' args.toArray)

end

/-- The opened binders occurring in `e`. -/
def openedIn (e : Expr) : LazyM (Array FVarId) := do
  let st ← get
  return ((Lean.collectFVars {} e).fvarIds).filter st.vals.contains

mutual

/-- Instantiate every opened binder in a data term by its (resolved) value. -/
partial def resolveData (e : Expr) : LazyM Expr := do
  let fs ← openedIn e
  if fs.isEmpty then return e
  let vs ← fs.mapM fun fid => do closeValue fid
  return e.replaceFVars (fs.map Expr.fvar) vs

/-- The closed value of an opened binder (memoised). -/
partial def closeValue (fid : FVarId) : LazyM Expr := do
  if let some v := (← get).closed.get? fid then return v
  let v := (← get).vals.get! fid
  let v ← if (← get).proofs.contains fid then closeProof v else resolveData v
  modify fun s => { s with closed := s.closed.insert fid v }
  return v

/-- Close a proof term over the opened binders it mentions by one β-redex. -/
partial def closeProof (p : Expr) : LazyM Expr := do
  -- the binders occurring in `p` and, transitively, in their types
  let mut todo ← openedIn p
  let mut set : Std.HashSet FVarId := {}
  while !todo.isEmpty do
    let fid := todo.back!
    todo := todo.pop
    if set.contains fid then continue
    set := set.insert fid
    let some decl := (← get).lctx.find? fid | throwError "unknown opened binder"
    todo := todo ++ (← openedIn decl.type)
  if set.isEmpty then return p
  let st ← get
  let xs := (set.toArray.qsort fun a b => st.idx.get! a < st.idx.get! b)
  -- data binders that occur only in data positions are bound too: their values are closed
  let vs ← xs.mapM closeValue
  let lam ← inLCtx (mkLambdaFVars (xs.map Expr.fvar) p)
  return mkAppN lam vs

end

/-- Peel `k` existentials off the proof `e` lazily: the closed witnesses and the closed
remaining proof. -/
partial def lazyPeelN (e : Expr) (k : Nat) : LazyM (Array Expr × Expr) := do
  let rec go (e : Expr) : Nat → LazyM (Array Expr × Expr)
    | 0 => return (#[], e)
    | k + 1 => do
      let (c, args) ← lazyCtor e
      unless c == ``Exists.intro && args.size == 4 do
        throwError m!"expected `Exists.intro`, reached {c} with {args.size} arguments"
      let (ws, h) ← go args[3]! k
      return (#[args[2]!] ++ ws, h)
  let (ws, h) ← go e k
  let ws ← ws.mapM resolveData
  let h ← closeProof h
  return (ws, h)

/-- Lazily reduce the proof `e` until an application of the constant `target` is at the head;
return its arguments, closed (proofs by `closeProof`, data by `resolveData`). -/
def lazyFindArgs (e : Expr) (target : Name) : LazyM (Array Expr) := do
  modify fun s => { s with stopAt := some target }
  try
    let _ ← lazyCtor e
    throwError m!"lazy reduction did not reach {target}"
  catch ex =>
    let some args := (← get).found | throw ex
    modify fun s => { s with stopAt := none, found := none }
    args.mapM fun a => do
      if ← inLCtx (isProof a) then closeProof a else resolveData a

/-- The proof term of a theorem given by name. -/
def theoremProof (n : Name) : CoreM Expr := do
  let some ci := (← getEnv).find? n | throwError m!"unknown constant {n}"
  unless ci.isTheorem do throwError m!"{n} is not a theorem (or its proof is not loaded)"
  return mkConst n

/-- `exists_witness% thm i`: the `i`-th witness of the nested existential proved by `thm`. -/
syntax (name := existsWitness) "exists_witness% " ident num : term

@[term_elab existsWitness] def elabExistsWitness : TermElab := fun stx _ => do
  let n ← realizeGlobalConstNoOverloadWithInfo stx[1]
  let i := stx[2].isNatLit?.getD 0
  let e ← theoremProof n
  let (ws, _) ← (lazyPeelN e (i + 1)).run' {}
  return ws[i]!

/-- `exists_body thm k`: close the goal with the proof left after peeling `k` existentials off
`thm` (the kernel checks it against the goal when the declaration is added). -/
syntax (name := existsBody) "exists_body " ident num : tactic

@[tactic existsBody] def evalExistsBody : Tactic := fun stx => do
  let n ← realizeGlobalConstNoOverloadWithInfo stx[1]
  let k := stx[2].isNatLit?.getD 0
  let e ← theoremProof n
  let (_, h) ← (lazyPeelN e k).run' {}
  let h ← instantiateMVars h
  if h.hasFVar || h.hasMVar then throwError "the extracted proof is not closed"
  let g ← getMainGoal
  g.assign h
  replaceMainGoal []

end Chazelle.Hardening.Program

end
