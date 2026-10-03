module

import all Chazelle.Spec

/-!
# `Challenge.lean` and `Chazelle/Spec.lean` declare the same constants

`Chazelle/Spec.lean` is the authoritative specification; `Challenge.lean` is a generated,
self-contained copy (Palomar requires the Challenge to import nothing but Lean core and
Mathlib) that adds the sorried target theorem.  This module checks, independently of the
generator `scripts/gen_challenge.py` and of `lake comparator`, that the two elaborate to the
same kernel declarations.

No Lean file can import both modules (they declare the same names), so a kernel-checked
*proposition* "`Challenge`'s `LinearTimeTriangulation` is `Spec`'s" cannot be stated.  Instead
the check below loads `Chazelle.Spec` and `Challenge` (each with `import all`, private
level, i.e. with every body) into two separate `Environment`s and compares kernel declarations with
`ConstantInfo` equality (`==`: same kind, name, universe parameters, type and value, up to
α-equivalence; this is exactly the criterion of `lake comparator`,
`Lake/Check/Compare.lean`).  It fails (the file does not elaborate) unless:

1. every constant declared in `Chazelle.Spec` (including auxiliary ones: recursors,
   constructors, projections, `match_n`, equation lemmas present in the environment) is
   declared in `Challenge` with an equal `ConstantInfo` and the same docstring;
2. every constant declared in `Challenge` other than `Chazelle.linear_time_triangulation` is
   declared in `Chazelle.Spec`;
3. `Challenge`'s `Chazelle.linear_time_triangulation` is a theorem whose type is exactly the
   constant `Chazelle.LinearTimeTriangulation`;
4. every constant in the transitive closure of `Chazelle.LinearTimeTriangulation` (types, values
   including proofs, constructors, recursor rules: `Lake.Check.runForUsedConsts`), Mathlib's
   included, has equal `ConstantInfo` in both environments.

Run it with `lake build Challenge && lake env lean Checks/SpecIdentity.lean` (it reads
`Challenge`'s `.olean` files, so `Challenge` must be built first; `scripts/validate.sh` does
this).  It is not imported by `Checks.lean`.
-/

open Lean Elab Command in
run_cmd do
  -- Both environments are loaded the same way (all data, private level), so that Mathlib
  -- constants are seen with their full bodies on both sides.
  let env ← (importModules #[{ module := `Chazelle.Spec, importAll := true }] {} : IO Environment)
  let modOf (e : Environment) (n : Name) : Option Name :=
    (e.getModuleIdxFor? n).map fun i => e.header.moduleNames[i.toNat]!
  let chEnv ← (importModules #[{ module := `Challenge, importAll := true }] {} : IO Environment)
  let mut errs : Array String := #[]
  -- (1) Spec → Challenge, with docstrings
  let mut specN : Nat := 0
  for (n, ci) in env.constants.map₁.toList do
    if modOf env n == some `Chazelle.Spec then
      specN := specN + 1
      match chEnv.find? n with
      | none => errs := errs.push s!"declared in Chazelle.Spec but not in Challenge: {n}"
      | some ci' =>
        if modOf chEnv n != some `Challenge then
          errs := errs.push s!"not declared by Challenge: {n}"
        if ci != ci' then errs := errs.push s!"ConstantInfo differs: {n}"
        if (← findDocString? env n) != (← findDocString? chEnv n) then
          errs := errs.push s!"docstring differs: {n}"
  -- (2) Challenge → Spec
  let mut chN : Nat := 0
  for (n, _) in chEnv.constants.map₁.toList do
    if modOf chEnv n == some `Challenge then
      chN := chN + 1
      if n != `Chazelle.linear_time_triangulation && modOf env n != some `Chazelle.Spec then
        errs := errs.push s!"declared in Challenge but not in Chazelle.Spec: {n}"
  -- (3) the target theorem of the Challenge
  match chEnv.find? `Chazelle.linear_time_triangulation with
  | some (.thmInfo t) =>
    unless t.type == mkConst `Chazelle.LinearTimeTriangulation && t.levelParams.isEmpty do
      errs := errs.push "Challenge's linear_time_triangulation has an unexpected type"
  | _ => errs := errs.push "Challenge's linear_time_triangulation is missing or not a theorem"
  -- (4) closure of the target proposition, comparator-style
  let mut work : Array Name := #[`Chazelle.LinearTimeTriangulation]
  let mut seen : NameSet := {}
  while h : 0 < work.size do
    let n := work[work.size - 1]
    work := work.pop
    if seen.contains n then continue
    seen := seen.insert n
    match env.find? n, chEnv.find? n with
    | some ci, some ci' =>
      if ci != ci' then errs := errs.push s!"closure: ConstantInfo differs: {n}"
      let mut used : Array Name := ci.type.getUsedConstants
      if let some v := ci.value? (allowOpaque := true) then used := used ++ v.getUsedConstants
      match ci with
      | .inductInfo i => used := used ++ i.ctors.toArray ++ i.all.toArray
      | .ctorInfo i => used := used.push i.induct
      | .recInfo i =>
        for r in i.rules do
          used := (used.push r.ctor) ++ r.rhs.getUsedConstants
      | _ => pure ()
      for m in used do
        unless seen.contains m do work := work.push m
    | _, _ => errs := errs.push s!"closure: constant missing on one side: {n}"
  unless errs.isEmpty do
    throwError m!"Spec/Challenge identity check FAILED ({errs.size} problems):\n{"\n".intercalate errs.toList}"
  logInfo m!"Spec/Challenge identity check PASSED: {specN} constants of Chazelle.Spec, \
    {chN} of Challenge (the extra one is the sorried target), closure of \
    Chazelle.LinearTimeTriangulation: {seen.size} constants, all equal"
