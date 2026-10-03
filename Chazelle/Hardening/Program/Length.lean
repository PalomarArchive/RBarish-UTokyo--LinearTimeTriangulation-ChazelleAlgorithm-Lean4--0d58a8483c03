module

public import Chazelle.Hardening.Program.Defs
public meta import Chazelle.Hardening.Program.StmtOKGen

/-!
# The exact length of the named program

`chazelleProgram` has **5 379 788 170** instructions.  The unguarded program
`chazelleProgramUnguarded` has **4 161 197 326**.  Both are compilations of statements whose DAGs
have about 27 000 distinct nodes (`Checks/ProgramListing.lean`).  The code sizes are proved by
`code_size`, a proof term shaped like the DAG (`Chazelle/Hardening/Program/StmtOKGen.lean`).
The kernel checks one `Stmt.codeSize` equation per node; the flat program is never built.
-/

namespace Chazelle.Hardening.Program

open Chazelle Chazelle.Machine

/-- The code size of the guarded structured program. -/
public theorem codeSize_guard_chazelleStmt :
    Stmt.codeSize (guard chazelleT chazelleStmt) = 5379788169 := by
  code_size

/-- The code size of the structured program. -/
public theorem codeSize_chazelleStmt : Stmt.codeSize chazelleStmt = 4161197325 := by
  code_size

/-- **The length of the named program.** -/
public theorem chazelleProgram_length : chazelleProgram.length = 5379788170 := by
  rw [chazelleProgram_eq, List.length_append, Stmt.length_compile, codeSize_guard_chazelleStmt]
  rfl

/-- The length of the unguarded program. -/
public theorem chazelleProgramUnguarded_length : chazelleProgramUnguarded.length = 4161197326 := by
  rw [chazelleProgramUnguarded_eq, List.length_append, Stmt.length_compile, codeSize_chazelleStmt]
  rfl

end Chazelle.Hardening.Program
