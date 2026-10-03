module

public import Chazelle.Core.SpecPhases
public import Chazelle.Core.ShearInv
public import Chazelle.Core.ShearGood
public import Chazelle.Final.Driver

/-!
# The current reduction of the target

With the shear obligations proved (`shearInvariance`, `goodShearExists`), the target
`LinearTimeTriangulation` follows from the phase-level specifications of the core
(`CorePhasesSpec`: setup, up phase, down phase, output) and the final stage (`FinalStageSpec`).
With the final stage proved (`Chazelle.Final.finalStage`), the target follows from
`CorePhasesSpec` alone (`linear_of_corePhases`).  This records exactly what remains to be proved.
-/

namespace Chazelle.Core

public section

/-- **Reduction of the main theorem**: the core phases and the final stage give the target. -/
theorem linear_of_phases (hph : CorePhasesSpec) (hfin : FinalStageSpec) :
    LinearTimeTriangulation :=
  linear_of_core (core_of_phases hph goodShearExists shearInvariance) hfin shearInvariance

/-- **Reduction of the main theorem to the core phases**: the final stage, the shear lemmas and
the assembly are proved, so the four phase specifications of the visibility-map stage give the
target. -/
theorem linear_of_corePhases (hph : CorePhasesSpec) : LinearTimeTriangulation :=
  linear_of_phases hph Chazelle.Final.finalStage

end

end Chazelle.Core
