module

public import Chazelle.Core.DownPhaseDrvBRegC
public import Chazelle.Core.DownPhaseDrvBLoopMain
public import Chazelle.Core.DownPhaseDrvBTopMain
public import Chazelle.Core.DownPhaseDrvBExpD
public import Chazelle.Core.DownPhaseDrvHMain

/-!
# Down-phase base (D9): the base case

**`DrvB.baseSpec : DrvR.BaseSpec X cnt n₀`**: the top level (`baseSpec_of_regLoop`: prealloc,
splice, `dropAug`, `buildNFSorted`, cost), the region loop (`regLoopSpec_of`), one region
(`regStepSpec_of`: host RAM `DrvH.hostRamSpec`, expansion `expSpec`, the points).
-/

namespace Chazelle.Core

namespace DrvB

@[expose] public section

/-- **The region loop of the base case.** -/
theorem regLoopSpec : RegLoopSpec := by
  obtain ⟨s, κ, h⟩ := regStepSpec_of DrvH.hostRamSpec expSpec
  exact regLoopSpec_of h

/-- **D9: the base case of the down phase.** -/
theorem baseSpec {X : MemCtx} {cnt : ℕ → ℕ} {n₀ : ℕ} : DrvR.BaseSpec X cnt n₀ :=
  baseSpec_of_regLoop regLoopSpec

end

end DrvB

end Chazelle.Core
