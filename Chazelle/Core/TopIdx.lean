module

public import Chazelle.Core.SpecFacts

/-!
# WP-B0: the top index is the least index of a topmost vertex

`Chain.topIdx` is defined with `Nat.find` (review finding F7), so `TopIdxSpec` holds.
-/

namespace Chazelle.Core

public section

/-- **WP-B0.** `Chain.topIdx` is the least index of a topmost vertex. -/
theorem topIdxSpec : TopIdxSpec := fun C _ hj htop => C.topIdx_min hj htop

end

end Chazelle.Core
