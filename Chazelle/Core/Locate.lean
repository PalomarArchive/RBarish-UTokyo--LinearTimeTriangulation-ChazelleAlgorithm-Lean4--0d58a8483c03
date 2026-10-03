module

public import Chazelle.Core.NFLocateSpec
public import Chazelle.Core.Facts2

/-!
# WP-C: double identification, unconditionally

`NFLoc.locate_wf` needs the arc-cover fact `NFLoc.ArcCoverSpec`, proved as `arcCover` (WP-B).
-/

namespace Chazelle.Core

public section

/-- **WP-C: double identification** (`LocateSpec`), unconditionally. -/
theorem locate : LocateSpec := NFLoc.locate_wf arcCover

end

end Chazelle.Core
