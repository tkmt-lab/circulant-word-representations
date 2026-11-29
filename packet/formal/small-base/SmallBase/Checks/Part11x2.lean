import SmallBase.Rows

namespace SmallBase
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem part11x2 : (List.range 11).all (cell 11 2) = true := by
  decide +kernel
end SmallBase
