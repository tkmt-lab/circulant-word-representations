import SmallBase.Rows

namespace SmallBase
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem part16x1 : (List.range 16).all (cell 16 1) = true := by
  decide +kernel
end SmallBase
