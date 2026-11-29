import SmallBase.Rows

namespace SmallBase
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem part16x11 : (List.range 16).all (cell 16 11) = true := by
  decide +kernel
end SmallBase
