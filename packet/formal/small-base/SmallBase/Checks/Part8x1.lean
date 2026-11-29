import SmallBase.Rows

namespace SmallBase
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem part8x1 : (List.range 8).all (cell 8 1) = true := by
  decide +kernel
end SmallBase
