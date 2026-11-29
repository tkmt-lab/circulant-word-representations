import SmallBase.Rows

namespace SmallBase
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem part8x2 : (List.range 8).all (cell 8 2) = true := by
  decide +kernel
end SmallBase
