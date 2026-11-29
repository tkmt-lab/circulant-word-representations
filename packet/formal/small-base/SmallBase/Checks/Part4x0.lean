import SmallBase.Rows

namespace SmallBase
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem part4x0 : (List.range 4).all (cell 4 0) = true := by
  decide +kernel
end SmallBase
