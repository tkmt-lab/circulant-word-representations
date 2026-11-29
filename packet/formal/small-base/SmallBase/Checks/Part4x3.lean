import SmallBase.Rows

namespace SmallBase
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem part4x3 : (List.range 4).all (cell 4 3) = true := by
  decide +kernel
end SmallBase
