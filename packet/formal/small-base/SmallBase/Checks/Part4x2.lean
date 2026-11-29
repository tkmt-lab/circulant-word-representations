import SmallBase.Rows

namespace SmallBase
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem part4x2 : (List.range 4).all (cell 4 2) = true := by
  decide +kernel
end SmallBase
