import SmallBase.Rows

namespace SmallBase
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem part3x2 : (List.range 3).all (cell 3 2) = true := by
  decide +kernel
end SmallBase
