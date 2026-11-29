import SmallBase.Rows

namespace SmallBase
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem part18x2 : (List.range 18).all (cell 18 2) = true := by
  decide +kernel
end SmallBase
