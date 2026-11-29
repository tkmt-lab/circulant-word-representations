import SmallBase.Rows

namespace SmallBase
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem part7x0 : (List.range 7).all (cell 7 0) = true := by
  decide +kernel
end SmallBase
