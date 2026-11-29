import SmallBase.Rows

namespace SmallBase
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem part5x3 : (List.range 5).all (cell 5 3) = true := by
  decide +kernel
end SmallBase
