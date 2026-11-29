import SmallBase.Rows

namespace SmallBase
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem part5x2 : (List.range 5).all (cell 5 2) = true := by
  decide +kernel
end SmallBase
