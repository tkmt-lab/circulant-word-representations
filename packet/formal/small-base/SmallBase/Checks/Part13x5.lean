import SmallBase.Rows

namespace SmallBase
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem part13x5 : (List.range 13).all (cell 13 5) = true := by
  decide +kernel
end SmallBase
