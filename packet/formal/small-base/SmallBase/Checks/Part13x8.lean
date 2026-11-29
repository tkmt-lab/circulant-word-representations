import SmallBase.Rows

namespace SmallBase
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem part13x8 : (List.range 13).all (cell 13 8) = true := by
  decide +kernel
end SmallBase
