import SmallBase.Rows

namespace SmallBase
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem part15x3 : (List.range 15).all (cell 15 3) = true := by
  decide +kernel
end SmallBase
