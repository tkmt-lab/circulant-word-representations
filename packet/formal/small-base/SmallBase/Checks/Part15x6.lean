import SmallBase.Rows

namespace SmallBase
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem part15x6 : (List.range 15).all (cell 15 6) = true := by
  decide +kernel
end SmallBase
