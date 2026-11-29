import SmallBase.Rows

namespace SmallBase
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem part15x8 : (List.range 15).all (cell 15 8) = true := by
  decide +kernel
end SmallBase
