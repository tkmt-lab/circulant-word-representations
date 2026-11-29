import SmallBase.Rows

namespace SmallBase
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem part6x2 : (List.range 6).all (cell 6 2) = true := by
  decide +kernel
end SmallBase
