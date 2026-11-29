import SmallBase.Rows

namespace SmallBase
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem part9x3 : (List.range 9).all (cell 9 3) = true := by
  decide +kernel
end SmallBase
