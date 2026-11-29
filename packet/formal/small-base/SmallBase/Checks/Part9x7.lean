import SmallBase.Rows

namespace SmallBase
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem part9x7 : (List.range 9).all (cell 9 7) = true := by
  decide +kernel
end SmallBase
