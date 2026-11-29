import SmallBase.Rows

namespace SmallBase
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem part12x1 : (List.range 12).all (cell 12 1) = true := by
  decide +kernel
end SmallBase
