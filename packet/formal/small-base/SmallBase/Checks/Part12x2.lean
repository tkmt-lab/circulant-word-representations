import SmallBase.Rows

namespace SmallBase
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem part12x2 : (List.range 12).all (cell 12 2) = true := by
  decide +kernel
end SmallBase
