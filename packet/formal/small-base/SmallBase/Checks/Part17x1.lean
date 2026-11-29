import SmallBase.Rows

namespace SmallBase
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem part17x1 : (List.range 17).all (cell 17 1) = true := by
  decide +kernel
end SmallBase
