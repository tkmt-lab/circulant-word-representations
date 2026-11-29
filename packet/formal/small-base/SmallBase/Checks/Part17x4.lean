import SmallBase.Rows

namespace SmallBase
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem part17x4 : (List.range 17).all (cell 17 4) = true := by
  decide +kernel
end SmallBase
