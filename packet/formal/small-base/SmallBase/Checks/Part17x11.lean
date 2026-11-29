import SmallBase.Rows

namespace SmallBase
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem part17x11 : (List.range 17).all (cell 17 11) = true := by
  decide +kernel
end SmallBase
