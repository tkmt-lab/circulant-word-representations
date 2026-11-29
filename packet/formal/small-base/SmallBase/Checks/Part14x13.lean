import SmallBase.Rows

namespace SmallBase
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem part14x13 : (List.range 14).all (cell 14 13) = true := by
  decide +kernel
end SmallBase
