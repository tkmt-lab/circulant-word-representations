import SmallBase.Rows

namespace SmallBase
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem part14x9 : (List.range 14).all (cell 14 9) = true := by
  decide +kernel
end SmallBase
