import SmallBase.Rows

namespace SmallBase
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem part10x5 : (List.range 10).all (cell 10 5) = true := by
  decide +kernel
end SmallBase
