import SmallBase.Checks.Part9x0
import SmallBase.Checks.Part9x1
import SmallBase.Checks.Part9x2
import SmallBase.Checks.Part9x3
import SmallBase.Checks.Part9x4
import SmallBase.Checks.Part9x5
import SmallBase.Checks.Part9x6
import SmallBase.Checks.Part9x7
import SmallBase.Checks.Part9x8

namespace SmallBase
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem certified9 : row 9 = true := by
  apply List.all_eq_true.mpr
  intro a ha
  have bound := List.mem_range.mp ha
  match a with
  | 0 => exact part9x0
  | 1 => exact part9x1
  | 2 => exact part9x2
  | 3 => exact part9x3
  | 4 => exact part9x4
  | 5 => exact part9x5
  | 6 => exact part9x6
  | 7 => exact part9x7
  | 8 => exact part9x8
  | n+9 => omega

end SmallBase
