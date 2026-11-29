import SmallBase.Checks.Part8x0
import SmallBase.Checks.Part8x1
import SmallBase.Checks.Part8x2
import SmallBase.Checks.Part8x3
import SmallBase.Checks.Part8x4
import SmallBase.Checks.Part8x5
import SmallBase.Checks.Part8x6
import SmallBase.Checks.Part8x7

namespace SmallBase
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem certified8 : row 8 = true := by
  apply List.all_eq_true.mpr
  intro a ha
  have bound := List.mem_range.mp ha
  match a with
  | 0 => exact part8x0
  | 1 => exact part8x1
  | 2 => exact part8x2
  | 3 => exact part8x3
  | 4 => exact part8x4
  | 5 => exact part8x5
  | 6 => exact part8x6
  | 7 => exact part8x7
  | n+8 => omega

end SmallBase
