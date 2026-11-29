import SmallBase.Checks.Part5x0
import SmallBase.Checks.Part5x1
import SmallBase.Checks.Part5x2
import SmallBase.Checks.Part5x3
import SmallBase.Checks.Part5x4

namespace SmallBase
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem certified5 : row 5 = true := by
  apply List.all_eq_true.mpr
  intro a ha
  have bound := List.mem_range.mp ha
  match a with
  | 0 => exact part5x0
  | 1 => exact part5x1
  | 2 => exact part5x2
  | 3 => exact part5x3
  | 4 => exact part5x4
  | n+5 => omega

end SmallBase
