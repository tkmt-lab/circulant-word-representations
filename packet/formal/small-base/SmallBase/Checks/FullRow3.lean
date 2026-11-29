import SmallBase.Checks.Part3x0
import SmallBase.Checks.Part3x1
import SmallBase.Checks.Part3x2

namespace SmallBase
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem certified3 : row 3 = true := by
  apply List.all_eq_true.mpr
  intro a ha
  have bound := List.mem_range.mp ha
  match a with
  | 0 => exact part3x0
  | 1 => exact part3x1
  | 2 => exact part3x2
  | n+3 => omega

end SmallBase
