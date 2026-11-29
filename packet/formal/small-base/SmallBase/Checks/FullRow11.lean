import SmallBase.Checks.Part11x0
import SmallBase.Checks.Part11x1
import SmallBase.Checks.Part11x2
import SmallBase.Checks.Part11x3
import SmallBase.Checks.Part11x4
import SmallBase.Checks.Part11x5
import SmallBase.Checks.Part11x6
import SmallBase.Checks.Part11x7
import SmallBase.Checks.Part11x8
import SmallBase.Checks.Part11x9
import SmallBase.Checks.Part11x10

namespace SmallBase
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem certified11 : row 11 = true := by
  apply List.all_eq_true.mpr
  intro a ha
  have bound := List.mem_range.mp ha
  match a with
  | 0 => exact part11x0
  | 1 => exact part11x1
  | 2 => exact part11x2
  | 3 => exact part11x3
  | 4 => exact part11x4
  | 5 => exact part11x5
  | 6 => exact part11x6
  | 7 => exact part11x7
  | 8 => exact part11x8
  | 9 => exact part11x9
  | 10 => exact part11x10
  | n+11 => omega

end SmallBase
