import SmallBase.Checks.Part13x0
import SmallBase.Checks.Part13x1
import SmallBase.Checks.Part13x2
import SmallBase.Checks.Part13x3
import SmallBase.Checks.Part13x4
import SmallBase.Checks.Part13x5
import SmallBase.Checks.Part13x6
import SmallBase.Checks.Part13x7
import SmallBase.Checks.Part13x8
import SmallBase.Checks.Part13x9
import SmallBase.Checks.Part13x10
import SmallBase.Checks.Part13x11
import SmallBase.Checks.Part13x12

namespace SmallBase
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem certified13 : row 13 = true := by
  apply List.all_eq_true.mpr
  intro a ha
  have bound := List.mem_range.mp ha
  match a with
  | 0 => exact part13x0
  | 1 => exact part13x1
  | 2 => exact part13x2
  | 3 => exact part13x3
  | 4 => exact part13x4
  | 5 => exact part13x5
  | 6 => exact part13x6
  | 7 => exact part13x7
  | 8 => exact part13x8
  | 9 => exact part13x9
  | 10 => exact part13x10
  | 11 => exact part13x11
  | 12 => exact part13x12
  | n+13 => omega

end SmallBase
