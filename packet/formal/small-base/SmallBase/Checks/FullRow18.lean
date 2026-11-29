import SmallBase.Checks.Part18x0
import SmallBase.Checks.Part18x1
import SmallBase.Checks.Part18x2
import SmallBase.Checks.Part18x3
import SmallBase.Checks.Part18x4
import SmallBase.Checks.Part18x5
import SmallBase.Checks.Part18x6
import SmallBase.Checks.Part18x7
import SmallBase.Checks.Part18x8
import SmallBase.Checks.Part18x9
import SmallBase.Checks.Part18x10
import SmallBase.Checks.Part18x11
import SmallBase.Checks.Part18x12
import SmallBase.Checks.Part18x13
import SmallBase.Checks.Part18x14
import SmallBase.Checks.Part18x15
import SmallBase.Checks.Part18x16
import SmallBase.Checks.Part18x17

namespace SmallBase
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem certified18 : row 18 = true := by
  apply List.all_eq_true.mpr
  intro a ha
  have bound := List.mem_range.mp ha
  match a with
  | 0 => exact part18x0
  | 1 => exact part18x1
  | 2 => exact part18x2
  | 3 => exact part18x3
  | 4 => exact part18x4
  | 5 => exact part18x5
  | 6 => exact part18x6
  | 7 => exact part18x7
  | 8 => exact part18x8
  | 9 => exact part18x9
  | 10 => exact part18x10
  | 11 => exact part18x11
  | 12 => exact part18x12
  | 13 => exact part18x13
  | 14 => exact part18x14
  | 15 => exact part18x15
  | 16 => exact part18x16
  | 17 => exact part18x17
  | n+18 => omega

end SmallBase
