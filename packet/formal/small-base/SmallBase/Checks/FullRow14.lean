import SmallBase.Checks.Part14x0
import SmallBase.Checks.Part14x1
import SmallBase.Checks.Part14x2
import SmallBase.Checks.Part14x3
import SmallBase.Checks.Part14x4
import SmallBase.Checks.Part14x5
import SmallBase.Checks.Part14x6
import SmallBase.Checks.Part14x7
import SmallBase.Checks.Part14x8
import SmallBase.Checks.Part14x9
import SmallBase.Checks.Part14x10
import SmallBase.Checks.Part14x11
import SmallBase.Checks.Part14x12
import SmallBase.Checks.Part14x13

namespace SmallBase
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem certified14 : row 14 = true := by
  apply List.all_eq_true.mpr
  intro a ha
  have bound := List.mem_range.mp ha
  match a with
  | 0 => exact part14x0
  | 1 => exact part14x1
  | 2 => exact part14x2
  | 3 => exact part14x3
  | 4 => exact part14x4
  | 5 => exact part14x5
  | 6 => exact part14x6
  | 7 => exact part14x7
  | 8 => exact part14x8
  | 9 => exact part14x9
  | 10 => exact part14x10
  | 11 => exact part14x11
  | 12 => exact part14x12
  | 13 => exact part14x13
  | n+14 => omega

end SmallBase
