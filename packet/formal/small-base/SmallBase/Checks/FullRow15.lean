import SmallBase.Checks.Part15x0
import SmallBase.Checks.Part15x1
import SmallBase.Checks.Part15x2
import SmallBase.Checks.Part15x3
import SmallBase.Checks.Part15x4
import SmallBase.Checks.Part15x5
import SmallBase.Checks.Part15x6
import SmallBase.Checks.Part15x7
import SmallBase.Checks.Part15x8
import SmallBase.Checks.Part15x9
import SmallBase.Checks.Part15x10
import SmallBase.Checks.Part15x11
import SmallBase.Checks.Part15x12
import SmallBase.Checks.Part15x13
import SmallBase.Checks.Part15x14

namespace SmallBase
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem certified15 : row 15 = true := by
  apply List.all_eq_true.mpr
  intro a ha
  have bound := List.mem_range.mp ha
  match a with
  | 0 => exact part15x0
  | 1 => exact part15x1
  | 2 => exact part15x2
  | 3 => exact part15x3
  | 4 => exact part15x4
  | 5 => exact part15x5
  | 6 => exact part15x6
  | 7 => exact part15x7
  | 8 => exact part15x8
  | 9 => exact part15x9
  | 10 => exact part15x10
  | 11 => exact part15x11
  | 12 => exact part15x12
  | 13 => exact part15x13
  | 14 => exact part15x14
  | n+15 => omega

end SmallBase
