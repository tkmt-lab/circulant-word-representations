import SmallBase.Checks.Part16x0
import SmallBase.Checks.Part16x1
import SmallBase.Checks.Part16x2
import SmallBase.Checks.Part16x3
import SmallBase.Checks.Part16x4
import SmallBase.Checks.Part16x5
import SmallBase.Checks.Part16x6
import SmallBase.Checks.Part16x7
import SmallBase.Checks.Part16x8
import SmallBase.Checks.Part16x9
import SmallBase.Checks.Part16x10
import SmallBase.Checks.Part16x11
import SmallBase.Checks.Part16x12
import SmallBase.Checks.Part16x13
import SmallBase.Checks.Part16x14
import SmallBase.Checks.Part16x15

namespace SmallBase
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem certified16 : row 16 = true := by
  apply List.all_eq_true.mpr
  intro a ha
  have bound := List.mem_range.mp ha
  match a with
  | 0 => exact part16x0
  | 1 => exact part16x1
  | 2 => exact part16x2
  | 3 => exact part16x3
  | 4 => exact part16x4
  | 5 => exact part16x5
  | 6 => exact part16x6
  | 7 => exact part16x7
  | 8 => exact part16x8
  | 9 => exact part16x9
  | 10 => exact part16x10
  | 11 => exact part16x11
  | 12 => exact part16x12
  | 13 => exact part16x13
  | 14 => exact part16x14
  | 15 => exact part16x15
  | n+16 => omega

end SmallBase
