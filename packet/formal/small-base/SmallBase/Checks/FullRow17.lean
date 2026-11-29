import SmallBase.Checks.Part17x0
import SmallBase.Checks.Part17x1
import SmallBase.Checks.Part17x2
import SmallBase.Checks.Part17x3
import SmallBase.Checks.Part17x4
import SmallBase.Checks.Part17x5
import SmallBase.Checks.Part17x6
import SmallBase.Checks.Part17x7
import SmallBase.Checks.Part17x8
import SmallBase.Checks.Part17x9
import SmallBase.Checks.Part17x10
import SmallBase.Checks.Part17x11
import SmallBase.Checks.Part17x12
import SmallBase.Checks.Part17x13
import SmallBase.Checks.Part17x14
import SmallBase.Checks.Part17x15
import SmallBase.Checks.Part17x16

namespace SmallBase
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem certified17 : row 17 = true := by
  apply List.all_eq_true.mpr
  intro a ha
  have bound := List.mem_range.mp ha
  match a with
  | 0 => exact part17x0
  | 1 => exact part17x1
  | 2 => exact part17x2
  | 3 => exact part17x3
  | 4 => exact part17x4
  | 5 => exact part17x5
  | 6 => exact part17x6
  | 7 => exact part17x7
  | 8 => exact part17x8
  | 9 => exact part17x9
  | 10 => exact part17x10
  | 11 => exact part17x11
  | 12 => exact part17x12
  | 13 => exact part17x13
  | 14 => exact part17x14
  | 15 => exact part17x15
  | 16 => exact part17x16
  | n+17 => omega

end SmallBase
