import SmallBase.Checks.Part12x0
import SmallBase.Checks.Part12x1
import SmallBase.Checks.Part12x2
import SmallBase.Checks.Part12x3
import SmallBase.Checks.Part12x4
import SmallBase.Checks.Part12x5
import SmallBase.Checks.Part12x6
import SmallBase.Checks.Part12x7
import SmallBase.Checks.Part12x8
import SmallBase.Checks.Part12x9
import SmallBase.Checks.Part12x10
import SmallBase.Checks.Part12x11

namespace SmallBase
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem certified12 : row 12 = true := by
  apply List.all_eq_true.mpr
  intro a ha
  have bound := List.mem_range.mp ha
  match a with
  | 0 => exact part12x0
  | 1 => exact part12x1
  | 2 => exact part12x2
  | 3 => exact part12x3
  | 4 => exact part12x4
  | 5 => exact part12x5
  | 6 => exact part12x6
  | 7 => exact part12x7
  | 8 => exact part12x8
  | 9 => exact part12x9
  | 10 => exact part12x10
  | 11 => exact part12x11
  | n+12 => omega

end SmallBase
