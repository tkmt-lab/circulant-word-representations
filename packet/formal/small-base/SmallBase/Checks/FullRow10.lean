import SmallBase.Checks.Part10x0
import SmallBase.Checks.Part10x1
import SmallBase.Checks.Part10x2
import SmallBase.Checks.Part10x3
import SmallBase.Checks.Part10x4
import SmallBase.Checks.Part10x5
import SmallBase.Checks.Part10x6
import SmallBase.Checks.Part10x7
import SmallBase.Checks.Part10x8
import SmallBase.Checks.Part10x9

namespace SmallBase
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem certified10 : row 10 = true := by
  apply List.all_eq_true.mpr
  intro a ha
  have bound := List.mem_range.mp ha
  match a with
  | 0 => exact part10x0
  | 1 => exact part10x1
  | 2 => exact part10x2
  | 3 => exact part10x3
  | 4 => exact part10x4
  | 5 => exact part10x5
  | 6 => exact part10x6
  | 7 => exact part10x7
  | 8 => exact part10x8
  | 9 => exact part10x9
  | n+10 => omega

end SmallBase
