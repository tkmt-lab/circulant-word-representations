import SmallBase.Checks.Part7x0
import SmallBase.Checks.Part7x1
import SmallBase.Checks.Part7x2
import SmallBase.Checks.Part7x3
import SmallBase.Checks.Part7x4
import SmallBase.Checks.Part7x5
import SmallBase.Checks.Part7x6

namespace SmallBase
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem certified7 : row 7 = true := by
  apply List.all_eq_true.mpr
  intro a ha
  have bound := List.mem_range.mp ha
  match a with
  | 0 => exact part7x0
  | 1 => exact part7x1
  | 2 => exact part7x2
  | 3 => exact part7x3
  | 4 => exact part7x4
  | 5 => exact part7x5
  | 6 => exact part7x6
  | n+7 => omega

end SmallBase
