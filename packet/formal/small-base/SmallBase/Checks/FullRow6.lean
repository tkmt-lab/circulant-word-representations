import SmallBase.Checks.Part6x0
import SmallBase.Checks.Part6x1
import SmallBase.Checks.Part6x2
import SmallBase.Checks.Part6x3
import SmallBase.Checks.Part6x4
import SmallBase.Checks.Part6x5

namespace SmallBase
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem certified6 : row 6 = true := by
  apply List.all_eq_true.mpr
  intro a ha
  have bound := List.mem_range.mp ha
  match a with
  | 0 => exact part6x0
  | 1 => exact part6x1
  | 2 => exact part6x2
  | 3 => exact part6x3
  | 4 => exact part6x4
  | 5 => exact part6x5
  | n+6 => omega

end SmallBase
