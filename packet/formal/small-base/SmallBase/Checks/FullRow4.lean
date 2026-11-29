import SmallBase.Checks.Part4x0
import SmallBase.Checks.Part4x1
import SmallBase.Checks.Part4x2
import SmallBase.Checks.Part4x3

namespace SmallBase
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem certified4 : row 4 = true := by
  apply List.all_eq_true.mpr
  intro a ha
  have bound := List.mem_range.mp ha
  match a with
  | 0 => exact part4x0
  | 1 => exact part4x1
  | 2 => exact part4x2
  | 3 => exact part4x3
  | n+4 => omega

end SmallBase
