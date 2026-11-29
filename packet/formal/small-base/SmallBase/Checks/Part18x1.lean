import SmallBase.Checks.HeavyCell

namespace SmallBase
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem part18x1 : (List.range 18).all (cell 18 1) = true := by
  apply List.all_eq_true.mpr
  intro b hb
  have bound := List.mem_range.mp hb
  match b with
  | 0 => decide +kernel
  | 1 => decide +kernel
  | 2 => decide +kernel
  | 3 => decide +kernel
  | 4 => decide +kernel
  | 5 => decide +kernel
  | 6 => decide +kernel
  | 7 => decide +kernel
  | 8 => decide +kernel
  | 9 => decide +kernel
  | 10 => decide +kernel
  | 11 => decide +kernel
  | 12 => decide +kernel
  | 13 => decide +kernel
  | 14 => decide +kernel
  | 15 => decide +kernel
  | 16 => decide +kernel
  | 17 => exact heavyCell
  | n+18 => omega

end SmallBase
