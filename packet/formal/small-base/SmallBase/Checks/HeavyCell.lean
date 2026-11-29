import SmallBase.Checks.Start0
import SmallBase.Checks.Start1
import SmallBase.Checks.Start2
import SmallBase.Checks.Start3
import SmallBase.Checks.Start4
import SmallBase.Checks.Start5
import SmallBase.Checks.Start6
import SmallBase.Checks.Start7
import SmallBase.Checks.Start8
import SmallBase.Checks.Start9
import SmallBase.Checks.Start10
import SmallBase.Checks.Start11
import SmallBase.Checks.Start12
import SmallBase.Checks.Start13
import SmallBase.Checks.Start14
import SmallBase.Checks.Start15
import SmallBase.Checks.Start16
import SmallBase.Checks.Start17
import SmallBase.Checks.Start18
import SmallBase.Checks.Start19
import SmallBase.Checks.Start20
import SmallBase.Checks.Start21
import SmallBase.Checks.Start22
import SmallBase.Checks.Start23
import SmallBase.Checks.Start24
import SmallBase.Checks.Start25
import SmallBase.Checks.Start26
import SmallBase.Checks.Start27
import SmallBase.Checks.Start28
import SmallBase.Checks.Start29
import SmallBase.Checks.Start30
import SmallBase.Checks.Start31
import SmallBase.Checks.Start32
import SmallBase.Checks.Start33
import SmallBase.Checks.Start34
import SmallBase.Checks.Start35

namespace SmallBase
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem heavyCheck : check 18 1 17 4 = true := by
  apply List.all_eq_true.mpr
  rintro ⟨v,hv⟩ _
  match v with
  | 0 => exact start0
  | 1 => exact start1
  | 2 => exact start2
  | 3 => exact start3
  | 4 => exact start4
  | 5 => exact start5
  | 6 => exact start6
  | 7 => exact start7
  | 8 => exact start8
  | 9 => exact start9
  | 10 => exact start10
  | 11 => exact start11
  | 12 => exact start12
  | 13 => exact start13
  | 14 => exact start14
  | 15 => exact start15
  | 16 => exact start16
  | 17 => exact start17
  | 18 => exact start18
  | 19 => exact start19
  | 20 => exact start20
  | 21 => exact start21
  | 22 => exact start22
  | 23 => exact start23
  | 24 => exact start24
  | 25 => exact start25
  | 26 => exact start26
  | 27 => exact start27
  | 28 => exact start28
  | 29 => exact start29
  | 30 => exact start30
  | 31 => exact start31
  | 32 => exact start32
  | 33 => exact start33
  | 34 => exact start34
  | 35 => exact start35
  | n+36 => omega
theorem heavyCell : cell 18 1 17 = true := by
  change (false || (true && (false || check 18 1 17 4))) = true
  simp [heavyCheck]

end SmallBase
