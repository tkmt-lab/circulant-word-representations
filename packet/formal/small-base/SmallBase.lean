import SmallBase.Rows
import SmallBase.Checks.FullRow3
import SmallBase.Checks.FullRow4
import SmallBase.Checks.FullRow5
import SmallBase.Checks.FullRow6
import SmallBase.Checks.FullRow7
import SmallBase.Checks.FullRow8
import SmallBase.Checks.FullRow9
import SmallBase.Checks.FullRow10
import SmallBase.Checks.FullRow11
import SmallBase.Checks.FullRow12
import SmallBase.Checks.FullRow13
import SmallBase.Checks.FullRow14
import SmallBase.Checks.FullRow15
import SmallBase.Checks.FullRow16
import SmallBase.Checks.FullRow17
import SmallBase.Checks.FullRow18

namespace SmallBase
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem checked_0 : row 0 = true := by decide +kernel
private theorem checked_1 : row 1 = true := by decide +kernel
private theorem checked_2 : row 2 = true := by decide +kernel
private theorem checked_3 : row 3 = true := certified3
private theorem checked_4 : row 4 = true := certified4
private theorem checked_5 : row 5 = true := certified5
private theorem checked_6 : row 6 = true := certified6
private theorem checked_7 : row 7 = true := certified7
private theorem checked_8 : row 8 = true := certified8
private theorem checked_9 : row 9 = true := certified9
private theorem checked_10 : row 10 = true := certified10
private theorem checked_11 : row 11 = true := certified11
private theorem checked_12 : row 12 = true := certified12
private theorem checked_13 : row 13 = true := certified13
private theorem checked_14 : row 14 = true := certified14
private theorem checked_15 : row 15 = true := certified15
private theorem checked_16 : row 16 = true := certified16
private theorem checked_17 : row 17 = true := certified17
private theorem checked_18 : row 18 = true := certified18

private theorem rows_checked (m : Nat) (hm : m ≤ 18) : row m = true := by
  match m with
  | 0 => exact checked_0
  | 1 => exact checked_1
  | 2 => exact checked_2
  | 3 => exact checked_3
  | 4 => exact checked_4
  | 5 => exact checked_5
  | 6 => exact checked_6
  | 7 => exact checked_7
  | 8 => exact checked_8
  | 9 => exact checked_9
  | 10 => exact checked_10
  | 11 => exact checked_11
  | 12 => exact checked_12
  | 13 => exact checked_13
  | 14 => exact checked_14
  | 15 => exact checked_15
  | 16 => exact checked_16
  | 17 => exact checked_17
  | 18 => exact checked_18
  | k+19 => omega

theorem witness_spec (m a b : Nat) (h : Valid m a b ∧ m ≤ 18) :
    witness m a b < 2*m ∧ Semi m a b (witness m a b) :=
  row_sound (rows_checked m h.2) h.1

theorem small_base (m a b : Nat) (h : Valid m a b ∧ m ≤ 18) : Goal m a b :=
  ⟨witness m a b, witness_spec m a b h⟩

def labelledCount : Nat := ((List.range 19).map fun m =>
  ((List.range m).map fun a => ((List.range m).filter fun b =>
    decide (Valid m a b)).length).sum).sum

theorem labelled_count : labelledCount = 712 := by decide +kernel

theorem rejects_bad_order : check 4 1 2 1 = false := by decide +kernel

private def badPath (t : Nat) : Fin 8 := ⟨t%8, Nat.mod_lt _ (by decide)⟩

theorem missing_chord : ¬Semi 4 1 2 1 := by
  intro hs
  have steps : ∀ i : Fin 4, Arc 4 1 2 1 (badPath i.val) (badPath (i.val+1)) := by decide
  have bad := hs.2 4 badPath (by decide) (fun i h => steps ⟨i,h⟩) (by decide)
    0 3 (by decide) (by decide)
  exact (by decide : ¬Arc 4 1 2 1 (badPath 0) (badPath 3)) bad

end SmallBase
