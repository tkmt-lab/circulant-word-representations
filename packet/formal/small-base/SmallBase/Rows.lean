import SmallBase.Data

namespace SmallBase

def witness (m a b : Nat) := ((witnesses m)[a]?.getD [])[b]?.getD 0

def bandTest (m a b K : Nat) := [a,b,m].all fun d =>
  let h := K*d % (2*m)
  decide (2*m < 4*h ∧ 4*h < 3*(2*m))

def cell (m a b : Nat) : Bool :=
  !decide (Valid m a b) ||
  let K := witness m a b
  decide (K < 2*m) && (bandTest m a b K || check m a b K)

def row (m : Nat) := (List.range m).all fun a => (List.range m).all (cell m a)

theorem row_sound {m a b : Nat} (hr : row m = true) (hv : Valid m a b) :
    witness m a b < 2*m ∧ Semi m a b (witness m a b) := by
  have ha := List.all_eq_true.mp hr a (List.mem_range.mpr (Nat.lt_trans hv.2.1 hv.2.2.1))
  have hb := List.all_eq_true.mp ha b (List.mem_range.mpr hv.2.2.1)
  simp only [cell, decide_eq_true hv, decide_true, Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq,
    Bool.or_eq_true] at hb
  refine ⟨hb.1, ?_⟩
  rcases hb.2 with band | checked
  · apply band_sound
    intro d hd
    exact of_decide_eq_true (List.all_eq_true.mp band d hd)
  · exact check_sound checked

end SmallBase
