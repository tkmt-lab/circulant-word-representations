import FiveAll

#check Circulant.all_five_WR
#print axioms Circulant.all_five_WR
#check SmallBase.labelled_count

open Circulant

example : ∀ m a b : Nat, 0 < a → a < b → b < m → WR (circ (2*m) [a,b,m]) := all_five_WR
example : Nat.gcd (Nat.gcd 1 2) 4 = 1 := by decide
example : WR (circ 8 [1,2,4]) := all_five_WR 4 1 2 (by decide) (by decide) (by decide)
example : Nat.gcd (Nat.gcd 2 4) 8 = 2 := by decide
example : WR (circ 16 [2,4,8]) := all_five_WR 8 2 4 (by decide) (by decide) (by decide)
