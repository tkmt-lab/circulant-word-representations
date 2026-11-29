import Words

namespace Circulant

/-- Canonical representative of y-x modulo n for x,y in [0,n). -/
def delta (x y : Fin n) : Nat :=
  if x.val ≤ y.val then y.val-x.val else n+y.val-x.val

def circ (n : Nat) (steps : List Nat) : Graph (Fin n) := fun x y =>
  let d := delta x y
  x != y && steps.any (fun s => d == s || d+s == n)

end Circulant
