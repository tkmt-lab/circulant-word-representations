import Components
import Integration

namespace Circulant

/-- Every five-regular circulant in the jump-set presentation of Conjecture 1
    has a representing word, including graphs with several components. -/
theorem all_five_WR : ∀ m a b : Nat, 0 < a → a < b → b < m → WR (circ (2*m) [a,b,m]) :=
  five_of_components multiplier_semi

end Circulant
