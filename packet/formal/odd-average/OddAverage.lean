import OddAverage.Classification
import OddAverage.Spectrum

namespace OddAverage

theorem band_or_three {m a b : ℕ} (v : Valid m a b) (hm : 18 < m) :
    (∃ K : ℕ, K < 2*m ∧ Odd K ∧ Band m a b K) ∨
      Sum m a b ∨ Double m a b ∨ Quarter m a b := by
  by_cases h : 0 < score m a b
  · apply Or.inl
    apply positiveOddMean (by omega)
    rw [oddMean_eq_score _ _ _ (by omega)]
    exact_mod_cast h
  · exact Or.inr (nonpositiveScore v hm (le_of_not_gt h))

end OddAverage
