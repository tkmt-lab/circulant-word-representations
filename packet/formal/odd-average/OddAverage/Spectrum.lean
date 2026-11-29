import OddAverage.Characters

namespace OddAverage

open Finset

noncomputable def eval₁ (f : ℤ → ℤ) (z : ℂ) : ℂ :=
  ∑ r ∈ coords, (f r : ℂ) * z^r

theorem laurent₂ (z : ℂ) (hz : z ≠ 0) : (2-z-z⁻¹)^2 = eval₁ B₂ z := by
  norm_num [eval₁,coords,B₂,Finset.sum_insert,zpow_neg,zpow_ofNat]
  field_simp
  ring

theorem laurent₃ (z : ℂ) (hz : z ≠ 0) : (2-z-z⁻¹)^3 = eval₁ B₃ z := by
  norm_num [eval₁,coords,B₃,Finset.sum_insert,zpow_neg,zpow_ofNat]
  field_simp
  ring

private theorem productEval (f g : ℤ → ℤ) (z u : ℂ) :
    eval₁ f z * eval₁ g u =
      ∑ r ∈ coords, ∑ s ∈ coords, (f r : ℂ)*g s*(z^r*u^s) := by
  unfold eval₁
  rw [sum_mul_sum]
  apply sum_congr rfl
  intro r _
  apply sum_congr rfl
  intro s _
  ring

theorem laurentW (z u : ℂ) (hz : z ≠ 0) (hu : u ≠ 0) :
    W (2-z-z⁻¹) (2-u-u⁻¹) =
    ∑ r ∈ coords, ∑ s ∈ coords, (w r s : ℂ)*(z^r*u^s) := by
  let X := 2-z-z⁻¹
  let Y := 2-u-u⁻¹
  calc
    W X Y = X^3*Y^2+X^2*Y^3-6*(X^2*Y^2) := by unfold W; ring
    _ = _ := by
      dsimp only [X,Y]
      rw [laurent₂ z hz,laurent₃ z hz,laurent₂ u hu,laurent₃ u hu]
      simp_rw [productEval]
      simp only [mul_sum,← sum_add_distrib,← sum_sub_distrib]
      apply sum_congr rfl
      intro r _
      apply sum_congr rfl
      intro s _
      unfold w
      push_cast
      ring

private theorem expandSample (m a b K : ℕ) [NeZero (2*m)] :
    ((W (G m a K) (G m b K) : ℝ) : ℂ) =
      (∑ r ∈ coords, ∑ s ∈ coords,
        (w r s : ℂ)*E (2*m) (K*(r*a+s*b))) := by
  simp only [W,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_sub,
    Complex.ofReal_add,Complex.ofReal_ofNat]
  rw [waveG,waveG]
  change W _ _ = _
  rw [laurentW _ _ (e_ne_zero (2*m) ((K:ℤ)*a)) (e_ne_zero (2*m) ((K:ℤ)*b))]
  apply sum_congr rfl
  intro r _
  apply sum_congr rfl
  intro s _
  congr 1
  rw [← e_mul,← e_mul,← e_add]
  congr 1
  ring

theorem oddMean_eq_score (m a b : ℕ) (hm : 0 < m) : oddMean m a b = (score m a b : ℤ) := by
  letI : NeZero (2*m) := ⟨by omega⟩
  have hm' : (m:ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  apply Complex.ofReal_injective
  unfold oddMean
  rw [Complex.ofReal_div,Complex.ofReal_sum]
  simp only [Complex.ofReal_natCast,Complex.ofReal_intCast]
  rw [div_eq_iff hm']
  simp_rw [expandSample]
  rw [sum_comm]
  apply Eq.trans (sum_congr rfl (fun r _ => sum_comm))
  push_cast
  simp_rw [← mul_sum,oddCharacterSum]
  unfold score mass
  push_cast
  simp only [sum_mul]
  apply sum_congr rfl
  intro r _
  apply sum_congr rfl
  intro s _
  ring

end OddAverage
