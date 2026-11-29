import OddAverage.Definitions
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

namespace OddAverage

open Finset Real

noncomputable def angle (m d K : ℕ) : ℝ := 2 * π * (K*d % (2*m) : ℕ) / (2*m)
noncomputable def G (m d K : ℕ) : ℝ := 2 - 2 * cos (angle m d K)
def W {R : Type*} [CommRing R] (x y : R) : R := x^2*y^2*(x+y-6)

noncomputable def oddMean (m a b : ℕ) : ℝ :=
  (∑ j ∈ range m, W (G m a (2*j+1)) (G m b (2*j+1))) / m

private theorem inBand_of_two_lt {m d K : ℕ} (hm : 0 < m) (h : 2 < G m d K) :
    InBand m d K := by
  let n := 2*m
  let u := K*d % n
  have hn : (0:ℝ) < n := by exact_mod_cast (show 0 < n by dsimp [n]; omega)
  have hu : (u:ℝ) < n := by exact_mod_cast Nat.mod_lt _ (show 0 < n by dsimp [n]; omega)
  let θ := 2 * π * u / n
  have he : angle m d K = θ := by simp [angle, θ, u, n]
  have heq : θ*(n:ℝ) = 2*π*u := by dsimp [θ]; field_simp
  have hθ : 0 ≤ θ := by dsimp [θ]; positivity
  have hθ' : θ ≤ 2*π := (div_le_iff₀ hn).2 (by nlinarith [mul_nonneg pi_pos.le (sub_nonneg.mpr hu.le)])
  have hc : cos θ < 0 := by unfold G at h; rw [he] at h; linarith
  have hl : π/2 < θ := by
    by_contra! hh
    exact (not_le.mpr hc) (cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], hh⟩)
  have hr : θ < 3*π/2 := by
    by_contra! hh
    have hpos := cos_nonneg_of_mem_Icc (x := 2*π-θ) ⟨by linarith [pi_pos], by linarith⟩
    rw [cos_two_pi_sub] at hpos
    linarith
  change n < 4*u ∧ 4*u < 3*n
  constructor
  · have hh := mul_lt_mul_of_pos_right hl hn
    have : π*(n:ℝ) < π*(4*(u:ℝ)) := by linarith
    exact_mod_cast (lt_of_mul_lt_mul_left this pi_pos.le)
  · have hh := mul_lt_mul_of_pos_right hr hn
    have : π*(4*(u:ℝ)) < π*(3*(n:ℝ)) := by linarith
    exact_mod_cast (lt_of_mul_lt_mul_left this pi_pos.le)

theorem positiveOddMean {m a b : ℕ} (hm : 0 < m) (h : 0 < oddMean m a b) :
    ∃ K : ℕ, K < 2*m ∧ Odd K ∧ Band m a b K := by
  have hs := (div_pos_iff_of_pos_right (show (0:ℝ) < m by exact_mod_cast hm)).1 h
  have hex : ∃ j ∈ range m, 0 < W (G m a (2*j+1)) (G m b (2*j+1)) := by
    by_contra! hn
    exact (not_le.mpr hs) (sum_nonpos hn)
  obtain ⟨j,hj,hw⟩ := hex
  let K := 2*j+1
  have hj' := mem_range.mp hj
  refine ⟨K, by dsimp [K]; omega, ⟨j,rfl⟩, ?_⟩
  have hg (d : ℕ) : G m d K ≤ 4 := by unfold G; linarith [neg_one_le_cos (angle m d K)]
  have hp : 0 < G m a K + G m b K - 6 :=
    pos_of_mul_pos_right hw (mul_nonneg (sq_nonneg _) (sq_nonneg _))
  intro d hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with hd | hd | hd <;> subst d
  · exact inBand_of_two_lt hm (by linarith [hg b])
  · exact inBand_of_two_lt hm (by linarith [hg a])
  · have heq : K*m = m + (2*m)*j := by dsimp [K]; ring
    simp [InBand, heq, Nat.mod_eq_of_lt (show m < 2*m by omega)]
    omega

end OddAverage
