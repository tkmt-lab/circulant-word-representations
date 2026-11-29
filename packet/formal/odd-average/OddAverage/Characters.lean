import OddAverage.Average
import OddAverage.Coefficients
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Algebra.GeomSum
import Mathlib.Algebra.Field.Power

namespace OddAverage

open Finset Complex Real

noncomputable def E (n : ℕ) [NeZero n] (t : ℤ) := ZMod.stdAddChar (t : ZMod n)

theorem e_add (n : ℕ) [NeZero n] (t u : ℤ) : E n (t+u) = E n t * E n u := by
  simp [E,AddChar.map_add_eq_mul]

theorem e_mul (n : ℕ) [NeZero n] (t u : ℤ) : E n (t*u) = E n u ^ t := by
  simp only [E,Int.cast_mul,← zsmul_eq_mul,AddChar.map_zsmul_eq_zpow]

private theorem e_eq_one (n : ℕ) [NeZero n] (t : ℤ) : E n t = 1 ↔ (n:ℤ) ∣ t := by
  unfold E
  rw [← (ZMod.stdAddChar (N := n)).map_zero_eq_one, ZMod.injective_stdAddChar.eq_iff,
    ZMod.intCast_zmod_eq_zero_iff_dvd]

theorem e_ne_zero (n : ℕ) [NeZero n] (t : ℤ) : E n t ≠ 0 :=
  (ZMod.stdAddChar.val_isUnit (t : ZMod n)).ne_zero

-- Small orthogonality test using the character used in Mathlib's ZMod.dft.
theorem fourierCancel (m : ℕ) [NeZero m] (t : ℤ) (h : ¬(m:ℤ) ∣ t) :
    ∑ j : ZMod m, ZMod.stdAddChar ((t:ZMod m)*j) = 0 :=
  AddChar.sum_eq_zero_of_ne_one
    (ZMod.isPrimitive_stdAddChar m (mt (ZMod.intCast_zmod_eq_zero_iff_dvd t m).mp h))

theorem geometricCancel (z : ℂ) (m : ℕ) (hz : z ≠ 1) (hm : z^m = 1) :
    ∑ j ∈ range m, z^j = 0 := by
  rw [geom_sum_eq hz,hm]
  simp

private theorem half_turn (m : ℕ) [NeZero (2*m)] : E (2*m) m = -1 := by
  have hm : (m:ℂ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by have := NeZero.ne (2*m); omega)
  rw [E,ZMod.stdAddChar_coe,← Complex.exp_pi_mul_I]
  congr 1
  push_cast
  field_simp
  ring

theorem oddCharacterSum (m : ℕ) [NeZero (2*m)] (t : ℤ) :
    ∑ j ∈ range m, E (2*m) ((2*(j:ℤ)+1)*t) = (m:ℂ) * (phase m t : ℤ) := by
  have hm : (m:ℤ) ≠ 0 := by have := NeZero.ne (2*m); omega
  let z := E (2*m) (2*t)
  have expand (j : ℕ) : E (2*m) ((2*(j:ℤ)+1)*t) = z^j * E (2*m) t := by
    rw [show (2*(j:ℤ)+1)*t = (j:ℤ)*(2*t)+t by ring,e_add,e_mul,zpow_natCast]
  simp_rw [expand]
  rw [← sum_mul]
  have hz : z=1 ↔ (m:ℤ) ∣ t := by
    rw [show z=E (2*m) (2*t) from rfl,e_eq_one]
    push_cast
    exact Int.mul_dvd_mul_iff_left (by decide)
  by_cases h : (m:ℤ) ∣ t
  · obtain ⟨q,hq⟩ := h
    have eq : t=q*m := by rw [hq,mul_comm]
    have hd : (m:ℤ) ∣ t := ⟨_,hq⟩
    have eps : E (2*m) t = (paritySign (t/m) : ℤ) := by
      rw [eq,e_mul,half_turn,Int.mul_ediv_cancel _ hm]
      by_cases hq' : q%2=0
      · simp [paritySign,hq',(Int.even_iff.mpr hq').neg_one_zpow]
      · have ho : Odd q := Int.odd_iff.mpr (by omega)
        simp [paritySign,hq',ho.neg_one_zpow]
    simp [hz.mpr hd,phase,hd,eps]
  · have zm : z^m=1 := by
      rw [← zpow_natCast,← e_mul]
      apply (e_eq_one ..).mpr
      exact ⟨t,by push_cast; ring⟩
    rw [geometricCancel z m (mt hz.mp h) zm]
    simp [phase,h]

theorem waveG (m d K : ℕ) [NeZero (2*m)] :
    (G m d K : ℂ) = 2 - E (2*m) (K*d) - (E (2*m) (K*d))⁻¹ := by
  let θ := angle m d K
  have he : E (2*m) (K*d) = Complex.exp ((θ:ℂ)*I) := by
    unfold E
    rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply]
    congr 1
    simp only [θ,angle,Int.cast_mul,Int.cast_natCast,← Nat.cast_mul,ZMod.val_natCast]
    push_cast
    ring
  rw [he,← Complex.exp_neg,show -((θ:ℂ)*I) = (-(θ:ℂ))*I by ring]
  simp only [Complex.exp_mul_I,Complex.cos_neg,Complex.sin_neg,← Complex.ofReal_cos,
    ← Complex.ofReal_sin,G,Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_ofNat,θ]
  ring

end OddAverage
