import OddAverage.Definitions
import OddAverage.Coefficients
import Mathlib.Data.Int.GCD
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

namespace OddAverage

private theorem connected_bezout {m a b : ℕ} (h : Valid m a b) :
    ∃ A B C : ℤ, (a:ℤ)*A + b*B + m*C = 1 := by
  obtain ⟨_,_,_,hg⟩ := h
  have h1 := Nat.gcd_eq_gcd_ab (a.gcd b) m
  rw [hg, Nat.cast_one, Nat.gcd_eq_gcd_ab a b] at h1
  refine ⟨Nat.gcdA a b * Nat.gcdA (a.gcd b) m, Nat.gcdB a b * Nat.gcdA (a.gcd b) m,
    Nat.gcdB (a.gcd b) m, ?_⟩
  linear_combination -h1

theorem shortDeterminant {m a b : ℕ} (h : Valid m a b) (hm : 18 < m)
    {r s i j q p : ℤ} (hr : r ∈ coords) (hs : s ∈ coords)
    (hi : i ∈ coords) (hj : j ∈ coords)
    (hu : r*a+s*b=q*m) (hv : i*a+j*b=p*m) : r*j = s*i := by
  obtain ⟨A,B,C,h1⟩ := connected_bezout h
  let D := r*j-s*i
  have ha : D*a = (j*q-s*p)*m := by dsimp [D]; linear_combination j*hu-s*hv
  have hb : D*b = (r*p-i*q)*m := by dsimp [D]; linear_combination r*hv-i*hu
  have hd : (m:ℤ) ∣ D := by
    refine ⟨(j*q-s*p)*A+(r*p-i*q)*B+D*C, ?_⟩
    linear_combination -D*h1 + A*ha + B*hb
  have bound (u v : ℤ) (h₁ : u ∈ coords) (h₂ : v ∈ coords) : |u*v| ≤ 9 := by
    rw [abs_mul]
    exact mul_le_mul (abs_le.mpr (mem_coords.mp h₁)) (abs_le.mpr (mem_coords.mp h₂))
      (abs_nonneg _) (by decide : (0:ℤ) ≤ 3)
  have hab := abs_le.mp (bound r j hr hj)
  have hba := abs_le.mp (bound s i hs hi)
  have hD : |D| < (m:ℤ) := by dsimp [D]; rw [abs_lt]; omega
  have := Int.eq_zero_of_abs_lt_dvd hd hD
  dsimp [D] at this
  omega

/-- Normalize the triple including the integer quotient of the signed relation. -/
private theorem primitiveTriple {i j p : ℤ} (hne : i ≠ 0 ∨ j ≠ 0) :
    ∃ (k : ℕ) (r s q x y z : ℤ), 0 < k ∧
      i = k*r ∧ j = k*s ∧ p = k*q ∧ x*r+y*s+z*q=1 := by
  obtain ⟨g,u,v,hg,huv,hi,hj⟩ := Int.exists_gcd_one' (Int.gcd_pos_iff.mpr hne)
  obtain ⟨k,d,q,hk,hdq,hg',hp⟩ :=
    Int.exists_gcd_one' (Int.gcd_pos_of_ne_zero_left p (show (g:ℤ) ≠ 0 by omega))
  have h₁ := Int.gcd_eq_gcd_ab u v
  have h₂ := Int.gcd_eq_gcd_ab d q
  rw [huv] at h₁
  rw [hdq] at h₂
  refine ⟨k,u*d,v*d,q,Int.gcdA u v * Int.gcdA d q,Int.gcdB u v * Int.gcdA d q,
    Int.gcdB d q,hk,?_,?_,?_,?_⟩
  · rw [hi,hg']; ring
  · rw [hj,hg']; ring
  · rw [hp]; ring
  · push_cast at h₁ h₂
    linear_combination -(d*Int.gcdA d q)*h₁-h₂

/-- Every relation on this rational line is an integer multiple in the relation lattice. -/
theorem signedMultiple {a b m r s q x y z i j p : ℤ} (hm : m ≠ 0)
    (hu : r*a+s*b=q*m) (hprim : x*r+y*s+z*q=1)
    (hv : i*a+j*b=p*m) (hc : r*j=s*i) :
    ∃ t : ℤ, i=t*r ∧ j=t*s ∧ p=t*q := by
  have hrp : r*p=q*i := by
    apply mul_right_cancel₀ hm
    linear_combination i*hu-r*hv+b*hc
  have hsp : s*p=q*j := by
    apply mul_right_cancel₀ hm
    linear_combination j*hu-s*hv-a*hc
  refine ⟨x*i+y*j+z*p,?_,?_,?_⟩
  · linear_combination -i*hprim-y*hc-z*hrp
  · linear_combination -j*hprim+x*hc-z*hsp
  · linear_combination -p*hprim+x*hrp+y*hsp

theorem generator {m a b : ℕ} (h : Valid m a b) (hm : 18 < m)
    {i j p : ℤ} (hi : i ∈ coords) (hj : j ∈ coords) (hne : i ≠ 0 ∨ j ≠ 0)
    (hp : i*a+j*b=p*m) :
    ∃ r s q : ℤ, r ∈ coords ∧ s ∈ coords ∧ (r ≠ 0 ∨ s ≠ 0) ∧
      r*a+s*b=q*m ∧
      (∀ i' j' p' : ℤ, i'*a+j'*b=p'*m → r*j'=s*i' →
        ∃ t : ℤ, i'=t*r ∧ j'=t*s ∧ p'=t*q) ∧ ∀ i' ∈ coords, ∀ j' ∈ coords, ∀ p' : ℤ,
      i'*a+j'*b=p'*m → ∃ t : ℤ, i'=t*r ∧ j'=t*s ∧ p'=t*q := by
  obtain ⟨k,r,s,q,x,y,z,hk,hir,hjs,hpq,hprim⟩ := primitiveTriple (p := p) hne
  have hk' : (0:ℤ) < k := by exact_mod_cast hk
  have shrink (f u : ℤ) (hf : f ∈ coords) (H : f=k*u) : u ∈ coords := by
    have hbd := abs_le.mpr (mem_coords.mp hf)
    rw [H,abs_mul,abs_of_pos hk'] at hbd
    apply mem_coords.mpr; apply abs_le.mp
    nlinarith [mul_nonneg (show (0:ℤ) ≤ k-1 by omega) (abs_nonneg u)]
  have hr := shrink _ _ hi hir
  have hs := shrink _ _ hj hjs
  have hu : r*a+s*b=q*m := by
    apply mul_left_cancel₀ hk'.ne'
    linear_combination hp + (a:ℤ)*(-hir) + (b:ℤ)*(-hjs) + (m:ℤ)*hpq
  refine ⟨r,s,q,hr,hs,?_,hu,?_,?_⟩
  · contrapose! hne
    simp_all
  · intro i' j' p' hv hc
    exact signedMultiple (by omega) hu hprim hv hc
  · intro i' hi' j' hj' p' hv
    exact signedMultiple (by omega) hu hprim hv (shortDeterminant h hm hr hs hi' hj' hu hv)

end OddAverage
