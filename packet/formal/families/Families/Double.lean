import Families.Band
import Mathlib.Tactic.Ring.Basic

namespace Families

private theorem double_coprime {m d e : ℕ} (hc : (d.gcd e).gcd m = 1)
    (ht : Twice m d e) : d.Coprime m := by
  let g := d.gcd m
  have hd : g ∣ d := Nat.gcd_dvd_left ..
  have hm : g ∣ m := Nat.gcd_dvd_right ..
  have hdi : (g : ℤ) ∣ (d : ℤ) := by exact_mod_cast hd
  have hmi : (g : ℤ) ∣ (m : ℤ) := by exact_mod_cast hm
  have hg2 : (g : ℤ) ∣ 2*(m : ℤ) := dvd_mul_of_dvd_right hmi _
  have hz : (2*(d:ℤ)) ≡ 0 [ZMOD (g:ℤ)] :=
    (dvd_mul_of_dvd_right hdi 2).modEq_zero_int
  have he : (e:ℤ) ≡ 0 [ZMOD (g:ℤ)] := by
    rcases ht with h|h
    · exact (h.of_dvd hg2).trans hz
    · exact (h.of_dvd hg2).trans (by simpa using hz.neg)
  have he' : g ∣ e := by exact_mod_cast Int.modEq_zero_iff_dvd.mp he
  have h1 := Nat.dvd_gcd (Nat.dvd_gcd hd he') hm
  rw [hc] at h1
  exact Nat.dvd_one.mp h1

/-- Odd multipliers reach every residue with the parity of d. -/
theorem odd_lift {m d : ℕ} (hm : 0 < m) (hc : d.Coprime m) (r : ℤ)
    (par : r % 2 = (d:ℤ) % 2) :
    ∃ K < 2*m, (K:ℤ)*d ≡ r [ZMOD 2*m] ∧ (K:ℤ)*m ≡ m [ZMOD 2*m] ∧ K%2=1 := by
  obtain ⟨u, hu⟩ := Int.mod_coprime hc
  let t := (r-d)/2
  have ht : r = (d:ℤ) + 2*t := by dsimp [t]; omega
  obtain ⟨K, hK, hrep⟩ := Int.existsUnique_equiv_nat (1+2*t*u) (by omega : 0 < 2*(m:ℤ))
  refine ⟨K, by exact_mod_cast hK, ?_, ?_, ?_⟩
  · have hx := (hu.mul_left t).mul_left' (c := 2)
    calc
      (K:ℤ)*d ≡ (1+2*t*u)*d [ZMOD 2*m] := hrep.mul_right _
      _ = (d:ℤ) + 2*(t*(d*u)) := by ring1
      _ ≡ (d:ℤ) + 2*(t*1) [ZMOD 2*m] := hx.add_left _
      _ = r := by simpa using ht.symm
  · apply (hrep.mul_right _).trans
    apply Int.modEq_iff_add_fac.mpr
    exact ⟨-(t*u), by ring1⟩
  · have hp := (hrep.of_mul_right (m:ℤ)).eq
    have hmod : (1+2*t*u)%2 = 1 := by rw [mul_assoc]; omega
    rw [hmod] at hp
    omega

private theorem double_band {m d e : ℕ} (hm : 18 < m) (hc : (d.gcd e).gcd m = 1)
    (ht : Twice m d e) : ∃ K < 2*m, InBand m K d ∧ InBand m K e ∧ InBand m K m := by
  let s := (d:ℤ)%2
  let r := s + 2*((2*(m:ℤ)+3-3*s)/6)
  have near : -(3:ℤ) ≤ 3*r-2*m ∧ 3*r-2*m ≤ 3 := by dsimp [r,s]; omega
  obtain ⟨K,hK,hd,hmul,_⟩ := odd_lift (by omega) (double_coprime hc ht) r (by dsimp [r,s]; omega)
  refine ⟨K,hK,inBand_of_residue hd (by omega) (by omega), ?_,
    inBand_of_residue hmul (by omega) (by omega)⟩
  have hd2 : (K:ℤ)*(2*d) ≡ 2*r [ZMOD 2*m] := by
    rw [← mul_left_comm]; exact hd.mul_left _
  rcases ht with h|h
  · exact inBand_of_residue ((h.mul_left _).trans hd2) (by omega) (by omega)
  · have hneg := hd2.neg
    rw [← mul_neg] at hneg
    have lift : -(2*r) ≡ 2*(m:ℤ)-2*r [ZMOD 2*m] :=
      Int.modEq_iff_add_fac.mpr ⟨1, by ring1⟩
    exact inBand_of_residue (((h.mul_left _).trans hneg).trans lift) (by omega) (by omega)

theorem double_goal_of_band {m a b : ℕ} (hv : Valid m a b) (hm : 18 < m)
    (ht : Double m a b) (ofBand : ∀ K, Band m a b K → Semi m a b K) : Goal m a b := by
  obtain ⟨_,_,_,hc⟩ := hv
  rcases ht with hab|hba
  · obtain ⟨K,hK,ha,hb,hM⟩ := double_band hm hc hab
    exact ⟨K,hK,ofBand K (by simpa [Band] using And.intro ha (And.intro hb hM))⟩
  · rw [Nat.gcd_comm a b] at hc
    obtain ⟨K,hK,hb,ha,hM⟩ := double_band hm hc hba
    exact ⟨K,hK,ofBand K (by simpa [Band] using And.intro ha (And.intro hb hM))⟩

theorem double_goal {m a b : ℕ} (hv : Valid m a b) (hm : 18 < m)
    (ht : Double m a b) : Goal m a b :=
  double_goal_of_band hv hm ht (fun _ => semi_of_band hv)

end Families
