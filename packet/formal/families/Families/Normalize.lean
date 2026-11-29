import Families.Core

namespace Families

private theorem four_coprime {n : ℕ} (h : n%2=1) : Nat.Coprime 4 n := by
  have h2 : Nat.Coprime 2 n := by
    change Nat.gcd 2 n = 1
    rw [Nat.gcd_rec, h]; decide
  exact Nat.coprime_mul_iff_left.mpr ⟨h2,h2⟩

private theorem invNat {n d : ℕ} (hn : 0<n) (hd : d.Coprime n) :
    ∃ v : ℕ, v*d ≡ 1 [MOD n] := by
  obtain ⟨i,hi⟩ := Int.mod_coprime hd
  obtain ⟨v,_,hv⟩ := Int.existsUnique_equiv_nat i (by omega : 0<(n:ℤ))
  apply Exists.intro v
  apply Int.natCast_modEq_iff.mp
  push_cast
  rw [mul_comm] at hi
  exact (hv.mul_right _).trans hi

/-- Normalize the exterior generator and retain a unit on the original labels. -/
theorem quarter_unit {q d : ℕ} (hq : 0<q) (hd : d.Coprime q) :
    ∃ u g : ℕ, u.Coprime (4*q) ∧ (g=1 ∨ g=2 ∨ g=4) ∧ u*d ≡ g [MOD 4*q] := by
  by_cases odd : d%2=1
  · have h := Nat.coprime_mul_iff_right.mpr ⟨(four_coprime odd).symm,hd⟩
    obtain ⟨u,hu⟩ := invNat (n := 4*q) (by omega) h
    exact ⟨u,1,Nat.coprime_of_mul_modEq_one _ hu,Or.inl rfl,hu⟩
  · have hqo : q%2=1 := by
      by_contra hh
      have h2 := Nat.dvd_gcd (show 2 ∣ d by omega) (show 2 ∣ q by omega)
      rw [hd.gcd_eq_one] at h2
      omega
    let g := if d%4=0 then 4 else 2
    have hcases : g=2 ∨ g=4 := by dsimp [g]; split <;> omega
    have d4 : d ≡ g [MOD 4] := by unfold Nat.ModEq; dsimp [g]; split <;> omega
    have hg : g.Coprime q := by
      rcases hcases with h|h
      · rw [h]; change Nat.gcd 2 q=1; rw [Nat.gcd_rec,hqo]; decide
      · rw [h]; exact four_coprime hqo
    obtain ⟨v,hv⟩ := invNat hq hd
    let u := Nat.chineseRemainder (four_coprime hqo) 1 (g*v)
    have h4 := u.property.1
    have huq := u.property.2
    have hu4 : (u:ℕ).Coprime 4 := by change Nat.gcd _ _ = 1; rw [h4.gcd_eq]; decide
    have hcq : (u:ℕ).Coprime q := by
      change Nat.gcd _ _ = 1
      rw [huq.gcd_eq]
      exact Nat.coprime_mul_iff_left.mpr ⟨hg,Nat.coprime_of_mul_modEq_one _ hv⟩
    refine ⟨u,g,Nat.coprime_mul_iff_right.mpr ⟨hu4,hcq⟩,Or.inr hcases,?_⟩
    apply (Nat.modEq_and_modEq_iff_modEq_mul (four_coprime hqo)).mp
    constructor
    · simpa using h4.mul d4
    · apply (huq.mul_right d).trans
      rw [mul_assoc]
      simpa using hv.mul_left g

end Families
