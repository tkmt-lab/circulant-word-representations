import Families.Edges
import Families.Walk

namespace Families

/-- Lift a residue within a prescribed number of consecutive periods. -/
theorem lifts {q z r L : ℤ} (hq : 0 < q) (hz : 0 ≤ z ∧ z < L*q)
    (hr : 0 ≤ r ∧ r < q) (hc : z ≡ r [ZMOD q]) :
    ∃ k : ℤ, 0 ≤ k ∧ k < L ∧ z = r + k*q := by
  obtain ⟨k,hk⟩ := Int.modEq_iff_add_fac.mp hc.symm
  refine ⟨k,?_,?_,by rw [mul_comm]; exact hk⟩
  · by_contra! hh
    have := mul_le_mul_of_nonneg_left (show k ≤ -1 by omega) hq.le
    linarith
  · by_contra! hh
    have := mul_le_mul_of_nonneg_right hh hq.le
    linarith

private theorem sum_adj {m a b} (hv : Valid m a b) (hs : Sum m a b) {x y : V m} :
    Adj m a b x y ↔ x ≠ y ∧ Near m a (disp x y) := by
  obtain ⟨ha,hab,hb,_⟩ := hv
  change a+b=m at hs
  let z := delta x y
  have hz : z < 2*m := delta_lt x y
  have hd : (z:ℤ) ≡ disp x y [ZMOD (m:ℤ)] := (disp_mod x y).of_mul_left 2
  have hbool : Adj m a b x y ↔ x ≠ y ∧
      (z=a ∨ z+a=2*m ∨ z=b ∨ z+b=2*m ∨ z=m ∨ z+m=2*m) := by
    simp [Adj,circ,z,or_assoc]
  rw [hbool]
  constructor
  · rintro ⟨hne,h⟩
    refine ⟨hne,?_⟩
    rcases h with h|h|h|h|h|h
    · exact Or.inr (Or.inl (hd.symm.trans (by rw [h])))
    · exact Or.inr (Or.inr (hd.symm.trans (Int.modEq_iff_add_fac.mpr ⟨-2,by omega⟩)))
    · exact Or.inr (Or.inr (hd.symm.trans (Int.modEq_iff_add_fac.mpr ⟨-1,by omega⟩)))
    · exact Or.inr (Or.inl (hd.symm.trans (Int.modEq_iff_add_fac.mpr ⟨-1,by omega⟩)))
    · exact Or.inl (hd.symm.trans (Int.modEq_iff_add_fac.mpr ⟨-1,by omega⟩))
    · exact Or.inl (hd.symm.trans (Int.modEq_iff_add_fac.mpr ⟨-1,by omega⟩))
  · rintro ⟨hne,h⟩
    refine ⟨hne,?_⟩
    have hn : z ≠ 0 := by
      intro he
      apply hne
      apply Fin.ext
      dsimp [z,delta] at he
      split at he <;> have := x.isLt <;> omega
    have casesLift (r : ℤ) (hr : 0 ≤ r ∧ r < m) (he : (z:ℤ) ≡ r [ZMOD (m:ℤ)]) :
        (z:ℤ) = r ∨ (z:ℤ) = r+m := by
      obtain ⟨k,hl,hu,hk⟩ := lifts (L := 2) (by omega) (by omega) hr he
      have : k=0 ∨ k=1 := by omega
      rcases this with rfl|rfl <;> simp at hk <;> omega
    rcases h with h|h|h
    · have := casesLift 0 (by omega) (hd.trans h); omega
    · have := casesLift a (by omega) (hd.trans h); omega
    · have := casesLift ((m:ℤ)-a) (by omega) ((hd.trans h).trans (neg_compl _ _))
      omega

private theorem sum_coprime {m a b} (hv : Valid m a b) (hs : Sum m a b) : a.Coprime m := by
  let g := a.gcd m
  have hga : g ∣ a := Nat.gcd_dvd_left ..
  have hgm : g ∣ m := Nat.gcd_dvd_right ..
  have hgb : g ∣ b := (Nat.dvd_add_iff_right hga).mpr (by rwa [show a+b=m from hs])
  have h1 := Nat.dvd_gcd (Nat.dvd_gcd hga hgb) hgm
  rw [hv.2.2.2] at h1
  exact Nat.dvd_one.mp h1

theorem sum_multiplier {m a b} (hv : Valid m a b) (hs : Sum m a b) :
    ∃ j < m, (j:ℤ)*a ≡ 2 [ZMOD (m:ℤ)] := by
  have ha := sum_coprime hv hs
  have hm : 0 < m := by obtain ⟨_,_,_,_⟩ := hv; omega
  obtain ⟨u,hu⟩ := Int.mod_coprime ha
  obtain ⟨j,hj,he⟩ := Int.existsUnique_equiv_nat (2*u) (by omega : 0 < (m:ℤ))
  refine ⟨j,by omega,(he.mul_right _).trans ?_⟩
  rw [mul_assoc,mul_comm u]
  simpa using hu.mul_left 2

theorem sum_semi {m a b j : ℕ} (hv : Valid m a b) (hm : 18 < m) (hs : Sum m a b)
    (hja : (j:ℤ)*a ≡ 2 [ZMOD (m:ℤ)]) : Semi m a b (2*j) := by
  let K := 2*j
  have hK : (K:ℤ) = 2*(j:ℤ) := by dsimp [K]; push_cast; rfl
  have mulHeight {x y : V m} {z : ℤ} (h : disp x y ≡ z [ZMOD (m:ℤ)]) :
      inc K x y ≡ 2*((j:ℤ)*z) [ZMOD 2*m] := by
    apply (inc_mod x y).trans
    rw [hK,mul_assoc]
    exact (h.mul_left j).mul_left'
  have cost {x y : V m} (h : Before K x y) {z : ℤ} (hh : inc K x y ≡ z [ZMOD 2*m])
      (hz : 0 ≤ z ∧ z < 2*m) : inc K x y = z := unique_res ⟨inc_nonneg h,inc_lt x y⟩ hz hh
  have step (x y : V m) (ar : Arc m a b K x y) :
      Nonempty (Counts m a (2*m) 4 0 x.val y.val (height K x) (height K y) 1) := by
    rcases ((sum_adj hv hs).mp ar.1).2 with h|h|h
    · exact ⟨Counts.inner h (inc_nonneg ar.2)⟩
    · have he := (mulHeight h).trans (hja.mul_left' (c := 2))
      exact ⟨Counts.forward h (le_of_eq (cost ar.2 he (by omega)).symm)⟩
    · have he := mulHeight h
      rw [mul_neg,mul_neg] at he
      have hh := he.trans ((hja.mul_left' (c := 2)).neg.trans (neg_compl _ _))
      exact ⟨Counts.backward h (le_of_eq (cost ar.2 hh (by omega)).symm)⟩
  apply semi_of_chords
  intro l hl f hp endpt i k hik hkl
  obtain ⟨s,t,hp',hn'⟩ := extendCounts (fun x y ar => Classical.choice (step x y ar)) hp hik.le hkl
  have hc := sum_coprime hv hs
  have ht := t.at_most_one (by omega) (by omega) (inc_lt (K := K) _ _)
    (by constructor <;> nlinarith [sq_nonneg ((m:ℤ)-10)]) (Int.mod_coprime hc)
    (((sum_adj hv hs).mp endpt).2)
  apply (sum_adj hv hs).mpr
  refine ⟨before_ne (path_before hp hik hkl),?_⟩
  have opts : (s.pos=0 ∧ s.neg=0) ∨ (s.pos=1 ∧ s.neg=0) ∨ (s.pos=0 ∧ s.neg=1) := by
    have := s.pos_nonneg; have := s.neg_nonneg; omega
  rcases opts with ⟨h,g⟩|⟨h,g⟩|⟨h,g⟩
  · exact Or.inl (by simpa [h,g] using s.displacement)
  · exact Or.inr (Or.inl (by simpa [h,g] using s.displacement))
  · exact Or.inr (Or.inr (by simpa [h,g] using s.displacement))

theorem sum_goal {m a b : ℕ} (hv : Valid m a b) (hm : 18 < m) (hs : Sum m a b) :
    Goal m a b := by
  obtain ⟨j,hj,hja⟩ := sum_multiplier hv hs
  exact ⟨2*j,by omega,sum_semi hv hm hs hja⟩

/-- Height on the i-th quotient fibre, for any of its original labels. -/
theorem sum_fibre_height {m a j i : ℕ} {x : V m}
    (hj : (j:ℤ)*a ≡ 2 [ZMOD (m:ℤ)]) (hx : (x.val:ℤ) ≡ (i:ℤ)*a [ZMOD (m:ℤ)]) :
    height (2*j) x = (4*i)%(2*m) := by
  have h : (j:ℤ)*x.val ≡ 2*i [ZMOD (m:ℤ)] := by
    apply (hx.mul_left j).trans
    rw [mul_left_comm]
    simpa [mul_comm] using hj.mul_left i
  have he := (h.mul_left' (c:=2)).eq
  unfold height
  apply Int.ofNat_inj.mp
  push_cast
  convert he using 2 <;> ring1

def wraps (m : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => wraps m i + if (4*(i+1))%(2*m) < (4*i)%(2*m) then 1 else 0

theorem sum_two_wraps {m : ℕ} (hm : 18<m) : wraps m m = 2 := by
  have inv (i : ℕ) : (4*i)%(2*m) + (2*m)*wraps m i = 4*i := by
    induction i with
    | zero => simp [wraps]
    | succ i ih =>
      let r := (4*i)%(2*m)
      have hr : r < 2*m := Nat.mod_lt _ (by omega)
      have next : (4*(i+1))%(2*m) = (r+4)%(2*m) := by
        rw [Nat.mul_add,Nat.mul_one, Nat.mod_add_mod]
      simp only [wraps,next]
      change (r+4)%(2*m) + 2*m*(wraps m i + (if (r+4)%(2*m)<r then 1 else 0)) = _
      change r + 2*m*wraps m i = 4*i at ih
      by_cases h : r+4 < 2*m
      · rw [Nat.mod_eq_of_lt h,if_neg (by omega)]
        simp only [Nat.add_zero]
        omega
      · rw [Nat.mod_eq_sub_mod (by omega : 2*m ≤ r+4),
            Nat.mod_eq_of_lt (by omega : r+4-2*m < 2*m),if_pos (by omega), Nat.mul_add]
        omega
  have h := inv m
  have he : 4*m = 2*m*2 := by omega
  rw [he,Nat.mul_mod_right,Nat.zero_add] at h
  exact Nat.eq_of_mul_eq_mul_left (by omega) h

end Families
