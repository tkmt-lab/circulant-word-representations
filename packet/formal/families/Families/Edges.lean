import Families.Core

namespace Families

abbrev disp {m} (x y : V m) : ℤ := (y.val : ℤ) - x.val
abbrev inc {m} (K : ℕ) (x y : V m) : ℤ := (height K y : ℤ) - height K x

theorem disp_mod {m} (x y : V m) : (delta x y : ℤ) ≡ disp x y [ZMOD 2*m] := by
  have hx := x.isLt
  have hy := y.isLt
  unfold delta
  split
  · apply Int.modEq_iff_add_fac.mpr
    exact ⟨0,by simp; dsimp [disp]; omega⟩
  · apply Int.modEq_iff_add_fac.mpr
    exact ⟨-1,by simp; dsimp [disp]; omega⟩

theorem delta_lt {m} (x y : V m) : delta x y < 2*m := by
  have := x.isLt
  have := y.isLt
  unfold delta; split <;> omega

def Signed (n d z : ℤ) := z ≡ d [ZMOD n] ∨ z ≡ -d [ZMOD n]

theorem unique_res {n x y : ℤ} (hx : 0 ≤ x ∧ x < n) (hy : 0 ≤ y ∧ y < n)
    (h : x ≡ y [ZMOD n]) : x = y := by
  simpa [Int.ModEq,Int.emod_eq_of_lt hx.1 hx.2,Int.emod_eq_of_lt hy.1 hy.2] using h

theorem neg_compl (n d : ℤ) : -d ≡ n-d [ZMOD n] :=
  Int.modEq_iff_add_fac.mpr ⟨1,by omega⟩

private theorem delta_step {m d : ℕ} {x y : V m} (hd : 0 < d ∧ d < 2*m) :
    (delta x y = d ∨ delta x y + d = 2*m) ↔ Signed (2*m) d (disp x y) := by
  have ht := disp_mod x y
  have hb := delta_lt x y
  constructor
  · rintro (he|he)
    · exact Or.inl (ht.symm.trans (by rw [he]))
    · refine Or.inr (ht.symm.trans ?_)
      apply Int.modEq_iff_add_fac.mpr
      exact ⟨-1,by simp; omega⟩
  · rintro (he|he)
    · have := unique_res (x := (delta x y:ℤ)) (by omega) (by omega) (ht.trans he)
      exact Or.inl (by omega)
    · have := unique_res (x := (delta x y:ℤ)) (by omega) (by omega)
          ((ht.trans he).trans (neg_compl _ _))
      exact Or.inr (by omega)

theorem adj_delta {m a b} (x y : V m) : Adj m a b x y ↔ x ≠ y ∧
    (delta x y=a ∨ delta x y+a=2*m ∨ delta x y=b ∨ delta x y+b=2*m ∨
    delta x y=m ∨ delta x y+m=2*m) := by simp [Adj,circ,or_assoc]

theorem adj_signed {m a b} {x y : V m} (ha : 0 < a ∧ a < 2*m) (hb : 0 < b ∧ b < 2*m)
    (hm : 0 < m) : Adj m a b x y ↔ x ≠ y ∧
      (Signed (2*m) a (disp x y) ∨ Signed (2*m) b (disp x y) ∨ Signed (2*m) m (disp x y)) := by
  simp [Adj,circ, List.any_cons, ← delta_step ha, ← delta_step hb,
    ← delta_step (d := m) (by omega : 0 < m ∧ m < 2*m), or_assoc]

theorem inc_mod {m K} (x y : V m) : inc K x y ≡ (K:ℤ)*disp x y [ZMOD 2*m] := by
  have H (v : V m) : (height K v : ℤ) ≡ (K:ℤ)*v.val [ZMOD 2*m] := by
    unfold height
    push_cast
    exact Int.mod_modEq ..
  unfold disp
  rw [Int.mul_sub]
  exact (H y).sub (H x)

theorem inc_lt {m K} (x y : V m) : inc K x y < 2*m := by
  have hx := x.isLt
  have hy := Nat.mod_lt (K*y.val) (by omega : 0 < 2*m)
  dsimp [inc,height]; omega

theorem inc_nonneg {m K} {x y : V m} (h : Before K x y) : 0 ≤ inc K x y := by
  simp only [Before, rank] at h
  dsimp [inc]; omega

theorem before_ne {m K} {x y : V m} (h : Before K x y) : x ≠ y := by
  rintro rfl
  simp [Before] at h

theorem inc_of_step {m K} {z r : ℤ} {x y : V m} (h : Before K x y)
    (hz : disp x y ≡ z [ZMOD 2*m]) (hk : (K:ℤ)*z ≡ r [ZMOD 2*m])
    (hr : 0 ≤ r ∧ r < 2*m) : inc K x y = r :=
  unique_res ⟨inc_nonneg h,inc_lt x y⟩ hr ((inc_mod x y).trans ((hz.mul_left K).trans hk))

theorem inc_of_minus_step {m K} {z c : ℤ} {x y : V m} (h : Before K x y)
    (hz : disp x y ≡ -z [ZMOD 2*m]) (hk : (K:ℤ)*z ≡ c [ZMOD 2*m])
    (hc : 0 < c ∧ c < 2*m) : inc K x y = 2*m-c := by
  apply inc_of_step h hz _ (by omega)
  rw [Int.mul_neg]
  exact hk.neg.trans (neg_compl _ _)

/-- With the input bounds, signed double residues have these two ordinary representatives. -/
theorem twice_iff {m d e : ℕ} (hd : 0<d ∧ d<m) (he : 0<e ∧ e<m) :
    Twice m d e ↔ e = 2*d ∨ e+2*d = 2*m := by
  constructor
  · rintro (h|h)
    · have := unique_res (by omega : 0 ≤ (e:ℤ) ∧ (e:ℤ) < 2*m) (by omega) h
      exact Or.inl (by omega)
    · have := unique_res (by omega : 0 ≤ (e:ℤ) ∧ (e:ℤ) < 2*m) (by omega)
        (h.trans (neg_compl _ _))
      exact Or.inr (by omega)
  · rintro (h|h)
    · exact Or.inl (by rw [h]; push_cast; rfl)
    · exact Or.inr (Int.modEq_iff_add_fac.mpr ⟨-1,by omega⟩)

end Families
