import Families.Edges

namespace Families

/-- In the open band, both signs of every edge have strictly positive height
    increments. Three successive edges already exceed the endpoint upper bound. -/
theorem semi_of_band {m a b K} (hv : Valid m a b) (hb : Band m a b K) : Semi m a b K := by
  obtain ⟨ha,hab,hbm,_⟩ := hv
  have bound {x y : V m} (adj : Adj m a b x y) (ord : Before K x y) :
      2*(m:ℤ) < 4*inc K x y ∧ 4*inc K x y < 6*m := by
    have forStep {d : ℕ} (hd : InBand m K d) (he : Signed (2*m) d (disp x y)) :
        2*(m:ℤ) < 4*inc K x y ∧ 4*inc K x y < 6*m := by
      let r : ℤ := ((K*d)%(2*m) : ℕ)
      obtain ⟨hl,hu⟩ := hd
      have hr : 2*(m:ℤ) < 4*r ∧ 4*r < 6*m := by dsimp [r]; omega
      have hk : (K:ℤ)*d ≡ r [ZMOD 2*m] := by dsimp [r]; push_cast; exact (Int.mod_modEq ..).symm
      rcases he with h|h
      · rw [inc_of_step ord h hk (by omega)]; exact hr
      · rw [inc_of_minus_step ord h hk (by omega)]; omega
    rcases ((adj_signed (by omega) (by omega) (by omega)).mp adj).2 with h|h|h
    · exact forStep (hb a (by simp)) h
    · exact forStep (hb b (by simp)) h
    · exact forStep (hb m (by simp)) h
  apply semi_of_chords
  intro l hl f hp endpt i j hij hj
  have small : l ≤ 2 := by
    by_contra! h
    have a0 := hp 0 (by omega)
    have a1 := hp 1 (by omega)
    have a2 := hp 2 (by omega)
    have h0 := (bound a0.1 a0.2).1
    have h1 := (bound a1.1 a1.2).1
    have h2 := (bound a2.1 a2.2).1
    have he := (bound endpt (path_before hp (i:=0) (by omega) (by omega))).2
    have h3 : 0 ≤ inc K (f 3) (f l) := by
      by_cases h3 : l=3
      · simp [inc,h3]
      · exact inc_nonneg (path_before hp (by omega) (by omega))
    simp only [inc,Nat.reduceAdd] at h0 h1 h2 he h3
    omega
  by_cases h : j=i+1
  · subst j; exact (hp i (by omega)).1
  · have hi : i=0 := by omega
    have hj' : j=l := by omega
    simpa [hi,hj'] using endpt

end Families
