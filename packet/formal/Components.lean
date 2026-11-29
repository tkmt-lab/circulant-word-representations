import HeightWord

namespace Circulant
open HeightWord

/-- An equality for one of the two signs of a jump, with at most one wrap. -/
private def Jump (n d x y : Nat) : Prop :=
  x + d = y ∨ x + d = y + n ∨ y + d = x ∨ y + d = x + n

private theorem five_jumps {m a b : Nat} (ha : 0 < a) (hab : a < b) (hb : b < m)
    (x y : Fin (2*m)) :
    Five m a b x y = true ↔
      Jump (2*m) a x y ∨ Jump (2*m) b x y ∨ Jump (2*m) m x y := by
  have hx := x.isLt
  have hy := y.isLt
  simp only [Five, circ, Bool.and_eq_true, bne_iff_ne, Fin.ext_iff,
    List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, beq_iff_eq, delta, Jump]
  split <;> omega

/-- Both coordinates in Euclidean division detect equality after a multiple of g is added. -/
private theorem offset {g : Nat} (hg : 0 < g) (x t y u : Nat) :
    x + t*g = y + u*g ↔ x%g = y%g ∧ x/g + t = y/g + u := by
  constructor
  · intro h
    exact ⟨by simpa only [Nat.add_mul_mod_self_right] using congrArg (· % g) h,
      by simpa only [Nat.add_mul_div_right _ _ hg] using congrArg (· / g) h⟩
  · rintro ⟨hr, hq⟩
    calc
      x + t*g = x%g + g*(x/g+t) := by
        rw [Nat.mul_add, ← Nat.add_assoc, Nat.mod_add_div, Nat.mul_comm g t]
      _ = y%g + g*(y/g+u) := by rw [hr, hq]
      _ = y + u*g := by
        rw [Nat.mul_add, ← Nat.add_assoc, Nat.mod_add_div, Nat.mul_comm g u]

private theorem scale_jump {g : Nat} (hg : 0 < g) (n d x y : Nat) :
    Jump (n*g) (d*g) x y ↔ x%g = y%g ∧ Jump n d (x/g) (y/g) := by
  have xy := offset hg x d y 0
  have yx := offset hg y d x 0
  simp only [Nat.zero_mul, Nat.add_zero] at xy yx
  simp only [Jump, xy, yx, offset hg]
  omega

/-- Division gives (v-r)/g on the residue class r. -/
private def project {m g : Nat} (hg : 0 < g) (v : Fin (2*(m*g))) : Fin (2*m) :=
  ⟨v.val/g, (Nat.div_lt_iff_lt_mul hg).2 (by simpa only [Nat.mul_assoc] using v.isLt)⟩

private theorem project_on_residue {m g r : Nat} (hg : 0 < g) (v : Fin (2*(m*g)))
    (h : v.val%g = r) : (project hg v).val = (v.val-r)/g := by
  have eq := Nat.mod_add_div v.val g
  rw [h] at eq
  have sub : v.val-r = g*(v.val/g) := by omega
  exact (sub ▸ Nat.mul_div_cancel_left _ hg).symm

private theorem scale_edges {m a b g : Nat} (hg : 0 < g) (valid : Valid m a b)
    (x y : Fin (2*(m*g))) :
    Five (m*g) (a*g) (b*g) x y = true ↔ x.val%g = y.val%g ∧
      Five m a b (project hg x) (project hg y) = true := by
  obtain ⟨ha, hab, hb, _⟩ := valid
  rw [five_jumps (Nat.mul_pos ha hg) (Nat.mul_lt_mul_of_pos_right hab hg)
      (Nat.mul_lt_mul_of_pos_right hb hg),
    five_jumps ha hab hb]
  simp only [← Nat.mul_assoc 2 m g, scale_jump hg, project]
  simp only [and_or_left]

private theorem five_symm {m a b : Nat} (v : Valid m a b) (x y : Fin (2*m))
    (edge : Five m a b x y = true) : Five m a b y x = true := by
  rw [five_jumps v.1 v.2.1 v.2.2.1] at edge ⊢
  unfold Jump at *
  omega

/-- Pull the smaller multiplier order back on each residue class. -/
private theorem scaled_word {m a b g K : Nat} (hg : 0 < g) (valid : Valid m a b)
    (semi : Semi m a b K) : WR (Five (m*g) (a*g) (b*g)) := by
  let q := @project m g hg
  let D (x y : Fin (2*(m*g))) := x.val%g = y.val%g ∧ Arc m a b K (q x) (q y)
  have mapped {l f} (path : Steps D l f) : Steps (Arc m a b K) l (q ∘ f) :=
    fun i hi => (path i hi).2
  have exclusive (x y) : D x y → ¬D y x := by
    intro xy yx
    have h := xy.2.2
    have h' := yx.2.2
    unfold Before Lex at h h'
    omega
  have oriented (x y) : Five (m*g) (a*g) (b*g) x y = true ↔
      (D x y ∧ ¬D y x) ∨ (D y x ∧ ¬D x y) := by
    rw [scale_edges hg valid]
    constructor
    · rintro ⟨same, edge⟩
      have ne : q x ≠ q y := by
        change Five m a b (q x) (q y) = true at edge
        intro e
        simp [e, Five, circ] at edge
      rcases rank_trichotomy K ne with lt | gt
      · have arc : D x y := ⟨same, edge, lt⟩
        exact Or.inl ⟨arc, exclusive x y arc⟩
      · have arc : D y x := ⟨same.symm, five_symm valid _ _ edge, gt⟩
        exact Or.inr ⟨arc, exclusive y x arc⟩
    · rintro (⟨⟨same, edge, _⟩, _⟩ | ⟨⟨same, edge, _⟩, _⟩)
      · exact ⟨same, edge⟩
      · exact ⟨same.symm, five_symm valid _ _ edge⟩
  apply HKP_to_word _ D
  · intro x y
    rw [oriented]
    exact ⟨Or.imp And.left And.left,
      Or.imp (fun h => ⟨h, exclusive _ _ h⟩) (fun h => ⟨h, exclusive _ _ h⟩)⟩
  · intro l f hl path closed
    exact semi.1 l (q ∘ f) hl (mapped path) (congrArg q closed)
  · intro l f hl path edge i j hij hj
    have same : (f i).val%g = (f j).val%g :=
      along (r := fun x y => x.val%g = y.val%g) (fun h h' => h.trans h')
        (fun h => h.1) path hij hj
    exact ⟨same, semi.2 l (q ∘ f) hl (mapped path)
      ((scale_edges hg valid _ _).1 edge).2 i j hij hj⟩

theorem five_of_components
    (connected : ∀ m a b : Nat, Valid m a b → ∃ K < 2*m, Semi m a b K)
    (m a b : Nat) (ha : 0 < a) (hab : a < b) (hb : b < m) : WR (Five m a b) := by
  let g := (a.gcd b).gcd m
  have hg : 0 < g := Nat.gcd_pos_of_pos_right _ (by omega)
  have dab : g ∣ a.gcd b := Nat.gcd_dvd_left _ _
  have da := Nat.dvd_trans dab (Nat.gcd_dvd_left a b)
  have db := Nat.dvd_trans dab (Nat.gcd_dvd_right a b)
  have dm : g ∣ m := Nat.gcd_dvd_right _ _
  have valid : Valid (m/g) (a/g) (b/g) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · apply Nat.lt_of_mul_lt_mul_right (a := g)
      simpa [Nat.div_mul_cancel da] using ha
    · apply Nat.lt_of_mul_lt_mul_right (a := g)
      simpa only [Nat.div_mul_cancel da, Nat.div_mul_cancel db] using hab
    · apply Nat.lt_of_mul_lt_mul_right (a := g)
      simpa only [Nat.div_mul_cancel db, Nat.div_mul_cancel dm] using hb
    · rw [Nat.gcd_div da db, Nat.gcd_div dab dm]
      exact Nat.div_self hg
  obtain ⟨K, _, semi⟩ := connected _ _ _ valid
  have done := scaled_word hg valid semi
  rw [Nat.div_mul_cancel dm, Nat.div_mul_cancel da, Nat.div_mul_cancel db] at done
  exact done

end Circulant
