import SmallBase.Checker

namespace SmallBase

private abbrev Gap (n x y : Nat) := 4*x+n < 4*y ∧ 4*y < 4*x+3*n

private theorem gap_of_shift {n K x y s : Nat} (hn : n > 0)
    (hs : n < 4*(K*s % n) ∧ 4*(K*s % n) < 3*n)
    (shift : x+s = y ∨ x+s = n+y) :
    Gap n (K*x%n) (K*y%n) ∨ Gap n (K*y%n) (K*x%n) := by
  have modEq : (K*x+K*s)%n = K*y%n := by
    rw [←Nat.mul_add]
    rcases shift with h | h
    · rw [h]
    · simp [h, Nat.mul_add]
  rw [Nat.add_mod_eq_sub] at modEq
  have hx := Nat.mod_lt (K*x) hn
  have hd := Nat.mod_lt (K*s) hn
  unfold Gap
  split at modEq <;> omega

private theorem edge_gap {m a b K : Nat} {x y : Fin (2*m)}
    (hb : Band m a b K) (h : Adj m a b x y = true) :
    Gap (2*m) (rank m K x).1 (rank m K y).1 ∨
    Gap (2*m) (rank m K y).1 (rank m K x).1 := by
  obtain ⟨_, mem⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨s, hs, hd⟩ := List.any_eq_true.mp mem
  have bounds := hb s hs
  have hx := x.isLt
  have hy := y.isLt
  have hn : 0 < 2*m := by omega
  have eqs : (x.val+s = y.val ∨ x.val+s = 2*m+y.val) ∨
             (y.val+s = x.val ∨ y.val+s = 2*m+x.val) := by
    simp only [Bool.or_eq_true, beq_iff_eq, delta] at hd
    split at hd <;> omega
  rcases eqs with fwd | rev
  · exact gap_of_shift hn bounds fwd
  · exact (gap_of_shift hn bounds rev).symm

theorem band_sound {m a b K : Nat} (hb : Band m a b K) : Semi m a b K := by
  refine ⟨fun _ _ => acyclic, ?_⟩
  intro l f hl hp edge
  let H := fun t => (rank m K (f t)).1
  have gap (i : Nat) (hi : i < l) : Gap (2*m) (H i) (H (i+1)) := by
    have e := edge_gap hb (hp i hi).1
    have o := (hp i hi).2
    unfold lex at o
    dsimp [Gap, H] at *
    omega
  have mono (i : Nat) (d : Nat) (hd : i+d ≤ l) : H i ≤ H (i+d) := by
    induction d with
    | zero => exact Nat.le_refl _
    | succ d ih =>
      have h := (gap (i+d) (by omega)).1
      have ih' := ih (by omega)
      change H i ≤ H (i+d+1)
      omega
  have small : l ≤ 2 := by
    apply Classical.byContradiction
    intro big
    have h0 := (gap 0 (by omega)).1
    have h1 := (gap 1 (by omega)).1
    have h2 := (gap 2 (by omega)).1
    have h3 := mono 3 (l-3) (by omega)
    rw [show 3+(l-3) = l by omega] at h3
    have ends : Gap (2*m) (H 0) (H l) ∨ Gap (2*m) (H l) (H 0) := edge_gap hb edge
    unfold Gap at ends
    simp only [Nat.reduceAdd] at h0 h1 h2
    omega
  intro i j hij hj
  by_cases step : j = i+1
  · subst j; exact hp i (by omega)
  · have ei : i = 0 := by omega
    have ej : j = l := by omega
    subst i; subst j
    refine ⟨edge, Or.inl ?_⟩
    have h0 := (gap 0 (by omega)).1
    have h1 := mono 1 (l-1) (by omega)
    rw [show 1+(l-1) = l by omega] at h1
    change H 0 < H l
    simp only [Nat.reduceAdd] at h0
    omega

end SmallBase
