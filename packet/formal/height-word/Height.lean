import GraphBase

namespace HeightWord
open Circulant

abbrev Valid (m a b : Nat) := 0 < a ∧ a < b ∧ b < m ∧ Nat.gcd (Nat.gcd a b) m = 1
abbrev Five (m a b : Nat) := circ (2*m) [a,b,m]
def height (K : Nat) (v : Fin n) := K * v.val % n
def rank (K : Nat) (v : Fin n) := (height K v, v.val)
def Lex (p q : Nat × Nat) := p.1 < q.1 ∨ p.1 = q.1 ∧ p.2 < q.2
abbrev Before (K : Nat) (x y : Fin n) := Lex (rank K x) (rank K y)

abbrev Arc (m a b K : Nat) (x y : Fin (2*m)) :=
  Five m a b x y = true ∧ Before K x y

def Steps (D : V → V → Prop) (l : Nat) (f : Nat → V) :=
  ∀ i, i < l → D (f i) (f (i+1))
def Acyclic (D : V → V → Prop) :=
  ∀ l f, 0 < l → Steps D l f → f 0 ≠ f l
def ShortcutFree (G : Graph V) (D : V → V → Prop) :=
  ∀ l f, 0 < l → Steps D l f → G (f 0) (f l) = true →
    ∀ i j, i < j → j ≤ l → D (f i) (f j)
abbrev Semi (m a b K : Nat) := Acyclic (Arc m a b K) ∧ ShortcutFree (Five m a b) (Arc m a b K)
abbrev Goal (m a b : Nat) := ∃ K, K < 2*m ∧ Semi m a b K
abbrev Inside (n h : Nat) := n < 4*h ∧ 4*h < 3*n
abbrev Band (m a b K : Nat) := ∀ d ∈ [a,b,m], Inside (2*m) ((K*d)%(2*m))

abbrev Sum (m a b : Nat) := a+b = m
abbrev Double (m a b : Nat) :=
  let n := 2*m
  (2*a)%n = b%n ∨ (2*a+b)%n = 0 ∨ (2*b)%n = a%n ∨ (2*b+a)%n = 0
abbrev Quarter (m a b : Nat) := 2*a = m ∨ 2*b = m

theorem lex_iff_prodLex {p q : Nat × Nat} :
    Lex p q ↔ Prod.Lex Nat.lt Nat.lt p q := Prod.lex_def.symm

private theorem neg_residue {u v n : Nat} (pos : 0 < v) (lt : v < n) :
    (u+v)%n = 0 ↔ u%n = n-v := by
  have h := Nat.mod_add_mod_eq (a := u) (b := v) (c := n)
  rw [Nat.mod_eq_of_lt lt] at h
  have hu := Nat.mod_lt u (show 0 < n by omega)
  have hv := Nat.mod_lt (u+v) (show 0 < n by omega)
  split at h <;> omega

theorem double_iff_residues {m a b} (v : Valid m a b) :
    Double m a b ↔ (2*a)%(2*m) = b ∨ (2*a)%(2*m) = 2*m-b ∨
      (2*b)%(2*m) = a ∨ (2*b)%(2*m) = 2*m-a := by
  obtain ⟨ha, hab, hb, _⟩ := v
  have aLt : a < 2*m := by omega
  have bLt : b < 2*m := by omega
  simp only [Double, Nat.mod_eq_of_lt aLt, Nat.mod_eq_of_lt bLt,
    neg_residue ha aLt, neg_residue (show 0 < b by omega) bLt]

theorem along {D : V → V → Prop} {r : V → V → Prop}
    (trans : ∀ {x y z}, r x y → r y z → r x z)
    (inc : ∀ {x y}, D x y → r x y) {l f} (s : Steps D l f) {i j}
    (ij : i < j) (jl : j ≤ l) : r (f i) (f j) := by
  induction j with
  | zero => omega
  | succ j ih =>
    have hj := inc (s j (by omega))
    by_cases h : i = j
    · simpa [h] using hj
    · exact trans (ih (by omega) (by omega)) hj

theorem lex_acyclic {D : V → V → Prop} (key : V → Nat × Nat)
    (inc : ∀ {x y}, D x y → Lex (key x) (key y)) : Acyclic D := by
  intro l f pos s eq
  have trans {x y z : V} : Lex (key x) (key y) → Lex (key y) (key z) → Lex (key x) (key z) := by
    unfold Lex
    omega
  have h := along (D := D) (r := fun x y => Lex (key x) (key y)) trans inc s pos (Nat.le_refl l)
  rw [eq] at h
  simp [Lex] at h

theorem arc_acyclic (m a b K : Nat) : Acyclic (Arc m a b K) :=
  lex_acyclic (rank K) (fun h => h.2)

private theorem rotate_of_delta {x y : Fin n} {d : Nat}
    (e : delta x y = d ∨ delta x y + d = n) :
    (x.val + d) % n = y.val ∨ (y.val + d) % n = x.val := by
  have hx := x.isLt
  have hy := y.isLt
  unfold delta at e
  split at e <;> rcases e with e|e
  all_goals first
    | left; rw [show x.val + d = y.val by omega, Nat.mod_eq_of_lt hy]
    | left; rw [show x.val + d = y.val + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hy]
    | right; rw [show y.val + d = x.val by omega, Nat.mod_eq_of_lt hx]
    | right; rw [show y.val + d = x.val + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hx]

private theorem scaled_rotate {x y : Fin n} {d : Nat} (K : Nat)
    (e : (x.val + d) % n = y.val) :
    height K x + (K*d)%n = height K y ∨ height K x + (K*d)%n = height K y + n := by
  have h := congrArg (fun z => K*z % n) e
  change (K*((x.val+d)%n))%n = height K y at h
  rw [Nat.mul_mod_mod, Nat.mul_add] at h
  have splitSum := Nat.mod_add_mod_eq (a := K*x.val) (b := K*d) (c := n)
  rw [h] at splitSum
  unfold height at *
  split at splitSum <;> omega

theorem edge_gap {m a b K} (band : Band m a b K) {x y : Fin (2*m)}
    (adj : Five m a b x y = true) (up : height K x ≤ height K y) :
    Inside (2*m) (height K y - height K x) := by
  change (_ && List.any [a,b,m] _) = true at adj
  obtain ⟨_, hd⟩ := Bool.and_eq_true_iff.mp adj
  obtain ⟨d, mem, hd⟩ := List.any_eq_true.mp hd
  have diff : delta x y = d ∨ delta x y + d = 2*m := by simpa using hd
  have ⟨lo, hi⟩ := band d mem
  rcases rotate_of_delta diff with e|e
  · rcases scaled_rotate K e with h|h <;> constructor <;> omega
  · rcases scaled_rotate K e with h|h <;> constructor <;> omega

theorem long_path_no_edge {m a b K} (band : Band m a b K) {l f}
    (hl : 3 ≤ l) (s : Steps (Arc m a b K) l f) : Five m a b (f 0) (f l) ≠ true := by
  let h i := height K (f i)
  have up {x y} (arc : Arc m a b K x y) : height K x ≤ height K y := by
    rcases arc.2 with lt|⟨eq, _⟩
    · exact Nat.le_of_lt lt
    · exact Nat.le_of_eq eq
  have step (i) (hi : i < l) : 2*m < 4*(h (i+1) - h i) :=
    (edge_gap band (s i hi).1 (up (s i hi))).1
  have mono {i j} (ij : i < j) (jl : j ≤ l) : h i ≤ h j :=
    along (D := Arc m a b K) (r := fun x y => height K x ≤ height K y) Nat.le_trans up s ij jl
  have tail : h 3 ≤ h l := by
    rcases Nat.eq_or_lt_of_le hl with e|lt
    · exact e ▸ Nat.le_refl _
    · exact mono lt (by omega)
  intro adj
  have cap : 4*(h l - h 0) < 3*(2*m) := (edge_gap band adj (mono (by omega) (by omega))).2
  have h0 := step 0 (by omega)
  have h1 := step 1 (by omega)
  have h2 := step 2 (by omega)
  change 2*m < 4*(h 1 - h 0) at h0
  change 2*m < 4*(h 2 - h 1) at h1
  change 2*m < 4*(h 3 - h 2) at h2
  omega

theorem band_to_semi {m a b K : Nat} (band : Band m a b K) : Semi m a b K := by
  refine ⟨arc_acyclic m a b K, ?_⟩
  intro l f hl s adj i j hij hj
  have short : l < 3 := by
    exact Nat.lt_of_not_ge (fun h => long_path_no_edge band h s adj)
  by_cases e : j = i+1
  · exact e ▸ s i (by omega)
  · have ei : i = 0 := by omega
    have ej : j = l := by omega
    subst i
    subst j
    refine ⟨adj, along (D := Arc m a b K) (r := Before K) ?_ (fun arc => arc.2) s hl (by omega)⟩
    intro x y z
    change Lex _ _ → Lex _ _ → Lex _ _
    unfold Lex
    omega

end HeightWord
