import Mathlib.Data.Int.ModEq

namespace Families

def Valid (m a b : ℕ) := 0 < a ∧ a < b ∧ b < m ∧ (a.gcd b).gcd m = 1
def Sum (m a b : ℕ) := a + b = m
def Twice (m d e : ℕ) := (e : ℤ) ≡ 2*d [ZMOD 2*m] ∨ (e : ℤ) ≡ -(2*d) [ZMOD 2*m]
def Double (m a b : ℕ) := Twice m a b ∨ Twice m b a
def Quarter (m a b : ℕ) := 2*a = m ∨ 2*b = m

def delta {n} (x y : Fin n) : ℕ :=
  if x.val ≤ y.val then y.val-x.val else n+y.val-x.val

def circ (n : ℕ) (steps : List ℕ) (x y : Fin n) : Bool :=
  let d := delta x y
  x != y && steps.any (fun s => d == s || d+s == n)

abbrev V (m : ℕ) := Fin (2*m)
def Adj (m a b : ℕ) (x y : V m) := circ (2*m) [a,b,m] x y = true
def height {m} (K : ℕ) (x : V m) : ℕ := K*x.val % (2*m)
def rank {m} (K : ℕ) (x : V m) := (height K x, x.val)
def Before {m} (K : ℕ) (x y : V m) :=
  (rank K x).1 < (rank K y).1 ∨
    ((rank K x).1 = (rank K y).1 ∧ (rank K x).2 < (rank K y).2)
theorem before_iff_lex {m K} (x y : V m) :
    Before K x y ↔ Prod.Lex (· < ·) (· < ·) (rank K x) (rank K y) := Prod.lex_def.symm

def Arc (m a b K : ℕ) (x y : V m) := Adj m a b x y ∧ Before K x y
def Path (m a b K l : ℕ) (f : ℕ → V m) :=
  ∀ i < l, Arc m a b K (f i) (f (i+1))
def Semi (m a b K : ℕ) :=
  (∀ l ≥ 1, ∀ f, Path m a b K l f → f 0 ≠ f l) ∧
  (∀ l ≥ 1, ∀ f, Path m a b K l f → Adj m a b (f 0) (f l) →
    ∀ i j, i < j → j ≤ l → Arc m a b K (f i) (f j))
def Goal (m a b : ℕ) := ∃ K < 2*m, Semi m a b K
def InBand (m K d : ℕ) :=
  let h := (K*d) % (2*m)
  2*m < 4*h ∧ 4*h < 3*(2*m)
def Band (m a b K : ℕ) := ∀ d ∈ [a,b,m], InBand m K d

theorem before_trans {m K} {x y z : V m} (h : Before K x y) (j : Before K y z) :
    Before K x z := by unfold Before at *; omega

theorem path_before {m a b K l f} (h : Path m a b K l f) {i j} (hij : i < j)
    (hj : j ≤ l) : Before K (f i) (f j) := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases he : i = j
    · subst i; exact (h j (by omega)).2
    · exact before_trans (ih (by omega) (by omega)) (h j (by omega)).2

theorem semi_of_chords {m a b K}
    (chords : ∀ l ≥ 1, ∀ f, Path m a b K l f → Adj m a b (f 0) (f l) →
      ∀ i j, i < j → j ≤ l → Adj m a b (f i) (f j)) : Semi m a b K := by
  constructor
  · intro l hl f hp he
    have hh := path_before hp (i := 0) (by omega : 0 < l) (by omega)
    rw [he] at hh
    simp [Before] at hh
  · intro l hl f hp he i j hij hj
    exact ⟨chords l hl f hp he i j hij hj, path_before hp hij hj⟩

theorem inBand_of_residue {m K d : ℕ} {r : ℤ}
    (hr : (K : ℤ)*d ≡ r [ZMOD 2*m]) (lo : 2*(m:ℤ) < 4*r) (hi : 4*r < 6*m) :
    InBand m K d := by
  have he := hr.eq
  rw [Int.emod_eq_of_lt (by omega : 0 ≤ r) (by omega : r < 2*(m:ℤ))] at he
  have hh : (((K*d) % (2*m) : ℕ) : ℤ) = r := by push_cast; exact he
  unfold InBand
  omega

end Families
