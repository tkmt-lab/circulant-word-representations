import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Int.ModEq

namespace OddAverage

abbrev Valid (m a b : ℕ) : Prop := 0 < a ∧ a < b ∧ b < m ∧ (a.gcd b).gcd m = 1

def InBand (m d K : ℕ) : Prop :=
  let h := K*d % (2*m)
  2*m < 4*h ∧ 4*h < 3*(2*m)

def Band (m a b K : ℕ) : Prop := ∀ d ∈ [a,b,m], InBand m d K

abbrev Sum (m a b : ℕ) : Prop := a+b=m
abbrev Double (m a b : ℕ) : Prop :=
  (a : ℤ) ≡ 2*b [ZMOD (2*(m:ℤ))] ∨ (a : ℤ) ≡ -(2*b) [ZMOD (2*(m:ℤ))] ∨
  (b : ℤ) ≡ 2*a [ZMOD (2*(m:ℤ))] ∨ (b : ℤ) ≡ -(2*a) [ZMOD (2*(m:ℤ))]
abbrev Quarter (m a b : ℕ) : Prop := 2*a=m ∨ 2*b=m

theorem double_iff_residues (m a b : ℕ) : Double m a b ↔
    a%(2*m) = 2*b%(2*m) ∨ (a+2*b)%(2*m) = 0 ∨
    b%(2*m) = 2*a%(2*m) ∨ (b+2*a)%(2*m) = 0 := by
  have pos (n x y : ℕ) : (x:ℤ) ≡ y [ZMOD n] ↔ x%n=y%n := Int.natCast_modEq_iff
  have neg (n x y : ℕ) : (x:ℤ) ≡ -(y:ℤ) [ZMOD n] ↔ (x+y)%n=0 := by
    rw [Int.modEq_iff_dvd,← Nat.dvd_iff_mod_eq_zero,← Int.natCast_dvd_natCast,
      Int.natCast_add,show -(y:ℤ)-x = -(x+y) by omega,Int.dvd_neg]
  simpa only [Double,Nat.cast_mul,Nat.cast_ofNat] using
    (or_congr (pos (2*m) a (2*b)) (or_congr (neg (2*m) a (2*b))
      (or_congr (pos (2*m) b (2*a)) (neg (2*m) b (2*a)))))

def delta {n} (x y : Fin n) : ℕ :=
  if x.val ≤ y.val then y.val-x.val else n+y.val-x.val

def circ (n : ℕ) (steps : List ℕ) (x y : Fin n) : Bool :=
  let d := delta x y
  x != y && steps.any (fun s => d == s || d+s == n)

def rank {m : ℕ} (K : ℕ) (x : Fin (2*m)) := (K*x.val % (2*m), x.val)

def Arc (m a b K : ℕ) (x y : Fin (2*m)) : Prop :=
  circ (2*m) [a,b,m] x y = true ∧
    ((rank K x).1 < (rank K y).1 ∨
      (rank K x).1 = (rank K y).1 ∧ (rank K x).2 < (rank K y).2)

def Semi (m a b K : ℕ) : Prop :=
  ∀ (l : ℕ) (f : ℕ → Fin (2*m)), 1 ≤ l →
    (∀ i < l, Arc m a b K (f i) (f (i+1))) →
    f 0 ≠ f l ∧ (circ (2*m) [a,b,m] (f 0) (f l) = true →
      ∀ i j, i < j → j ≤ l → Arc m a b K (f i) (f j))

def Goal (m a b : ℕ) := ∃ K : ℕ, K < 2*m ∧ Semi m a b K

end OddAverage
