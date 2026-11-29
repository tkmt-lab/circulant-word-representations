import Std

namespace SmallBase

abbrev N (m : Nat) := 2*m

abbrev Sum (m a b : Nat) := a+b = m

def Double (m a b : Nat) :=
  let twice (x y : Nat) :=
    y % (2*m) = (2*x) % (2*m) ∨ (y+2*x) % (2*m) = 0
  twice a b ∨ twice b a

abbrev Quarter (m a b : Nat) := 2*a = m ∨ 2*b = m

abbrev Valid (m a b : Nat) :=
  0 < a ∧ a < b ∧ b < m ∧ Nat.gcd (Nat.gcd a b) m = 1

def delta {n : Nat} (x y : Fin n) : Nat :=
  if x.val ≤ y.val then y.val - x.val else n + y.val - x.val

def circ (n : Nat) (steps : List Nat) (x y : Fin n) : Bool :=
  let d := delta x y
  x != y && steps.any (fun s => d == s || d+s == n)

abbrev Adj (m a b : Nat) := circ (2*m) [a,b,m]

def rank (m K : Nat) (x : Fin (2*m)) := ((K*x.val) % (2*m), x.val)

def lex (r s : Nat × Nat) := r.1 < s.1 ∨ (r.1 = s.1 ∧ r.2 < s.2)

instance (r s : Nat × Nat) : Decidable (lex r s) := inferInstanceAs
  (Decidable (_ ∨ (_ ∧ _)))

abbrev Arc (m a b K : Nat) (x y : Fin (2*m)) :=
  Adj m a b x y = true ∧ lex (rank m K x) (rank m K y)

abbrev Path (m a b K l : Nat) (f : Nat → Fin (2*m)) :=
  ∀ i, i < l → Arc m a b K (f i) (f (i+1))

def Semi (m a b K : Nat) :=
  (∀ l f, 1 ≤ l → Path m a b K l f → f 0 ≠ f l) ∧
  ∀ l f, 1 ≤ l → Path m a b K l f → Adj m a b (f 0) (f l) = true →
    ∀ i j, i < j → j ≤ l → Arc m a b K (f i) (f j)

abbrev Goal (m a b : Nat) := ∃ K : Nat, K < 2*m ∧ Semi m a b K

def Band (m a b K : Nat) :=
  ∀ d ∈ [a,b,m], let h := K*d % (2*m); 2*m < 4*h ∧ 4*h < 3*(2*m)

theorem acyclic {m a b K l f} (hl : 1 ≤ l) (hp : Path m a b K l f) :
    f 0 ≠ f l := by
  have inc : ∀ t, t < l → lex (rank m K (f 0)) (rank m K (f (t+1))) := by
    intro t
    induction t with
    | zero => intro _; exact (hp 0 hl).2
    | succ t ih =>
      intro ht
      have h := ih (by omega)
      have h' := (hp (t+1) ht).2
      unfold lex at *
      omega
  obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : l ≠ 0)
  have h := inc t (by omega)
  intro eq
  change lex (rank m K (f 0)) (rank m K (f t.succ)) at h
  rw [eq] at h
  unfold lex at h
  omega

section Search
variable {V : Type} (adj : V → V → Bool) (next : V → List V)

/-- Ancestors and current vertex are in reverse path order. The flag records
whether every pair seen so far is adjacent in the forward direction. -/
def walk (start : V) : Nat → V → List V → Bool → Bool
  | 0, _, _, _ => false
  | fuel+1, x, history, clean =>
    (!(adj start x) || clean) &&
    (next x).all (fun y => walk start fuel y (y :: history)
      (clean && history.all (fun v => adj v y)))

private theorem walk_sound (start : V) (l : Nat) (f : Nat → V)
    (hp : ∀ t, t < l → f (t+1) ∈ next (f t)) (endEdge : adj start (f l) = true)
    (fuel t : Nat) (history : List V) (clean : Bool) (ht : t ≤ l)
    (mem : ∀ i, i ≤ t → f i ∈ history)
    (pairs : clean = true → ∀ i j, i < j → j ≤ t → adj (f i) (f j) = true)
    (ok : walk adj next start fuel (f t) history clean = true) :
    ∀ i j, i < j → j ≤ l → adj (f i) (f j) = true := by
  induction fuel generalizing t history clean with
  | zero => contradiction
  | succ fuel ih =>
    obtain ⟨here, later⟩ := Bool.and_eq_true_iff.mp ok
    by_cases done : t = l
    · subst t
      exact pairs (by simpa [endEdge] using here)
    · have step := List.all_eq_true.mp later (f (t+1)) (hp t (by omega))
      apply ih (t+1) _ _ (by omega) _ _ step
      · intro i hi
        by_cases e : i = t+1
        · simp [e]
        · exact List.mem_cons_of_mem _ (mem i (by omega))
      · intro good i j hij hj
        obtain ⟨old, col⟩ := Bool.and_eq_true_iff.mp good
        by_cases e : j = t+1
        · subst j
          exact List.all_eq_true.mp col (f i) (mem i (by omega))
        · exact pairs old i j hij (by omega)
end Search

def vertices (m : Nat) := List.finRange (2*m)

def neighbors (m a b K : Nat) (x : Fin (2*m)) := (vertices m).filter
  (fun y => Adj m a b x y && decide (lex (rank m K x) (rank m K y)))

def check (m a b K : Nat) := (vertices m).all fun x =>
  walk (Adj m a b) (neighbors m a b K) x (2*m+1) x [x] true

theorem check_sound {m a b K} (ok : check m a b K = true) : Semi m a b K := by
  refine ⟨fun _ _ => acyclic, ?_⟩
  intro l f hl hp edge i j hij hj
  have memV (v : Fin (2*m)) : v ∈ vertices m := by simp [vertices, List.finRange, List.mem_ofFn]
  have atStart := List.all_eq_true.mp ok (f 0) (memV _)
  have step (t : Nat) (ht : t < l) : f (t+1) ∈ neighbors m a b K (f t) := by
    simp [neighbors, memV, (hp t ht).1, (hp t ht).2]
  refine ⟨walk_sound _ _ _ l f step edge _ 0 [f 0] true (by omega)
    (by intro i h; simp [show i = 0 by omega])
    (by intro _ i j h h'; omega) atStart i j hij hj, ?_⟩
  have inc (d : Nat) (hd : i+d+1 ≤ l) :
      lex (rank m K (f i)) (rank m K (f (i+d+1))) := by
    induction d with
    | zero => exact (hp i (by omega)).2
    | succ d ih =>
      have h := ih (by omega)
      have h' := (hp (i+d+1) (by omega)).2
      rw [show i+d.succ+1 = i+d+1+1 by omega]
      unfold lex at *
      omega
  have eq : j = i+(j-i-1)+1 := by omega
  exact eq ▸ inc (j-i-1) (by omega)

end SmallBase
