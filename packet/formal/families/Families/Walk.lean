import Families.Core
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring.Basic

namespace Families

/-- Counts on an interval. The last inequality charges every fibre step a
    cost w (zero for the two-point fibres, one for the four-point fibres). -/
structure Counts (q d N c w : ℤ) (x y H J l : ℤ) where
  pos : ℤ
  neg : ℤ
  pos_nonneg : 0 ≤ pos
  neg_nonneg : 0 ≤ neg
  steps : pos + neg ≤ l
  displacement : y-x ≡ d*(pos-neg) [ZMOD q]
  cost : c*pos + (N-c)*neg + w*(l-pos-neg) ≤ J-H

namespace Counts

def zero {q d N c w x H} : Counts q d N c w x x H H 0 :=
  ⟨0,0,by omega,by omega,by omega,by simp,by simp⟩

def append {q d N c w x y z H I J l k}
    (s : Counts q d N c w x y H I l) (t : Counts q d N c w y z I J k) :
    Counts q d N c w x z H J (l+k) where
  pos := s.pos+t.pos
  neg := s.neg+t.neg
  pos_nonneg := add_nonneg s.pos_nonneg t.pos_nonneg
  neg_nonneg := add_nonneg s.neg_nonneg t.neg_nonneg
  steps := by linarith [s.steps,t.steps]
  displacement := by
    convert s.displacement.add t.displacement using 1 <;> ring1
  cost := by linarith [s.cost,t.cost]

def inner {q d N c w x y H J} (h : y-x ≡ 0 [ZMOD q]) (hc : w ≤ J-H) :
    Counts q d N c w x y H J 1 :=
  ⟨0,0,by omega,by omega,by omega,by simpa using h,by simpa using hc⟩

def forward {q d N c w x y H J} (h : y-x ≡ d [ZMOD q]) (hc : c ≤ J-H) :
    Counts q d N c w x y H J 1 :=
  ⟨1,0,by omega,by omega,by omega,by simpa using h,by simpa using hc⟩

def backward {q d N c w x y H J} (h : y-x ≡ -d [ZMOD q]) (hc : N-c ≤ J-H) :
    Counts q d N c w x y H J 1 :=
  ⟨0,1,by omega,by omega,by omega,by simpa using h,by simpa using hc⟩

end Counts

def Near (q d z : ℤ) := z ≡ 0 [ZMOD q] ∨ z ≡ d [ZMOD q] ∨ z ≡ -d [ZMOD q]

private theorem small_rep {q p k : ℤ} (hp : -q+1 < p ∧ p < q-1)
    (hk : -1 ≤ k ∧ k ≤ 1) (hc : p ≡ k [ZMOD q]) : p = k := by
  have h := hc.sub_right k
  by_cases hh : 0 ≤ p-k
  · have he := h.eq
    rw [Int.emod_eq_of_lt hh (by omega : p-k < q)] at he
    simp at he
    omega
  · have he := (hc.symm.sub_right p).eq
    rw [Int.emod_eq_of_lt (by omega : 0 ≤ k-p) (by omega : k-p < q)] at he
    simp at he
    omega

/-- Opposite exterior signs would consume a full circumference. Endpoint
    adjacency then leaves at most one exterior edge along the whole path. -/
theorem Counts.at_most_one {q d N c w x y H J l}
    (s : Counts q d N c w x y H J l) (hw : 0 ≤ w)
    (hc : 0 < c ∧ 0 < N-c) (hJ : J-H < N)
    (cut : N ≤ c*(q-1) ∧ N ≤ (N-c)*(q-1))
    (inv : ∃ u, d*u ≡ 1 [ZMOD q]) (endpt : Near q d (y-x)) :
    s.pos + s.neg ≤ 1 := by
  obtain ⟨u,hu⟩ := inv
  have hcost : c*s.pos + (N-c)*s.neg < N := by
    linarith [s.cost, mul_nonneg hw (show 0 ≤ l-s.pos-s.neg by linarith [s.steps])]
  have only : s.pos = 0 ∨ s.neg = 0 := by
    by_contra! hh
    have hp : 1 ≤ s.pos := by have := s.pos_nonneg; omega
    have hn : 1 ≤ s.neg := by have := s.neg_nonneg; omega
    nlinarith [mul_le_mul_of_nonneg_left hp hc.1.le, mul_le_mul_of_nonneg_left hn hc.2.le]
  have b1 : s.pos < q-1 := by
    by_contra! h
    linarith [mul_le_mul_of_nonneg_left h hc.1.le, mul_nonneg hc.2.le s.neg_nonneg, cut.1]
  have b2 : s.neg < q-1 := by
    by_contra! h
    linarith [mul_le_mul_of_nonneg_left h hc.2.le, mul_nonneg hc.1.le s.pos_nonneg, cut.2]
  have hrep : ∃ k : ℤ, (-1 ≤ k ∧ k ≤ 1) ∧ y-x ≡ d*k [ZMOD q] := by
    rcases endpt with h|h|h
    · exact ⟨0,by decide,by simpa using h⟩
    · exact ⟨1,by decide,by simpa using h⟩
    · exact ⟨-1,by decide,by simpa using h⟩
  obtain ⟨k,hk,he⟩ := hrep
  have hcancel (a : ℤ) : u*(d*a) ≡ a [ZMOD q] := by
    rw [← mul_assoc,mul_comm u d]
    simpa using hu.mul_right a
  have h := (hcancel _).symm.trans (((s.displacement.symm.trans he).mul_left u).trans (hcancel _))
  have hh := small_rep (p := s.pos-s.neg) (by have := s.pos_nonneg; have := s.neg_nonneg; omega) hk h
  omega

def pathCounts {m a b K l} {q d c w : ℤ} {f : ℕ → V m}
    (step : ∀ x y, Arc m a b K x y →
      Counts q d (2*m) c w x.val y.val (height K x) (height K y) 1)
    (hp : Path m a b K l f) (i n : ℕ) (hi : i+n ≤ l) :
    Counts q d (2*m) c w (f i).val (f (i+n)).val (height K (f i))
      (height K (f (i+n))) n := by
  induction n with
  | zero => exact Counts.zero
  | succ n ih =>
    exact (ih (by omega)).append (step _ _ (hp (i+n) (by omega)))

/-- A chosen subpath can be counted as part of a count of the entire path. -/
theorem extendCounts {m a b K l} {q d c w : ℤ} {f : ℕ → V m}
    (step : ∀ x y, Arc m a b K x y →
      Counts q d (2*m) c w x.val y.val (height K x) (height K y) 1)
    (hp : Path m a b K l f) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ l) :
    ∃ (s : Counts q d (2*m) c w (f i).val (f j).val (height K (f i)) (height K (f j)) (j-i : ℕ))
      (t : Counts q d (2*m) c w (f 0).val (f l).val (height K (f 0)) (height K (f l)) l),
      s.pos ≤ t.pos ∧ s.neg ≤ t.neg := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hij
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hj
  let pre := pathCounts step hp 0 i (by omega)
  let sub := pathCounts step hp i n (by omega)
  let post := pathCounts step hp (i+n) k (by omega)
  simp only [Nat.zero_add] at pre
  rw [show i+n-i=n by omega]
  push_cast
  refine ⟨sub,(pre.append sub).append post,?_,?_⟩
  · change sub.pos ≤ pre.pos+sub.pos+post.pos
    linarith [pre.pos_nonneg,post.pos_nonneg]
  · change sub.neg ≤ pre.neg+sub.neg+post.neg
    linarith [pre.neg_nonneg,post.neg_nonneg]

end Families
