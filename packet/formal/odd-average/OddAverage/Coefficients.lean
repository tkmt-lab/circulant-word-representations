import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

namespace OddAverage

open Finset

def coords : Finset ℤ := {-3,-2,-1,0,1,2,3}

-- Coefficients of (2-z-z⁻¹)^j, indexed by signed exponent.
def B₂ (r : ℤ) : ℤ := match r.natAbs with
  | 0 => 6 | 1 => -4 | 2 => 1 | _ => 0
def B₃ (r : ℤ) : ℤ := match r.natAbs with
  | 0 => 20 | 1 => -15 | 2 => 6 | 3 => -1 | _ => 0
def w (r s : ℤ) := B₃ r*B₂ s + B₂ r*B₃ s - 6*B₂ r*B₂ s

def binomialCoeff (j : ℕ) (r : ℤ) : ℤ :=
  if r.natAbs ≤ j then (-1 : ℤ)^r.natAbs * (2*j).choose ((j:ℤ)+r).toNat else 0

theorem coefficient_binomial {r : ℤ} (hr : r ∈ coords) :
    B₂ r = binomialCoeff 2 r ∧ B₃ r = binomialCoeff 3 r := by
  simp only [coords,Finset.mem_insert,Finset.mem_singleton] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

def paritySign (q : ℤ) : ℤ := if q % 2 = 0 then 1 else -1
def phase (m t : ℤ) : ℤ := if m ∣ t then paritySign (t/m) else 0

def mass (factor : ℤ → ℤ → ℤ) := ∑ i ∈ coords, ∑ j ∈ coords, w i j * factor i j
def score (m a b : ℤ) := mass (fun r s => phase m (r*a+s*b))

-- For a given frequency, recover its only possible multiplier of (r,s).
def lineFactor (r s q i j : ℤ) : ℤ :=
  let t := if r = 0 then j / s else i / r
  if i = t*r ∧ j = t*s then paritySign (t*q) else 0
def lineScore (r s q : ℤ) := mass (lineFactor r s q)

def table (u v : ℕ) (evenPhase : Bool) : ℤ :=
  match u,v with
  | 0,1 => if evenPhase then 0 else 128
  | 0,2 => if evenPhase then 64 else -16
  | 0,3 => if evenPhase then 12 else 36
  | 1,1 => if evenPhase then 84 else -12
  | 1,2 => if evenPhase then -6 else 54
  | 1,3 => if evenPhase then 32 else 16
  | 2,2 => if evenPhase then 36 else 12
  | 2,3 => if evenPhase then 22 else 26
  | _,_ => 24

theorem mem_coords {i : ℤ} : i ∈ coords ↔ -3 ≤ i ∧ i ≤ 3 := by
  simp [coords]; omega

private theorem lineScore_mod (r s q : ℤ) : lineScore r s q = lineScore r s (q%2) := by
  unfold lineScore mass
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  simp only [lineFactor, paritySign, Int.mul_emod, Int.emod_emod]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem boundedTable : ∀ i j : Fin 7, ∀ k : Fin 2,
    let r : ℤ := i.val-3
    let s : ℤ := j.val-3
    (r ≠ 0 ∨ s ≠ 0) →
    lineScore r s k.val = table (min r.natAbs s.natAbs) (max r.natAbs s.natAbs) (k.val == 0) := by
  decide

theorem line_table {r s : ℤ} (hr : r ∈ coords) (hs : s ∈ coords) (hne : r ≠ 0 ∨ s ≠ 0)
    (q : ℤ) : lineScore r s q =
    table (min r.natAbs s.natAbs) (max r.natAbs s.natAbs) (q % 2 == 0) := by
  obtain ⟨hrl,hru⟩ := mem_coords.mp hr
  obtain ⟨hsl,hsu⟩ := mem_coords.mp hs
  let i : Fin 7 := ⟨(r+3).toNat, by omega⟩
  let j : Fin 7 := ⟨(s+3).toNat, by omega⟩
  let k : Fin 2 := ⟨(q%2).toNat, by omega⟩
  have hi : (i.val:ℤ)-3 = r := by dsimp [i]; omega
  have hj : (j.val:ℤ)-3 = s := by dsimp [j]; omega
  have hk : (k.val:ℤ) = q%2 := by dsimp [k]; omega
  have hpar : (k.val == 0) = (q%2 == 0) := by
    by_cases h : q%2 = 0
    · simp [k,h]
    · simp [k,h]
      omega
  rw [lineScore_mod]
  simpa only [hi,hj,hk,hpar] using (boundedTable i j k (by simpa only [hi,hj] using hne))

end OddAverage
