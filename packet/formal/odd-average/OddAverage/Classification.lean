import OddAverage.Lattice

namespace OddAverage

open Finset

private theorem score_on_line {m a b r s q : ℤ} (hm : m ≠ 0) (hn : r ≠ 0 ∨ s ≠ 0)
    (hu : r*a+s*b=q*m)
    (hall : ∀ i ∈ coords, ∀ j ∈ coords, ∀ p : ℤ, i*a+j*b=p*m →
      ∃ t : ℤ, i=t*r ∧ j=t*s ∧ p=t*q) : score m a b = lineScore r s q := by
  unfold score lineScore mass
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro j hj
  congr 1
  change phase m (i*a+j*b) = lineFactor r s q i j
  by_cases h : m ∣ i*a+j*b
  · obtain ⟨p,hp⟩ := h
    rw [mul_comm m p] at hp
    obtain ⟨t,hi',hj',hp'⟩ := hall i hi j hj p hp
    have hd : m ∣ i*a+j*b := ⟨p, by rw [hp,mul_comm]⟩
    have ht : (if r=0 then j/s else i/r) = t := by
      by_cases hr : r=0
      · have hs : s ≠ 0 := hn.resolve_left (not_not.mpr hr)
        simp [hr,hj',Int.mul_ediv_cancel _ hs]
      · simp [hr,hi',Int.mul_ediv_cancel _ hr]
    rw [phase,if_pos hd,hp,Int.mul_ediv_cancel _ hm,lineFactor]
    simp only [ht,if_pos (And.intro hi' hj'),hp']
  · let t := if r=0 then j/s else i/r
    have hfail : ¬(i=t*r ∧ j=t*s) := by
      rintro ⟨h₁,h₂⟩
      apply h
      refine ⟨t*q,?_⟩
      rw [h₁,h₂]; linear_combination t*hu
    rw [phase,if_neg h]
    change 0 = if i=t*r ∧ j=t*s then _ else _
    rw [if_neg hfail]

private theorem exists_relation {m a b : ℤ} (h : score m a b ≤ 0) :
    ∃ i ∈ coords, ∃ j ∈ coords, (i ≠ 0 ∨ j ≠ 0) ∧ m ∣ i*a+j*b := by
  by_contra! hn
  have eq : score m a b = mass (fun i j => if i=0 ∧ j=0 then 1 else 0) := by
    unfold score mass
    apply sum_congr rfl
    intro i hi
    apply sum_congr rfl
    intro j hj
    by_cases hz : i=0 ∧ j=0
    · obtain ⟨rfl,rfl⟩ := hz
      simp [phase,paritySign]
    · have hd : ¬m ∣ i*a+j*b := by
        intro hd
        apply hz
        by_contra! hor
        exact hn i hi j hj (by tauto) hd
      simp [phase,hd,hz]
  have h0 : mass (fun i j => if i=0 ∧ j=0 then 1 else 0) = 24 := by decide
  omega

-- The finite part returns a signed equation. Impossible equations are discharged
-- using the strict bounds on a,b,m in the following lemma.
private def badTriples : List (ℤ × ℤ × ℤ) := [
  (-2,-1,-2),(-2,0,-1),(-2,1,0),(-1,-2,-2),(-1,-1,-1),(0,-2,-1),
  (0,2,1),(1,1,1),(1,2,2),(2,-1,0),(2,0,1),(2,1,2)]

private theorem slope_bounds {m a b : ℕ} (v : Valid m a b)
    {r s q : ℤ} (hne : r ≠ 0 ∨ s ≠ 0) (hq : r*a+s*b=q*m) :
    min 0 (min s (r+s)) < q ∧ q < max 0 (max s (r+s)) := by
  obtain ⟨ha,hab,hbm,_⟩ := v
  have ha' : (0:ℤ) < a := by exact_mod_cast ha
  have hb' : (0:ℤ) < (b:ℤ)-a := by omega
  have hm' : (0:ℤ) < (m:ℤ)-b := by omega
  have eq : (r+s-q)*a+(s-q)*((b:ℤ)-a)+(0-q)*((m:ℤ)-b)=0 := by linear_combination hq
  constructor
  · by_contra! H
    simp only [le_min_iff] at H
    have H₁ := mul_nonneg (sub_nonneg.mpr H.2.2) ha'.le
    have H₂ := mul_nonneg (sub_nonneg.mpr H.2.1) hb'.le
    have H₃ := mul_nonneg (sub_nonneg.mpr H.1) hm'.le
    have z₁ : r+s-q=0 := (mul_eq_zero.mp (show (r+s-q)*(a:ℤ)=0 by linarith)).resolve_right ha'.ne'
    have z₂ : s-q=0 := (mul_eq_zero.mp (show (s-q)*((b:ℤ)-a)=0 by linarith)).resolve_right hb'.ne'
    have z₃ : 0-q=0 := (mul_eq_zero.mp (show (0-q)*((m:ℤ)-b)=0 by linarith)).resolve_right hm'.ne'
    omega
  · by_contra! H
    simp only [max_le_iff] at H
    have H₁ := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr H.2.2) ha'.le
    have H₂ := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr H.2.1) hb'.le
    have H₃ := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr H.1) hm'.le
    have z₁ : r+s-q=0 := (mul_eq_zero.mp (show (r+s-q)*(a:ℤ)=0 by linarith)).resolve_right ha'.ne'
    have z₂ : s-q=0 := (mul_eq_zero.mp (show (s-q)*((b:ℤ)-a)=0 by linarith)).resolve_right hb'.ne'
    have z₃ : 0-q=0 := (mul_eq_zero.mp (show (0-q)*((m:ℤ)-b)=0 by linarith)).resolve_right hm'.ne'
    omega

set_option maxRecDepth 4096 in
private theorem badTable : ∀ i j : Fin 7, ∀ k : Fin 13,
    let r : ℤ := i.val-3
    let s : ℤ := j.val-3
    let q : ℤ := k.val-6
    min 0 (min s (r+s)) < q → q < max 0 (max s (r+s)) →
    table (min r.natAbs s.natAbs) (max r.natAbs s.natAbs) (q%2 == 0) ≤ 0 →
    (r,s,q) ∈ badTriples := by decide

theorem nonpositiveScore {m a b : ℕ} (v : Valid m a b) (hm : 18 < m)
    (h : score m a b ≤ 0) : Sum m a b ∨ Double m a b ∨ Quarter m a b := by
  obtain ⟨i,hi,j,hj,hne,p,hp⟩ := exists_relation h
  rw [mul_comm (m:ℤ) p] at hp
  obtain ⟨r,s,q,hr,hs,hn,hq,_,hall⟩ := generator v hm hi hj hne hp
  rw [score_on_line (by omega) hn hq hall,line_table hr hs hn] at h
  obtain ⟨hlo,hhi⟩ := slope_bounds v hn hq
  have h₁ := mem_coords.mp hr
  have h₂ := mem_coords.mp hs
  have h₃ : -6 ≤ q ∧ q ≤ 6 := by omega
  let R : Fin 7 := ⟨(r+3).toNat,by omega⟩
  let S : Fin 7 := ⟨(s+3).toNat,by omega⟩
  let Q : Fin 13 := ⟨(q+6).toNat,by omega⟩
  have er : (R.val:ℤ)-3 = r := by dsimp [R]; omega
  have es : (S.val:ℤ)-3 = s := by dsimp [S]; omega
  have eq : (Q.val:ℤ)-6 = q := by dsimp [Q]; omega
  have hb := badTable R S Q
  simp only [er,es,eq] at hb
  have mem := hb hlo hhi h
  simp only [badTriples,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
  rcases mem with h'|h'|h'|h'|h'|h'|h'|h'|h'|h'|h'|h' <;>
    obtain ⟨rfl,rfl,rfl⟩ := h' <;> norm_num at hq <;>
    simp only [Sum,Double,Quarter,Int.modEq_iff_dvd] <;>
    first
    | exact Or.inl (by omega)
    | exact Or.inr (Or.inr (by omega))
    | apply Or.inr; apply Or.inl
      first
      | exact Or.inl ⟨0,by omega⟩
      | exact Or.inr (Or.inl ⟨-1,by omega⟩)
      | exact Or.inr (Or.inr (Or.inl ⟨0,by omega⟩))
      | exact Or.inr (Or.inr (Or.inr ⟨-1,by omega⟩))

end OddAverage
