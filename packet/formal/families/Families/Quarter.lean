import Families.Sum
import Families.Normalize

namespace Families

private theorem adj_swap {m a b} (x y : V m) : Adj m a b x y ↔ Adj m b a x y := by
  simp [Adj,circ,or_comm,or_left_comm,or_assoc]

private theorem goal_swap {m a b} (h : Goal m a b) : Goal m b a := by
  simpa only [Goal,Semi,Path,Arc,adj_swap (a := b) (b := a)] using h

private theorem quarter_clique {q d} (hq : 10 ≤ q) {x y : V (2*q)}
    (hne : x ≠ y) (hf : disp x y ≡ 0 [ZMOD (q:ℤ)]) : Adj (2*q) d q x y := by
  let z := delta x y
  have hz : z < 2*(2*q) := delta_lt x y
  have hN : (z:ℤ) ≡ disp x y [ZMOD 4*q] := by
    convert disp_mod x y using 1
    push_cast
    ring1
  have hd := (hN.of_mul_left 4).trans hf
  obtain ⟨k,hk0,hk4,hk⟩ := lifts (L := 4) (by omega) (by omega : 0 ≤ (z:ℤ) ∧ (z:ℤ) < 4*q)
      (by omega) hd
  have hn : z ≠ 0 := by
    intro he
    apply hne
    apply Fin.ext
    dsimp [z,delta] at he
    split at he <;> have := x.isLt <;> omega
  apply (adj_delta x y).mpr
  refine ⟨hne,?_⟩
  change z = d ∨ z + d = 2*(2*q) ∨ z = q ∨ z + q = 2*(2*q) ∨
    z = 2*q ∨ z + 2*q = 2*(2*q)
  have : k=0 ∨ k=1 ∨ k=2 ∨ k=3 := by omega
  rcases this with rfl|rfl|rfl|rfl <;> simp at hk <;> omega

/-- The path argument runs on the original labels. The normalization enters
    only through the odd multiplier and its exterior increment. -/
theorem quarter_semi_of_multiplier {q d g K : ℕ} (hq : 10 ≤ q)
    (hd : 0<d ∧ d<2*q) (hc : d.Coprime q) (hg : g=1 ∨ g=2 ∨ g=4)
    (hodd : K%2=1) (hmul : (K:ℤ)*d ≡ 5*(g:ℤ) [ZMOD 2*((2*q:ℕ):ℤ)]) :
    Semi (2*q) d q K := by
  let c : ℤ := 5*g
  have hext : (K:ℤ)*d ≡ c [ZMOD 2*((2*q:ℕ):ℤ)] := hmul
  have bounds : 5 ≤ c ∧ c ≤ 20 := by rcases hg with h|h|h <;> simp [c,h]
  have hn : (2*((2*q:ℕ):ℤ)) = 4*q := by push_cast; ring1
  have red {r z : ℤ} (h : z ≡ r [ZMOD 2*((2*q:ℕ):ℤ)]) : z ≡ r [ZMOD (q:ℤ)] := by
    rw [hn] at h
    exact h.of_mul_left 4
  have innerPos {x y : V (2*q)} (ar : Before K x y) {k : ℤ}
      (hk : k=1 ∨ k= -1 ∨ k=2 ∨ k= -2)
      (hs : disp x y ≡ k*q [ZMOD 2*((2*q:ℕ):ℤ)]) : 1 ≤ inc K x y := by
    have h0 := inc_nonneg ar
    by_contra! hh
    have hi : inc K x y = 0 := by omega
    have he := (inc_mod (K:=K) x y).trans (hs.mul_left K)
    rw [hi,hn] at he
    obtain ⟨t,ht⟩ := Int.modEq_iff_add_fac.mp he
    have hcancel : ((K:ℤ)*k)*(q:ℤ) = (4*t)*(q:ℤ) := by linarith only [ht]
    have heq := mul_right_cancel₀ (by omega : (q:ℤ) ≠ 0) hcancel
    rcases hk with h|h|h|h <;> rw [h] at heq <;> omega
  let Inner (x y : V (2*q)) := ∃ k : ℤ, (k=1 ∨ k= -1 ∨ k=2 ∨ k= -2) ∧
    disp x y ≡ k*q [ZMOD 2*((2*q:ℕ):ℤ)]
  have edge {x y : V (2*q)} (h : Adj (2*q) d q x y) :
      Signed (2*((2*q:ℕ):ℤ)) d (disp x y) ∨ Inner x y := by
    rcases ((adj_signed (by omega) (by omega) (by omega)).mp h).2 with h|h|h
    · exact Or.inl h
    · rcases h with h|h
      · exact Or.inr ⟨1,by decide,by simpa using h⟩
      · exact Or.inr ⟨-1,by decide,by simpa using h⟩
    · rcases h with h|h
      · exact Or.inr ⟨2,by decide,by simpa using h⟩
      · exact Or.inr ⟨-2,by decide,by simpa using h⟩
  have innerZero {x y : V (2*q)} {k : ℤ}
      (hs : disp x y ≡ k*q [ZMOD 2*((2*q:ℕ):ℤ)]) : disp x y ≡ 0 [ZMOD (q:ℤ)] :=
    (red hs).trans (dvd_mul_left _ _).modEq_zero_int
  have step (x y : V (2*q)) (ar : Arc (2*q) d q K x y) : Nonempty
      (Counts q d (2*((2*q:ℕ):ℤ)) c 1 x.val y.val (height K x) (height K y) 1) := by
    rcases edge ar.1 with (h|h)|⟨k,hk,hs⟩
    · exact ⟨Counts.forward (red h) (inc_of_step ar.2 h hext (by omega)).symm.le⟩
    · exact ⟨Counts.backward (red h) (inc_of_minus_step ar.2 h hext (by omega)).symm.le⟩
    · exact ⟨Counts.inner (innerZero hs) (innerPos ar.2 hk hs)⟩
  have cut : 2*((2*q:ℕ):ℤ) ≤ c*((q:ℤ)-1) ∧
      2*((2*q:ℕ):ℤ) ≤ (2*((2*q:ℕ):ℤ)-c)*((q:ℤ)-1) := by
    rw [hn]
    constructor
    · nlinarith [mul_nonneg (show 0 ≤ c-5 by omega) (show 0 ≤ (q:ℤ)-1 by omega)]
    · nlinarith [mul_nonneg (show 0 ≤ 4*(q:ℤ)-c-5 by omega) (show 0 ≤ (q:ℤ)-1 by omega)]
  apply semi_of_chords
  intro l hl f hp endpt i j hij hj
  obtain ⟨s,t,hp',hn'⟩ := extendCounts (fun x y h => Classical.choice (step x y h)) hp hij.le hj
  have endNear : Near q d (disp (f 0) (f l)) := by
    rcases edge endpt with (h|h)|⟨_,_,h⟩
    · exact Or.inr (Or.inl (red h))
    · exact Or.inr (Or.inr (red h))
    · exact Or.inl (innerZero h)
  obtain ⟨v,hv⟩ := Int.mod_coprime hc
  have one := t.at_most_one (by omega) (by omega)
    (inc_lt (K := K) _ _) cut ⟨v,hv⟩ endNear
  have cancel (r : ℤ) : v*((d:ℤ)*r) ≡ r [ZMOD (q:ℤ)] := by
    rw [←mul_assoc,mul_comm v]; simpa using hv.mul_right r
  have disj : (t.pos=0 ∧ t.neg=0) ∨ (t.pos=1 ∧ t.neg=0) ∨ (t.pos=0 ∧ t.neg=1) := by
    have := t.pos_nonneg; have := t.neg_nonneg; omega
  have short (r : ℤ) (hr : r=1 ∨ r= -1) (hdiff : t.pos-t.neg=r) :
      l=1 := by
    have signedEnd : disp (f 0) (f l) ≡ (d:ℤ)*r [ZMOD 2*((2*q:ℕ):ℤ)] := by
      have ht := t.displacement
      rw [hdiff] at ht
      have uniq {k : ℤ} (hk : -1 ≤ k ∧ k ≤ 1)
          (h : disp (f 0) (f l) ≡ (d:ℤ)*k [ZMOD (q:ℤ)]) : r=k := by
        have hh := (cancel r).symm.trans (((ht.symm.trans h).mul_left v).trans (cancel k))
        have he := (hh.add_right 1)
        have hu := unique_res (by omega : 0 ≤ r+1 ∧ r+1 < q) (by omega) he
        omega
      rcases edge endpt with (h|h)|⟨_,_,h⟩
      · have he := uniq (k:=1) (by decide) (by simpa using red h)
        simpa [he] using h
      · have he := uniq (k:= -1) (by decide) (by simpa using red h)
        simpa [he] using h
      · have he := uniq (k:=0) (by decide) (by simpa using innerZero h)
        omega
    have ord := path_before hp (i:=0) (by omega : 0<l) (by omega)
    have cost := t.cost
    rcases hr with rfl|rfl
    · have hh := inc_of_step ord (by simpa using signedEnd) hext (by omega)
      have pp : t.pos=1 ∧ t.neg=0 := by have := t.neg_nonneg; omega
      simp only [pp.1,pp.2,mul_one,mul_zero,add_zero,one_mul,sub_zero] at cost
      dsimp [inc] at hh
      omega
    · have hh := inc_of_minus_step ord (by simpa using signedEnd) hext (by omega)
      have pp : t.pos=0 ∧ t.neg=1 := by have := t.pos_nonneg; omega
      simp only [pp.1,pp.2,mul_one,mul_zero,zero_add,one_mul,sub_zero] at cost
      dsimp [inc] at hh
      omega
  rcases disj with ⟨p,n⟩|⟨p,n⟩|⟨p,n⟩
  · apply quarter_clique hq (before_ne (path_before hp hij hj))
    have ps : s.pos=0 := by have := s.pos_nonneg; omega
    have ns : s.neg=0 := by have := s.neg_nonneg; omega
    simpa [ps,ns] using s.displacement
  · have := short 1 (Or.inl rfl) (by omega)
    have hi : i=0 := by omega
    have hjl : j=l := by omega
    simpa [hi,hjl] using endpt
  · have := short (-1) (Or.inr rfl) (by omega)
    have hi : i=0 := by omega
    have hjl : j=l := by omega
    simpa [hi,hjl] using endpt

theorem quarter_normalized {q e : ℕ} (hq : 10 ≤ q) (he : e=1 ∨ e=2 ∨ e=4)
    (hc : e.Coprime q) : Semi (2*q) e q 5 := by
  apply quarter_semi_of_multiplier (g:=e) hq (by omega) hc he (by decide)
  rfl

/-- In particular the exterior difference two works for every odd q ≥ 10. -/
theorem quarter_two {q : ℕ} (hq : 10 ≤ q) (ho : q%2 = 1) : Semi (2*q) 2 q 5 := by
  apply quarter_normalized hq (Or.inr (Or.inl rfl))
  change Nat.gcd 2 q = 1
  rw [Nat.gcd_rec,ho]
  decide

private theorem quarter_impl {q d : ℕ} (hq : 10 ≤ q) (hd : 0<d ∧ d<2*q) (hc : d.Coprime q) :
    Goal (2*q) d q := by
  obtain ⟨u,g,hu,hg,hud⟩ := quarter_unit (by omega) hc
  let K := 5*u % (4*q)
  have hK : K < 4*q := Nat.mod_lt _ (by omega)
  have hodd : K%2=1 := by
    have h2 : 2 ∣ 4*q := by omega
    have hu2 := hu.coprime_dvd_right h2
    have ho : u%2=1 := by
      by_contra! hh
      have he := Nat.dvd_gcd (show 2 ∣ u by omega) (dvd_refl 2)
      rw [hu2.gcd_eq_one] at he
      omega
    have he := (Nat.mod_modEq (5*u) (4*q)).of_dvd h2
    change K%2 = (5*u)%2 at he
    omega
  have hext : (K:ℤ)*d ≡ 5*(g:ℤ) [ZMOD 2*((2*q:ℕ):ℤ)] := by
    have he : K*d ≡ 5*g [MOD 4*q] := ((Nat.mod_modEq (5*u) (4*q)).mul_right d).trans (by
      rw [mul_assoc]; exact hud.mul_left 5)
    have hz := Int.natCast_modEq_iff.mpr he
    push_cast at hz ⊢
    convert hz using 1
    ring1
  exact ⟨K,by omega,quarter_semi_of_multiplier hq hd hc hg hodd hext⟩

theorem quarter_goal {m a b : ℕ} (hv : Valid m a b) (hm : 18 < m) (h : Quarter m a b) :
    Goal m a b := by
  obtain ⟨ha,hab,hb,hg⟩ := hv
  rcases h with h|h
  · subst m
    have hd : a.gcd b ∣ 2*a := dvd_mul_of_dvd_right (Nat.gcd_dvd_left ..) _
    rw [Nat.gcd_eq_left hd] at hg
    exact goal_swap (quarter_impl (by omega) (by omega) (show b.Coprime a by rwa [Nat.Coprime,Nat.gcd_comm]))
  · subst m
    have hd : a.gcd b ∣ 2*b := dvd_mul_of_dvd_right (Nat.gcd_dvd_right ..) _
    rw [Nat.gcd_eq_left hd] at hg
    exact quarter_impl (by omega) (by omega) hg

end Families
