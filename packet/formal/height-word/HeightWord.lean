import Order

namespace HeightWord
open Circulant

private theorem lex_trichotomy {key : V → Nat × Nat} (inj : ∀ {u v}, key u = key v → u = v)
    {x y : V} (ne : x ≠ y) : Lex (key x) (key y) ∨ Lex (key y) (key x) := by
  have h : ¬ ((key x).1 = (key y).1 ∧ (key x).2 = (key y).2) :=
    fun h => ne (inj (Prod.ext h.1 h.2))
  unfold Lex
  omega

/-- HKP Theorem 3, constructive direction for an enumerated graph equipped
    with a strict topological key. The constructed witness uses one block per vertex. -/
theorem hkp_of_key [DecidableEq V] {G : Graph V} {D : V → V → Prop}
    (vs : List V) (allV : ∀ x, x ∈ vs) (uniq : vs.Nodup)
    (key : V → Nat × Nat) (inj : ∀ {x y}, key x = key y → x = y)
    (inc : ∀ {x y}, D x y → Lex (key x) (key y))
    (orients : ∀ x y, G x y = true ↔ D x y ∨ D y x)
    (free : ShortcutFree G D) : WR G := by
  let base := vs.mergeSort (leKey key)
  let word p := block (groupOf D p) base
  refine ⟨_, concat_represents orients vs allV word ?_ ?_ ?_⟩
  · intro p
    exact mem_block (List.mem_mergeSort.mpr (allV p)) _
  · intro p x y arc
    have lt := inc arc
    have ne : x ≠ y := by rintro rfl; simp [Lex] at lt
    rw [show proj (word p) x y = _ from proj_block .., topo_pair key vs allV uniq ne lt]
    exact edge_schedule (fun a => (orients _ _).mpr (Or.inl a)) (lex_acyclic key inc) free p arc
  · intro p x ne no
    have ⟨gp, gx⟩ := nonedge_groups (D := D) p x ne
      (fun a => no ((orients p x).mpr (Or.inl a))) (fun a => no ((orients p x).mpr (Or.inr a)))
    have order : (proj base p x = [true,false] ∧ proj base x p = [false,true]) ∨
        (proj base p x = [false,true] ∧ proj base x p = [true,false]) := by
      rcases lex_trichotomy inj ne with h|h
      · have e := topo_pair key vs allV uniq ne h
        exact Or.inl ⟨e, by rw [project_swap ne, show proj base p x = _ from e]; rfl⟩
      · have e := topo_pair key vs allV uniq ne.symm h
        exact Or.inr ⟨by rw [project_swap ne.symm, show proj base x p = _ from e]; rfl, e⟩
    change BadPair (proj (block _ _) _ _) ∧ BadPair (proj (block _ _) _ _)
    rw [proj_block, proj_block, gp]
    rcases order with ⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;> rw [h₁,h₂] <;>
      rcases gx with h|h|h <;> rw [h] <;> constructor <;> intro b <;> cases b <;>
        intro alt <;> first
          | exact Bool.noConfusion alt.1
          | exact Bool.noConfusion alt.2.1
          | exact Bool.noConfusion alt.2.2.1
          | exact Bool.noConfusion alt.2.2.2.1

private theorem circ_symm {n} (s : List Nat) (x y : Fin n) :
    circ n s x y = true → circ n s y x = true := by
  intro h
  simp only [circ, Bool.and_eq_true, bne_iff_ne, List.any_eq_true, Bool.or_eq_true,
    beq_iff_eq] at h ⊢
  obtain ⟨ne, d, mem, diff⟩ := h
  refine ⟨ne.symm, d, mem, ?_⟩
  have neq : x.val ≠ y.val := fun e => ne (Fin.ext e)
  have hx := x.isLt
  have hy := y.isLt
  unfold delta at *
  split at diff <;> split <;> omega

private theorem rank_inj {x y : Fin n} (e : rank K x = rank K y) : x = y :=
  Fin.ext (congrArg Prod.snd e)

theorem rank_trichotomy (K : Nat) {x y : Fin n} (ne : x ≠ y) :
    Before K x y ∨ Before K y x := lex_trichotomy rank_inj ne

private theorem fin_vertices (x : Fin n) : x ∈ List.finRange n :=
  List.mem_ofFn.mpr ⟨x, rfl⟩

private theorem fin_unique (n : Nat) : (List.finRange n).Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj lt
  simp [Fin.ext_iff]
  omega

/-- Orientation-to-word direction of HKP Theorem 3 for a finite graph.
    The orientation equivalence gives symmetry; acyclicity excludes loops. -/
theorem HKP_to_word {n} (G : Graph (Fin n)) (D : Fin n → Fin n → Prop)
    (orients : ∀ x y, G x y = true ↔ D x y ∨ D y x)
    (acyc : Acyclic D) (free : ShortcutFree G D) : WR G := by
  classical
  let ancestors (v : Fin n) := (List.finRange n).filter (fun u => decide (Reaches D u v))
  let key (v : Fin n) := ((ancestors v).length, v.val)
  apply hkp_of_key (List.finRange n) fin_vertices (fin_unique n) key
    (fun e => Fin.ext (congrArg Prod.snd e)) _ orients free
  intro x y xy
  apply Or.inl
  change (ancestors x).length < (ancestors y).length
  have step := reaches_single xy
  have sub : (ancestors x).Sublist (ancestors y) := by
    have eq : (ancestors y).filter (fun u => decide (Reaches D u x)) = ancestors x := by
      unfold ancestors
      rw [List.filter_filter]
      apply congrArg (fun f => (List.finRange n).filter f)
      funext u
      by_cases h : Reaches D u x
      · simp [h, reaches_trans h step]
      · simp [h]
    rw [← eq]
    exact List.filter_sublist
  apply Nat.lt_of_not_ge
  intro le
  have eq := sub.eq_of_length_le le
  have yes : x ∈ ancestors y := List.mem_filter.mpr ⟨fin_vertices x, by simp [step]⟩
  rw [← eq] at yes
  exact reaches_irrefl acyc x (of_decide_eq_true (List.mem_filter.mp yes).2)

theorem semi_to_word {m a b K} (semi : Semi m a b K) : WR (Five m a b) := by
  apply HKP_to_word _ (Arc m a b K) _ semi.1 semi.2
  intro x y
  constructor
  · intro h
    have ne : x ≠ y := by
      rintro rfl
      simp [Five, circ] at h
    exact (rank_trichotomy K ne).elim (fun lt => Or.inl ⟨h, lt⟩)
      (fun lt => Or.inr ⟨circ_symm _ _ _ h, lt⟩)
  · exact fun h => h.elim (fun arc => arc.1) (fun arc => circ_symm _ _ _ arc.1)

theorem strengthened_to_WR (strong : ∀ m a b, Valid m a b → Goal m a b) :
    ∀ m a b, Valid m a b → WR (circ (2*m) [a,b,m]) := by
  intro m a b valid
  obtain ⟨_, _, semi⟩ := strong m a b valid
  exact semi_to_word semi

/-- Transfer along the numbering supplied by a circulant presentation. -/
theorem wr_of_numbering [DecidableEq V] {G : Graph V} {m a b}
    (e : Emb G (Five m a b)) (valid : Valid m a b)
    (strong : ∀ m a b, Valid m a b → Goal m a b) : WR G :=
  hereditary e (strengthened_to_WR strong m a b valid)

end HeightWord
