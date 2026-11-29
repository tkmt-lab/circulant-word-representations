import Blocks

namespace HeightWord
open Circulant

def leKey (key : V → Nat × Nat) (x y : V) : Bool :=
  decide ((key x).1 < (key y).1 ∨ (key x).1 = (key y).1 ∧ (key x).2 ≤ (key y).2)

private theorem sorted_base (key : V → Nat × Nat) (vs : List V) :
    (vs.mergeSort (leKey key)).Pairwise (fun x y => leKey key x y = true) := by
  apply List.sorted_mergeSort
  · intro a b c
    simp [leKey]
    omega
  · intro a b
    simp [leKey]
    omega

private theorem ordered_proj [DecidableEq V] {x y : V} (ne : x ≠ y)
    (key : V → Nat × Nat) (forward : Lex (key x) (key y)) (vs : List V)
    (uniq : vs.Nodup) (sorted : vs.Pairwise (fun u v => leKey key u v = true)) :
    proj vs x y = (if x ∈ vs then [true] else []) ++ (if y ∈ vs then [false] else []) := by
  induction vs with
  | nil => simp [proj]
  | cons z zs ih =>
    obtain ⟨fresh, rest⟩ := List.nodup_cons.mp uniq
    obtain ⟨first, tail⟩ := List.pairwise_cons.mp sorted
    have rec := ih rest tail
    by_cases zx : z = x
    · subst z
      simp [proj, letter, fresh, ne, Ne.symm ne] at rec ⊢
      exact rec
    · by_cases zy : z = y
      · subst z
        have absent : x ∉ zs := by
          intro hx
          have rev := first x hx
          simp [leKey] at rev
          unfold Lex at forward
          omega
        simp [proj, letter, zx, ne, fresh, absent] at rec ⊢
        exact rec
      · simp [proj, letter, zx, zy, Ne.symm zx, Ne.symm zy] at rec ⊢
        exact rec

theorem project_swap [DecidableEq V] {x y : V} (ne : x ≠ y) (w : List V) :
    proj w y x = (proj w x y).map (!·) := by
  induction w with
  | nil => rfl
  | cons z w ih =>
    by_cases hx : z = x <;> by_cases hy : z = y <;>
      simp_all [proj, letter]

theorem topo_pair [DecidableEq V] (key : V → Nat × Nat) (vs : List V) (allV : ∀ z, z ∈ vs)
    (uniq : vs.Nodup) {x y : V} (ne : x ≠ y) (lt : Lex (key x) (key y)) :
    proj (vs.mergeSort (leKey key)) x y = [true,false] := by
  have nodup := (List.mergeSort_perm vs (leKey key)).nodup_iff.mpr uniq
  simpa [allV] using ordered_proj ne key lt _ nodup (sorted_base key vs)

end HeightWord
