import Routes

namespace HeightWord
open Circulant

/-- The six vertex classes of HKP Lemma 2, relative to a pivot. -/
inductive Group where
  | ancestor | incoming | unrelated | pivot | outgoing | descendant
  deriving DecidableEq, Repr
open Group

noncomputable def groupOf (D : V → V → Prop) (p x : V) : Group := by
  classical
  exact if x = p then pivot else
    if D x p then incoming else if D p x then outgoing else
    if Reaches D x p then ancestor else if Reaches D p x then descendant else unrelated

private def Spec (D : V → V → Prop) (p x : V) : Group → Prop
  | ancestor => Reaches D x p ∧ ¬ D x p
  | incoming => D x p ∧ Reaches D x p
  | unrelated => x ≠ p ∧ ¬ Reaches D x p ∧ ¬ Reaches D p x
  | pivot => x = p
  | outgoing => D p x ∧ Reaches D p x
  | descendant => Reaches D p x ∧ ¬ D p x

private theorem group_spec (D : V → V → Prop) (p x : V) :
    Spec D p x (groupOf D p x) := by
  classical
  unfold groupOf
  repeat' split
  all_goals simp only [Spec]
  all_goals first | assumption | exact ⟨by assumption, reaches_single (by assumption)⟩
                  | exact ⟨by assumption, by assumption⟩ | exact ⟨by assumption, by assumption, by assumption⟩

def schedule : List Group :=
  [ancestor, incoming, unrelated, ancestor, pivot, outgoing, incoming, pivot,
   descendant, unrelated, outgoing, descendant]

/-- Two-letter projection of the schedule if the common vertex permutation
    has projection `pair`. True denotes the first specified vertex. -/
def tracePair (a b : Group) (pair : List Bool) :=
  schedule.flatMap fun g => pair.filter (fun t => (if t then a else b) == g)

theorem edge_schedule {G : Graph V} {D : V → V → Prop}
    (edge : ∀ {x y}, D x y → G x y = true) (acyc : Acyclic D) (free : ShortcutFree G D)
    (p : V) {x y} (xy : D x y) :
    tracePair (groupOf D p x) (groupOf D p y) [true,false] = [true,false,true,false] := by
  have rx := reaches_single xy
  have back : Reaches D y p → Reaches D x p := reaches_trans rx
  have forward : Reaches D p x → Reaches D p y := fun h => reaches_trans h rx
  have asymm {u v : V} (uv : Reaches D u v) : ¬ Reaches D v u :=
    fun vu => reaches_irrefl acyc u (reaches_trans uv vu)
  have noPX := @asymm x p
  have noPY := @asymm y p
  have noYX := asymm rx
  have noXX := reaches_irrefl acyc x
  have bridge := shortcut_middle free (edge xy) (p := p)
  have leftChord (xp : D x p) (yp : Reaches D y p) := (shortcut_middle free (edge xp) rx yp).2
  have rightChord (py : D p y) (px : Reaches D p x) := (shortcut_middle free (edge py) px rx).1
  have sx := group_spec D p x
  have sy := group_spec D p y
  cases ex : groupOf D p x <;> cases ey : groupOf D p y <;> first
    | decide
    | rw [ex] at sx; rw [ey] at sy
      simp only [Spec] at sx sy
      exfalso
      subst_vars
      simp_all [and_imp]

theorem nonedge_groups {D : V → V → Prop} (p x : V) (ne : p ≠ x)
    (neg₁ : ¬ D p x) (neg₂ : ¬ D x p) :
    groupOf D p p = pivot ∧
    (groupOf D p x = ancestor ∨ groupOf D p x = unrelated ∨ groupOf D p x = descendant) := by
  classical
  by_cases a : Reaches D x p <;> by_cases b : Reaches D p x <;>
    simp [groupOf, Ne.symm ne, neg₁, neg₂, a, b]

end HeightWord
