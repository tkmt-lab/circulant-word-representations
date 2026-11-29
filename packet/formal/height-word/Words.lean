import Std

namespace Circulant

abbrev Graph (V : Type) := V → V → Bool

/-- Keep the two specified letters, coding the first by true and the second by false. -/
def letter [DecidableEq V] (a b z : V) : Option Bool :=
  if z = a then some true else if z = b then some false else none

def follows (next : Bool) : List Bool → Prop
  | [] => True
  | h :: t => h = next ∧ follows (!next) t

def starts [DecidableEq V] (w : List V) (a b : V) : Prop :=
  follows true (w.filterMap (letter a b))

def Represents [DecidableEq V] (G : Graph V) (w : List V) : Prop :=
  (∀ x, x ∈ w) ∧ ∀ a b, a ≠ b →
    (G a b = true ↔ starts w a b ∨ starts w b a)

def WR [DecidableEq V] (G : Graph V) := ∃ w, Represents G w

structure Emb (G : Graph V) (H : Graph U) where
  map : V → U
  inj : ∀ x y, map x = map y → x = y
  adj : ∀ x y, G x y = H (map x) (map y)

private noncomputable def inverse? (f : V → U) (z : U) : Option V := by
  classical
  exact if h : ∃ x, f x = z then some h.choose else none

private theorem inverse_image (e : Emb G H) (x) :
    inverse? e.map (e.map x) = some x := by
  classical
  unfold inverse?
  split
  next h => exact congrArg some (e.inj _ _ h.choose_spec)
  next h => exact False.elim (h ⟨x, rfl⟩)

private theorem restrict_pair [DecidableEq V] [DecidableEq U]
    {G : Graph V} {H : Graph U} (e : Emb G H) (w : List U) (a b) :
    (w.filterMap (inverse? e.map)).filterMap (letter a b) =
      w.filterMap (letter (e.map a) (e.map b)) := by
  rw [List.filterMap_filterMap]
  congr 1
  funext z
  by_cases h : ∃ x, e.map x = z
  · obtain ⟨x, rfl⟩ := h
    rw [inverse_image]
    have eqv (y : V) : e.map x = e.map y ↔ x = y := ⟨e.inj _ _, congrArg _⟩
    simp [letter, eqv]
  · have ha : z ≠ e.map a := fun h' => h ⟨_, h'.symm⟩
    have hb : z ≠ e.map b := fun h' => h ⟨_, h'.symm⟩
    simp [inverse?, h, letter, ha, hb]

theorem hereditary [DecidableEq V] [DecidableEq U] {G : Graph V} {H : Graph U}
    (e : Emb G H) : WR H → WR G := by
  rintro ⟨w, allLetters, edges⟩
  refine ⟨w.filterMap (inverse? e.map), ?_, ?_⟩
  · intro x
    exact List.mem_filterMap.mpr ⟨_, allLetters (e.map x), inverse_image e x⟩
  · intro x y h
    simpa only [starts, restrict_pair, e.adj] using
      edges _ _ (fun eq => h (e.inj _ _ eq))

theorem obstruction [DecidableEq V] [DecidableEq U] {G : Graph V} {H : Graph U}
    (e : Emb G H) (h : ¬ WR G) : ¬ WR H := fun hw => h (hereditary e hw)

/-- A signed difference must stay in {0,1} throughout the word. -/
def corridor [DecidableEq V] (w : List V) (a b : V) (s : Int) :=
  ∀ i : Nat, let p := w.take i
             let d := s + (p.count a : Int) - (p.count b : Int)
             0 ≤ d ∧ d ≤ 1

private theorem corridor_cons [DecidableEq V] (z : V) (t : List V) (a b : V) (s : Int) :
    corridor (z :: t) a b s ↔
    (0 ≤ s ∧ s ≤ 1) ∧ corridor t a b (s + (if z = a then 1 else 0) - (if z = b then 1 else 0)) := by
  have step (i : Nat) : (s + (((z :: t).take (i+1)).count a : Int) -
      (((z :: t).take (i+1)).count b : Int)) =
      (s + (if z = a then 1 else 0) - (if z = b then 1 else 0)) +
        ((t.take i).count a : Int) - ((t.take i).count b : Int) := by
    have countStep (x : V) : (((z :: t).take (i+1)).count x : Int) =
        ((t.take i).count x : Int) + (if z = x then 1 else 0) := by
      by_cases h : z = x <;> simp [h]
    rw [countStep, countStep]
    omega
  constructor
  · intro h
    exact ⟨by simpa using h 0, fun i => by simpa only [← step] using h (i+1)⟩
  · rintro ⟨h, hs⟩ (_ | i)
    · simpa using h
    · simpa only [step] using hs i

theorem follows_iff_corridor [DecidableEq V] (w : List V) (a b : V) (hne : a ≠ b)
    (s : Int) (hs : s = 0 ∨ s = 1) :
    follows (decide (s = 0)) (w.filterMap (letter a b)) ↔ corridor w a b s := by
  induction w generalizing s with
  | nil => rcases hs with rfl | rfl <;> simp [follows, corridor]
  | cons z t ih =>
    rw [corridor_cons]
    have impossible (k : Int) (h : k < 0 ∨ 1 < k) : ¬ corridor t a b k := by
      intro hc
      have := hc 0
      simp at this
      omega
    have ih0 : follows true _ ↔ corridor t a b 0 := ih 0 (Or.inl rfl)
    have ih1 : follows false _ ↔ corridor t a b 1 := ih 1 (Or.inr rfl)
    by_cases ha : z = a
    · subst z
      rcases hs with rfl | rfl <;>
        simp [letter, hne, follows, ih1, impossible 2 (by decide)]
    · by_cases hb : z = b
      · subst z
        rcases hs with rfl | rfl <;>
          simp [letter, ha, follows, ih0, impossible (-1) (by decide)]
      · rcases hs with rfl | rfl <;> simp [letter, ha, hb, ih0, ih1]

/-- Pointwise difference bounds on the counts in every prefix. -/
def Bound [DecidableEq V] (w : List V) (a b : V) (k : Nat) :=
  ∀ i, ((w.take i).count a : Int) ≤ ((w.take i).count b : Int) + k

theorem starts_bounds [DecidableEq V] (w : List V) (a b : V) (h : a ≠ b) :
    starts w a b ↔ Bound w b a 0 ∧ Bound w a b 1 := by
  rw [starts, show true = decide ((0 : Int) = 0) from rfl, follows_iff_corridor w a b h 0 (Or.inl rfl)]
  constructor
  · intro hc
    constructor <;> intro i <;> have := hc i <;> dsimp at * <;> omega
  · rintro ⟨lo, hi⟩ i
    have := lo i
    have := hi i
    dsimp at *
    omega

theorem bound_add [DecidableEq V] {w : List V} {a b c : V} {i j : Nat}
    (h : Bound w a b i) (g : Bound w b c j) : Bound w a c (i+j) := by
  intro p
  have := h p
  have := g p
  omega

end Circulant

