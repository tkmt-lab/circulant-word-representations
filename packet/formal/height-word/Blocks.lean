import Classes

namespace HeightWord
open Circulant

abbrev proj [DecidableEq V] (w : List V) (x y : V) := w.filterMap (letter x y)

def block (g : V → Group) (base : List V) : List V :=
  schedule.flatMap fun t => base.filter (fun z => g z == t)

private theorem proj_filter [DecidableEq V] {x y : V} (g : V → Group) (t : Group) (xs : List V) :
    proj (xs.filter (fun z => g z == t)) x y =
      (proj xs x y).filter (fun v => (if v then g x else g y) == t) := by
  induction xs with
  | nil => rfl
  | cons z zs ih =>
    by_cases a : z = x <;> by_cases b : z = y <;> by_cases c : g z = t <;>
      simp_all [proj, letter, List.filter_cons]

theorem proj_block [DecidableEq V] (g : V → Group) (base : List V) (x y : V) :
    proj (block g base) x y = tracePair (g x) (g y) (proj base x y) := by
  simp only [proj, block, List.filterMap_flatMap, tracePair]
  apply congrArg (fun k => schedule.flatMap k)
  funext t
  exact proj_filter g t base

theorem mem_block {base : List V} {x : V} (hx : x ∈ base) (g : V → Group) :
    x ∈ block g base := by
  apply List.mem_flatMap.mpr
  refine ⟨g x, ?_, by simpa using hx⟩
  cases g x <;> decide

def BadPair (s : List Bool) := ∀ b, ¬ follows b s

private theorem follows_prefix (s t : List Bool) (b : Bool) :
    follows b (s ++ t) → follows b s := by
  induction s generalizing b with
  | nil => simp [follows]
  | cons h s ih => exact fun ⟨eq, next⟩ => ⟨eq, ih _ next⟩

private theorem bad_inside (s : List Bool) {t : List Bool} (bad : BadPair t) (u : List Bool) :
    BadPair (s ++ t ++ u) := by
  induction s with
  | nil => exact fun b h => bad b (follows_prefix _ _ b h)
  | cons h s ih => exact fun b ok => ih (!b) ok.2

private theorem concat_edges [DecidableEq V] (ws : List (List V)) (x y : V)
    (good : ∀ w ∈ ws, proj w x y = [true,false,true,false]) : starts ws.flatten x y := by
  induction ws with
  | nil => trivial
  | cons w ws ih =>
    change follows true (proj (w ++ ws.flatten) x y)
    rw [proj, List.filterMap_append]
    change follows true (proj w x y ++ proj ws.flatten x y)
    rw [good w (by simp)]
    exact ⟨rfl, rfl, rfl, rfl, ih (by intro t ht; exact good t (by simp [ht]))⟩

private theorem concat_bad [DecidableEq V] (ws : List (List V)) {w : List V} (hw : w ∈ ws)
    (x y : V) (bad : BadPair (proj w x y)) : ¬ starts ws.flatten x y := by
  obtain ⟨pre, post, rfl⟩ := List.append_of_mem hw
  simp only [List.flatten_append, List.flatten_cons, starts, List.filterMap_append]
  simpa only [List.append_assoc] using bad_inside (proj pre.flatten x y) bad (proj post.flatten x y) true

/-- The quantifier over all vertices also covers the complete and empty graphs. -/
theorem concat_represents [DecidableEq V] {G : Graph V} {D : V → V → Prop}
    (orients : ∀ x y, G x y = true ↔ D x y ∨ D y x)
    (vs : List V) (allV : ∀ x, x ∈ vs) (word : V → List V)
    (letters : ∀ p, p ∈ word p)
    (edges : ∀ p x y, D x y → proj (word p) x y = [true,false,true,false])
    (miss : ∀ p x, p ≠ x → G p x ≠ true →
      BadPair (proj (word p) p x) ∧ BadPair (proj (word p) x p)) :
    Represents G ((vs.map word).flatten) := by
  refine ⟨fun x => List.mem_flatten.mpr ⟨word x, List.mem_map.mpr ⟨x, allV x, rfl⟩, letters x⟩, ?_⟩
  intro x y ne
  constructor
  · intro adj
    have directed {u v} (arc : D u v) : starts (vs.map word).flatten u v := by
      apply concat_edges
      intro w mem
      obtain ⟨p, _, rfl⟩ := List.mem_map.mp mem
      exact edges p u v arc
    exact ((orients x y).mp adj).elim (Or.inl ∘ directed) (Or.inr ∘ directed)
  · intro alt
    apply Classical.byContradiction
    intro no
    have h := miss x y ne no
    have mem : word x ∈ vs.map word := List.mem_map.mpr ⟨x, allV x, rfl⟩
    exact alt.elim (concat_bad _ mem x y h.1) (concat_bad _ mem y x h.2)

end HeightWord
