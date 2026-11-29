import Height

namespace HeightWord

/-- Positive-length walks; the endpoints and internal splice are kept explicit. -/
def Reaches (D : V → V → Prop) (x y : V) :=
  ∃ l f, 0 < l ∧ Steps D l f ∧ f 0 = x ∧ f l = y

theorem reaches_single {D : V → V → Prop} {x y} (h : D x y) : Reaches D x y := by
  let f (i : Nat) := if i = 0 then x else y
  refine ⟨1, f, by decide, ?_, rfl, rfl⟩
  intro i hi
  have : i = 0 := by omega
  subst i
  exact h

private theorem splice {D : V → V → Prop} {x p y}
    (left : Reaches D x p) (right : Reaches D p y) :
    ∃ l f k, 0 < k ∧ k < l ∧ Steps D l f ∧ f 0 = x ∧ f k = p ∧ f l = y := by
  obtain ⟨k, a, hk, sa, ax, ap⟩ := left
  obtain ⟨t, b, ht, sb, bp, by'⟩ := right
  let f i := if i < k then a i else b (i-k)
  have mid : a k = b 0 := ap.trans bp.symm
  refine ⟨k+t, f, k, hk, by omega, ?_, by simpa [f, hk] using ax, by simp [f, bp],
    by simpa [f, show ¬ k+t < k by omega, show k+t-k = t by omega] using by'⟩
  intro i hi
  by_cases h : i+1 < k
  · simpa [f, h, show i < k by omega] using sa i (by omega)
  · by_cases e : i+1 = k
    · have step := sa i (by omega)
      rw [e, mid] at step
      simpa [f, e, show i < k by omega] using step
    · have step := sb (i-k) (by omega)
      simpa [f, h, show ¬ i < k by omega, show i+1-k = i-k+1 by omega] using step

theorem reaches_trans {D : V → V → Prop} {x p y}
    (left : Reaches D x p) (right : Reaches D p y) : Reaches D x y := by
  obtain ⟨l, f, k, hk, hkl, s, hx, _, hy⟩ := splice left right
  exact ⟨l, f, by omega, s, hx, hy⟩

theorem reaches_irrefl {D : V → V → Prop} (h : Acyclic D) (x : V) : ¬ Reaches D x x := by
  rintro ⟨l, f, hl, s, hx, hy⟩
  exact h l f hl s (hx.trans hy.symm)

theorem shortcut_middle {G : Circulant.Graph V} {D : V → V → Prop} (free : ShortcutFree G D)
    {x p y} (adj : G x y = true) (left : Reaches D x p) (right : Reaches D p y) :
    D x p ∧ D p y := by
  obtain ⟨l, f, k, hk, hkl, s, hx, hp, hy⟩ := splice left right
  rw [← hx, ← hy] at adj
  have allPairs := free l f (by omega) s adj
  exact ⟨hx ▸ hp ▸ allPairs 0 k hk (by omega), hp ▸ hy ▸ allPairs k l hkl (by omega)⟩

end HeightWord
