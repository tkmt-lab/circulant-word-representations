import SmallBase
import OddAverage
import Families
import HeightWord

namespace Circulant

private theorem of_small {m a b K : Nat} (s : SmallBase.Semi m a b K) :
    HeightWord.Semi m a b K :=
  ⟨fun l f hl path => s.1 l f hl path,
   fun l f hl path edge i j hij hj => s.2 l f hl path edge i j hij hj⟩

private theorem of_family {m a b : Nat} (g : Families.Goal m a b) :
    HeightWord.Goal m a b := by
  obtain ⟨K, bound, s⟩ := g
  exact ⟨K, bound, fun l f hl path => s.1 l hl f path,
    fun l f hl path edge i j hij hj => s.2 l hl f path edge i j hij hj⟩

private theorem signed_double {m a b : Nat} (h : OddAverage.Double m a b) :
    Families.Double m a b := by
  rcases h with ap | an | bp | bn
  · exact Or.inr (Or.inl ap)
  · exact Or.inr (Or.inr an)
  · exact Or.inl (Or.inl bp)
  · exact Or.inl (Or.inr bn)

/-- Orient each edge by the strict lexicographic key (K*v mod 2m, v). -/
theorem multiplier_semi (m a b : Nat) (valid : HeightWord.Valid m a b) :
    ∃ K < 2*m, HeightWord.Semi m a b K := by
  by_cases small : m ≤ 18
  · obtain ⟨K, bound, s⟩ := SmallBase.small_base m a b ⟨valid, small⟩
    exact ⟨K, bound, of_small s⟩
  · have large : 18 < m := Nat.lt_of_not_ge small
    rcases OddAverage.band_or_three valid large with ⟨K, bound, _, band⟩ | sum | twice | quarter
    · exact ⟨K, bound, HeightWord.band_to_semi band⟩
    · exact of_family (Families.sum_goal valid large sum)
    · exact of_family (Families.double_goal valid large (signed_double twice))
    · exact of_family (Families.quarter_goal valid large quarter)

theorem circulant_WR : ∀ m a b, HeightWord.Valid m a b → WR (circ (2*m) [a,b,m]) :=
  HeightWord.strengthened_to_WR multiplier_semi

/-- Pull the representing word back along the given vertex numbering. -/
theorem numbered_WR {V : Type} [DecidableEq V] {G : Graph V} {m a b : Nat}
    (e : Emb G (HeightWord.Five m a b)) (valid : HeightWord.Valid m a b) : WR G :=
  hereditary e (circulant_WR m a b valid)

end Circulant
