# Verification record — degree five

Under the circular-distance reading of §2.2, the two edge definitions and the word definitions agree. The original theorem has type ∀ m a b : Nat, 0 < a → a < b → b < m → WR (circ (2*m) [a,b,m]). Pairing nonzero differences under negation leaves the unique antipode and two sign pairs. This gives the numbering correspondence on paper. The parameter theorem covers disconnected graphs without a gcd assumption.

The original default Lean 4.19.0 build and type/axiom audit both exited 0. Only propext, Classical.choice and Quot.sound were reported. All 256 Lean sources were checked for proof placeholders and custom axioms. The reviewer resumed with compiled dependencies after a resource failure. While retrieving definitions the reviewer also saw neighbouring passages. These are historical results on the original sources.

After the review, CI built the renamed sources and checked the axiom dependencies of `Circulant.all_five_WR`. [Build and audit record](../formal/README.md)
