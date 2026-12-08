# Word representations of circulant graphs of degrees five, six and seven

Tatsuhiko Takimoto · manuscript candidate

[Read the paper](paper.pdf) · [日本語](README.ja.md) · [Reproduce the paper and check its evidence](VERIFY.md)

A word represents a graph when every vertex occurs, and each pair of distinct letters alternates in the restricted word exactly when the vertices are adjacent. A jump in a circulant graph can be taken in either direction around the circle.

1. With the absolute value in Roy–Hariharasubramanian §2.2 read as circular distance, every simple five-regular circulant has a representing word, including disconnected graphs. The Lean theorem covers the jump parameters; the correspondence with any cyclic numbering is proved on paper.
2. Among connected simple six-regular circulants of all orders exactly six jump-set orbits are non-representable. Table 1 gives their representatives. Exhaustion through order 90 meets the proof for orders 91 and above.
3. For connected simple seven-regular circulants through order 60, 2,792 of 3,087 orbits are representable and 295 are not.
4. For integers d ≥ 2 and m > 3d, C₂ₘ(1,d,m−d,m) is non-representable. At each m ≥ 7 this gives at least ⌊(m−1)/3⌋−1 distinct negative orbits.
5. For odd m ≥ 7, C₂ₘ(2,4,m−4,m) contains an induced wheel with a five-cycle as rim and is non-representable.
6. For every even order at least eight, Theorem 6 decides the connected simple seven-regular case. Exactly ten jump-set orbits without a complementary pair are negative. With a pair, six arithmetic cases decide representability.

An orbit allows sign changes, permutation of jumps and multiplication by a common unit. Version 1.0.0 left the all-order degree-seven question open. The six-row [claim table](CLAIMS.md) links each theorem to its certificates and verification verdict. [Scope exclusions](NOT-CLAIMED.md) and the [machine-readable record](claims.json) delimit the claims. The previously built Lean sources used a different namespace. The renamed sources have a separate build status in [the degree-five review](reviews/five.md).
