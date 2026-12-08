# Word representations of circulant graphs of degrees five, six and seven

**Tatsuhiko Takimoto** (independent researcher)

Version 1.1.0 — 2026-12-10. DOI: to be assigned on publication (Concept DOI `10.5281/zenodo.24723024`).

A word represents a graph when every vertex occurs, and each pair of distinct letters alternates in the restricted word exactly when the vertices are adjacent. The [paper](packet/paper.pdf) ([LaTeX source](packet/paper.tex)) classifies which circulant graphs of degree five, six and seven have such a word, reading a jump in either direction around the circle.

1. Every simple five-regular circulant has a representing word, including disconnected graphs (the jump-parameter theorem is checked in Lean).
2. Among connected simple six-regular circulants of all orders exactly six jump-set orbits are non-representable.
3. For connected simple seven-regular circulants through order 60, 2,792 of 3,087 orbits are representable and 295 are not.
4. For integers d ≥ 2 and m > 3d, C₂ₘ(1,d,m−d,m) is non-representable.
5. For odd m ≥ 7, C₂ₘ(2,4,m−4,m) contains an induced wheel with a five-cycle as rim and is non-representable.
6. **Added in v1.1.0 (Theorem 6)**: For every even order at least 8, connected simple seven-regular circulants are completely classified: without a complementary pair, exactly ten jump-set orbits are non-representable; with a complementary pair, six arithmetic conditions on the half-order and unpaired jump decide representability.

Not claimed: bibliographic priority, extension of the degree-six and degree-seven results to disconnected circulants, a Lean formalization of the six- or seven-regular results or of the entire paper, and human peer review. See [`packet/NOT-CLAIMED.md`](packet/NOT-CLAIMED.md).

## Contents

- [`packet/`](packet/): the distributed packet, unchanged: paper, certificates, saved evidence, Lean sources, [claims](packet/claims.json) ([claim table](packet/CLAIMS.md)), [reviews](packet/reviews/), [editions checked](packet/EDITIONS.md), [changelog](packet/CHANGELOG.md), and a [Japanese README](packet/README.ja.md).

## Reproduce

The commands are in [`packet/VERIFY.md`](packet/VERIFY.md). They check every packet file against `packet/MANIFEST.json`, rebuild the paper, replay the finite checks and certificates, run an independent SAT audit of degree seven, and replay the finite line checks and obstruction searches for Theorem 6. The reference environment is Debian 13 with Python 3, g++, and pdfTeX. The first job of [`.github/workflows/verify.yml`](.github/workflows/verify.yml) runs these commands.

The second job builds the Lean sources in `packet/formal` (Lean 4.19.0, pinned mathlib) with `lake build` and runs `lake env lean Audit.lean`. It fails if the printed axioms include `sorryAx` or anything other than `propext`, `Classical.choice` and `Quot.sound`.

## Authorship and AI assistance

Tatsuhiko Takimoto is the author and bears responsibility for the claims. AI tools assisted with proof development, implementation and computational checks, and Codex was used to draft the manuscript (see the paper's statement on the use of AI). The manuscript has yet to undergo human peer review.

## License

Code and CI: Apache-2.0. Article, original text and data: CC BY 4.0. See [LICENSE](LICENSE) and the full license texts [Apache-2.0.txt](Apache-2.0.txt), [CC-BY-4.0.txt](CC-BY-4.0.txt). Cited third-party publications are not redistributed.
