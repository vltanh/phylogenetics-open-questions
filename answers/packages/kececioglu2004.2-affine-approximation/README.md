# Approximation bounds and short-memory merging for affine profiles

[Paper (PDF)](docs/paper.pdf) · [TeX](docs/paper.tex) · [Standalone Palomar source](submission/source.tar.gz)

For nonnegative costs and positive extension penalty $\lambda$, omitting the gap initiation charge $\gamma$ from an exact grid optimization gives a true-score approximation factor $1+\gamma/\lambda$. This is constant when the ratio of penalties is bounded. A sparse-weight version of the original Max-Cut reduction gives an exact linear offset and rules out a PTAS at $\gamma=2,\lambda=1$ with binary unit substitutions, unless P equals NP. The unbounded-ratio and zero-extension cases still lack a uniform constant guarantee here.

An exact suffix-state algorithm works for arbitrary scoring parameters. Its memory parameter is one plus the maximum sum of the two longest input spacer runs among positively weighted row pairs. Only that many last merge moves are needed to count the next gap initiation exactly. It takes polynomial time for fixed input run bound even when both profiles have arbitrarily many rows.

The source question is Kececioglu and Starrett (2004), §8, p. 95. The original weighted model is Definition 1 and ignores double spacers for each pair. The extended reduction and explicit cost calculations are in Starrett (2003), §4.2. The new sparse row weights remove the large additive offset from other row pairs. [Posing paper](https://doi.org/10.1145/974614.974626) · [Full reduction](https://www.cs.arizona.edu/~kece/papers/KS03.pdf) · [Håstad, Theorem 8.2](https://doi.org/10.1145/502090.502098)

Run `python checks/verify.py` for the exhaustive small graph merges and the exact suffix-state replay. The checker compares against all grid paths and tests the approximation inequality on 105 profile pairs.

The four unfinished Lean proofs cover the ratio, normal-cut cost, normalizer, and suffix identity. The pinned source includes a standalone Challenge, Solution and Comparator configuration. Lean compilation is deferred. The source comparison and draft were prepared with OpenAI Codex under The-Anh Vu-Le's direction. John Kececioglu and Dean Starrett supplied the source model, question and original reduction.
