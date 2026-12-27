# A fragment likelihood with inversions and evolving sequence context

**Draft resolution of `thorne1991.1` and `thorne1991.4`.** A continuous-time extension of TKF92 combines indels and inversions of whole fragments with regional rate classes and substitutions depending on the current letters within bounded tiles. A nonnegative recursion sums the exact stationary pair likelihood over hidden boundaries and histories. Given the local transition tables, a cutoff on surviving fragment length yields near-quadratic arithmetic work at fixed additive conditional accuracy.

[Manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [Algorithm](fragment.py) · [Checks](check.py) · [Lean statements](lean/palomar/FragmentLaw/Solution.lean)

## Scope

Thorne, Kishino and Felsenstein allow geometric lengths for indivisible fragments inserted or deleted as units. The heterogeneity procedure sums over hidden boundaries with distinct substitution rates for fast and slow fragments. [TKF91, pp. 115 and 124](https://doi.org/10.1007/BF02193625) · [TKF92, Sections 2.1, 2.3 and 3.1, discussion p. 15 and Appendix p. 16](https://doi.org/10.1007/BF00163848)

The published model is a partial answer to each question. Its discussion leaves inversions and rates depending on the local word open. In the draft each fragment can reverse, and a substitution can depend on a neighbor that itself changes over time. Indels and inversions act on entire fragments. A deletion cannot split a fragment. [Miklós, Lunter and Holmes](https://doi.org/10.1093/molbev/msh043) treat overlapping indels. The [reversible word model](../thorne1991.1-reversible-inversions/README.md) gives a different construction allowing overlaps and inversions.

## Reproduction

```sh
python3 -B check.py
cd lean
lake build
lake env lean scripts/Audit.lean
```

Use Python 3.10 or later. The implementation computes the stationary pair probability for the binary model in Section 5. The optional cutoff omits long matches, while retaining arbitrarily long insertions and deletions.

```python
from fractions import Fraction
from fragment import drop_bound, likelihood, marginal

full = likelihood("01", "10")
short = likelihood("01", "10", limit=1)
assert full == Fraction(5779015303411, 4959553355513856)
assert short == Fraction(20939, 26873856)
assert 0 <= full - short <= marginal(2) * drop_bound(2, 1)
```

The checks enumerate hidden segmentations and descendant families, compare full and truncated likelihoods in exact arithmetic and obtain the binary transition matrix by polynomial interpolation.

## Verification

Lean proves the finite path sum, equivalence of the link and grid equations, exchange identity, geometric recursion, kernel and inversion identities, segmentation weights, conditional mark bound and binary diagonalization. The manuscript gives the continuous-time construction, prefix representation, interpretation of the lost paths and running time.

[Challenge](lean/palomar/FragmentLaw/Challenge.lean) contains statement placeholders for the [comparator](lean/palomar/FragmentLaw/comparator.json). The axiom audit covers the library and Solution.

| Declaration in `FragmentLawChallenge` | Manuscript |
|---|---|
| `climb` | Theorem 1, path rank |
| `pathLaw` | Theorem 1, finite inverse |
| `expand` | Theorem 1, path sum |
| `forward` | Theorem 1, rank of the combined kernel |
| `collapse` | Theorem 1, ordered factorization |
| `factor` | Theorem 1, removal of the terminal run |
| `positiveForm` | Theorem 1, nonnegative grid |
| `solve` | Theorem 1, solution of the link equation |
| `exchange` | Theorem 1, endpoint symmetry |
| `link` | Theorem 1, scalar weights |
| `extend` | Section 2, geometric extension of a match |
| `parityBounds` | Theorem 2, parity probability |
| `odd` | Theorem 2, addition of times |
| `reflect` | Theorem 2, reflected balance |
| `stochastic` | Theorem 2, row mass |
| `semigroup` | Theorem 2, composition |
| `edgeFlux` | Section 3, tile rates |
| `reverseEnds` | Theorem 2, reflection of the outer tiles |
| `tileBalance` | Theorem 2, product kernel |
| `tileMass` | Theorem 2, product normalization |
| `mixture` | Section 2, class mixture |
| `segment` | Theorem 4, segmentation weight |
| `weights` | Theorem 4, cut probability |
| `partition` | Theorem 4, cut normalization |
| `lengthLaw` | Theorem 4, marginal length |
| `single` | Theorem 4, single position |
| `flag` | Theorem 4, indicator factorization |
| `exactCost` | Theorem 4, long fragment at a given position |
| `total` | Theorem 4, mark normalization |
| `truncate` | Theorem 4, omitted conditional mass |
| `spectrum` | Section 5, eigenvectors |
| `inverse` | Section 5, dual basis |
| `context` | Section 5, dependence on the left letter |
