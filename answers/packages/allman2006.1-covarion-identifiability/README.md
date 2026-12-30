# Identifying covarion trees with arbitrarily many hidden classes

[Read the paper](paper.pdf) · [LaTeX source](paper.tex) · [Lean entry point](Covarion.lean)

Theorem 2.1 proves generic joint identifiability of the labeled unrooted binary tree, branch lengths, stationary distribution, and normalized reversible generator, up to permutation of the hidden classes. It treats the general, equal-stationary, and scaled covarion models, including the stratum with one inactive class.

For `c ≥ 2` hidden classes and `k ≥ 2` observed bases, let `m` be the least integer with `k^m ≥ ck`, and `s` the least with `k^s > ck`. A known topology requires at most `6m − 5` taxa. For an unknown topology `6s − 5` suffice, using marginals of order at most `max(2s, 2m + 1)`. A generic distribution has minimal class count `c`. These bounds have optimal logarithmic order for fixed alphabet size.

| Specialization | Sufficient known-tree size | Sufficient unknown-tree size | Quantifier |
|---|---:|---:|---|
| Four DNA bases, four covarion classes | 7 | 13 | Generic rates and lengths |
| Two bases, two classes with distinct substitution processes | 7 | 13 | Every admissible irreducible generator, generic lengths |
| Four positive DNA gamma bins plus invariant sites | 19 | 25 | Every positive-off-diagonal reversible base generator and every interior shape and invariant weight, generic lengths |
| Same discrete gamma model with simple spectrum and a nowhere-zero eigenbasis | 13 | 13 | Every such base generator, generic lengths |

The static-rate theorem recovers arbitrary finitely supported rate laws, including a zero atom. For Yang's bin-mean discretization it also identifies the gamma shape. The switching and permanently static sectors in the mixed Galtier-type model are treated separately in the paper.

## Proof verification

The complete proof is in the manuscript. The Lean project checks the following parts over general finite state spaces and real matrices.

| Source | Checked result |
|---|---|
| [Emission.lean](Covarion/Emission.lean), [Recovery.lean](Covarion/Recovery.lean), [Classes.lean](Covarion/Classes.lean) | Positivity from a nonnegative shift with finite reachability witnesses, uniqueness of pendant time and deterministic observation, and recovery of one class permutation. A separate emission lemma covers disconnected chains. |
| [Words.lean](Covarion/Words.lean), [Rank.lean](Covarion/Rank.lean), [Gram.lean](Covarion/Gram.lean) | Existence of positive lengths separating all spectral words, the anchored Vandermonde kernel, and nonsingularity of the weighted Gram minor with a consecutive set of positive-weight exponents. |
| [Endpoints.lean](Covarion/Endpoints.lean) | Inversion of the two-block observable with right inverses, and strict trace matching given the pairwise gap of a positive definite joint table. |
| [Tree.lean](Covarion/Tree.lean) | Existence of the two endpoint blocks and singleton branches on any binary tree with at least `6d − 5` leaves. |
| [Binary.lean](Covarion/Binary.lean), [DiscreteRates.lean](Covarion/DiscreteRates.lean) | Separation by the first two generator powers in the binary model, and the dyadic word realization and interpolation for static rates. |

The stochastic tree parameterization and its marginalizations, Kruskal uniqueness, spectral and analytic genericity arguments, the gamma-shape argument, and the final tree-level implications are proved on paper. This is a research draft with a partial formalization.

## Reproduction

With Elan and a standard LaTeX installation, run from this directory:

```sh
lake exe cache get Mathlib.Analysis.SpecialFunctions.Exponential Mathlib.Analysis.Normed.Algebra.MatrixExponential Mathlib.LinearAlgebra.Vandermonde Mathlib.Tactic.Linarith Mathlib.Data.Fintype.EquivFin
lake build
latexmk -pdf paper.tex
```

The Lean toolchain and the mathlib dependency are pinned to v4.19.0. The Lake manifest pins all transitive dependencies.
