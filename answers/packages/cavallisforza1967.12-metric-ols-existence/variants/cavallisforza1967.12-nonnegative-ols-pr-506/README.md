# Nonnegative ordinary least-squares phylogenies

**Question:** cavallisforza1967.12 (1967, p. 564)  
**Status: Duplicated.** This independent variant proves the same global refinement and pendant sign results recorded in #492. [Canonical residual-block package](../cavallisforza1967.12-nonnegative-ols/README.md).

[Draft paper](docs/paper.md) gives the all-taxon theorem and proofs. Arbitrary dissimilarities admit counterexamples; every metric admits a nonnegative *unconstrained-on-its-topology* OLS tree. Every global minimizer with only internal nonnegativity constraints is OLS on every binary refinement after contraction. This does not require the globally optimal unrestricted signed tree to be nonnegative.

The proof uses residual cross-block sums at every polytomy. The pendant formula and local NNI sign property are due to Hosseini and Wormald (2022).

## Formalization and verification

- `lean/NonnegativeOLS/Core.lean`: Lean proofs of the finite algebraic refinement lemma, perturbation equations, scalar pendant implication and exact triplet and quartet examples.
- `lean/palomar/NonnegativeOLS/{Challenge,Solution}.lean`: matching declarations, comparator configuration, registry metadata. Intentional sorry only in Challenge source. The geometry-to-algebra reduction and minimizer existence are paper-only.
- The Lean v4.37.0-rc1 build and local axiom audits passed for all eleven targets with `propext`, `Quot.sound` and `Classical.choice`. Metadata validates against schema v0.4. Comparator and NanoDa remain pending.

```sh
cd lean
lake exe cache get
lake build
lake env lean palomar/NonnegativeOLS/Solution.lean
```

See [selection and sources](SELECTION.md). No global catalogue file is modified, to keep this PR restricted to one question directory.
