# Nonnegative ordinary least-squares phylogenies

**Question:** cavallisforza1967.12 (1967, p. 564)  
**Status:** Claimed (mathematical draft; independent review pending).

[Draft paper](docs/paper.md) gives the all-taxon theorem and proofs. Arbitrary dissimilarities admit counterexamples; every metric admits a nonnegative *unconstrained-on-its-topology* OLS tree. Every global minimizer with only internal nonnegativity constraints is OLS on every binary refinement after contraction. This does not require the globally optimal unrestricted signed tree to be nonnegative.

The 2022 Hosseini–Wormald pendant formula and local NNI sign property are credited. The new proof uses residual cross-block sums at every polytomy.

## Formalization and verification

- `lean/NonnegativeOLS/Core.lean`: uncompiled Lean draft of the precise finite algebraic refinement lemma, perturbation equations, pendant scalar implication, and explicit counterexamples.
- `lean/palomar/NonnegativeOLS/{Challenge,Solution}.lean`: matching declarations, comparator configuration, registry metadata. Intentional sorry only in Challenge source. The geometry-to-algebra reduction and minimizer existence are paper-only.
- Lean and Mathlib pinned to v4.37.0-rc1, as in the Fischer–Pott reference. No kernel build, axiom audit, or comparator run was performed. Submission layout is provisional, not an actual validated Palomar submission.

```sh
cd lean
lake exe cache get
lake build
lake env lean palomar/NonnegativeOLS/Solution.lean
# With Comparator installed:
lake env lake comparator --config=palomar/NonnegativeOLS/comparator.json
```

See [selection and sources](SELECTION.md). No global catalogue file is modified, to keep this PR restricted to one question directory.
