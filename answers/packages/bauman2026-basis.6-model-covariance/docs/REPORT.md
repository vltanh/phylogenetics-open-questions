# Mathematical and Lean scope

The [PDA note](PDA.md) derives the uniform-model means and covariances from published finite identities. The [manuscript](paper.pdf) gives a direct Catalan contraction formula and a separate calculation for size-dependent Markov branching. The local covariance formula assumes the daughter subtrees are independent conditional on their sizes and have the corresponding size-specific laws. In the biased-speciation application, the total mass in each daughter group is constant. Separate streams of within-group choices and fresh independent split fractions give the same size-conditioned independence in the published growth model. The integer size of the root group is a binomial count mixed over the root fraction. Endpoint fractions give a caterpillar through its unique positive-mass lineage. [Bauman and Rosenberg, biased-speciation model, Section 2.2](https://doi.org/10.1007/s00285-026-02465-4)

In the covariance proof, revealing splits in a parent-before-child order makes the split size known before its residual is exposed. Conditional centering gives orthogonality across split steps. Positivity on reachable splits identifies zero-variance weights with the differences of size potentials. Under full support, comparing splits of the same total size gives the clade-rank formula. The direct PDA count contracts marked fringe occurrences and distinguishes the coincident, nested and disjoint cases.

[ModelCov/Verified.lean](../lean/ModelCov/Verified.lean) proves the following claims under Lean `v4.37.0-rc1` and the pinned Mathlib revision.

- The list enumeration contains each plane full binary tree of the specified leaf size exactly once.
- The product law of an arbitrary normalized plane split table sums to one in each size.
- The Catalan split law is normalized and the probability of each plane tree is the reciprocal of the number of enumerated trees of its leaf size.
- A size potential with leaf value zero telescopes on every tree. When a split weight agrees with that potential on the supported daughter types, its covariance with every additive split weight vanishes at the given tree size.

Lean proofs remain open for the fixed-clade and conditioned fringe moment identities, the local residual covariance calculation, the mixed-binomial equivalence with the mass-growth process, the direct Catalan covariance cells, and the reverse implication and ranks in the potential theorem. The finite program in [checks/kernel.py](../checks/kernel.py) compares the arithmetic formulas and covariance ranks with small tree enumerations under PDA, Yule, a nonsymmetric random split fraction and a deterministic endpoint model.
