# Verification and formalization scope

The examples use the absence of a nontrivial block with exactly one outgoing arc whose head reaches every leaf. They allow mixed reticulation and branching vertices. The root convention requires that the lowest stable ancestor of the whole leaf set be the root. [Van Iersel and Moulton, §2](https://doi.org/10.1007/s00285-013-0683-5), [Huber et al., Mathematical Definitions](https://doi.org/10.1093/sysbio/syu076)

The executable check computes biconnected components by low-link search and obtains each trinet from directed paths below its lowest stable ancestor. It checks the explicit family and enumerates small normalized DAGs in a topological order to check the recoverability implications and prefix-rank bound.

[Lean](../lean/NonbinaryTrinets/Proof.lean) proves that the last attachment port is the lowest stable ancestor for each selection of at least two leaves, so every trinet of a tower is the corresponding star. Lean also proves failure of root recoverability for a nonempty tower, pairwise nonisomorphism, and the rank and outgoing-arc identities of individual stages. The manuscript proves the maximal-block classification, normalization and the general recoverability implications.

Run `lake build` from `lean/` and `lake env lean scripts/Audit.lean` for the axiom audit. The [Comparator configuration](../lean/palomar/NonbinaryTrinets/comparator.json) names the kernel-checked statements.
