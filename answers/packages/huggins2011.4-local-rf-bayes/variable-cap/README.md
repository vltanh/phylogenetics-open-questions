# Computing capped Robinson–Foulds consensus

For the local split-based estimator of Huggins et al., minimizing total capped RF loss is NP-complete in its decision form with the cap supplied as input. Hardness holds even for uniform observations of binary trees of one unlabelled shape. Every variable split conflicts with only one other observed split. The decision may be an arbitrary unresolved tree or may be required to be binary. [Manuscript](docs/paper.pdf) · [TeX](docs/paper.tex)

Huggins et al. introduced the loss in their Discussion, p. 538. The earlier question package characterized all finite-posterior minimizers in the unrestricted action space and the path from posterior modes to ordinary RF medians. It supplied an algorithm polynomial at every fixed cap. The new reduction uses the NP-hard sign-matrix threshold in Gillis and Vavasis, Theorem 1 (P1). McMorris and Steel’s main theorem treats the ordinary binary-output median. Neither result supplies the capped-tree reduction or the arbitrary-output rounding. Targeted searches of primary literature and open and closed PRs found the earlier unrestricted result in #111. No separate published open-problem list containing this exact question was identified. [Question source](https://doi.org/10.1093/sysbio/syr021) · [Earlier PR](https://github.com/vltanh/phylogenetics-open-questions/pull/111) · [Sign-matrix theorem](https://doi.org/10.1287/moor.2017.0895) · [Ordinary binary median](https://doi.org/10.1007/978-3-642-51175-2_14)

## Algorithms

- `solver.py matrix.json` reads a nonempty rectangular sign matrix, forms its antipodally paired profile implicitly and returns the optimal tree's nontrivial anchored split sides, optimal total loss and cap. An example matrix is `[[1,1,-1],[1,-1,1]]`. For an m-by-d matrix the time to select the signs is O(md 2^min(m,d)). [Solver](solver.py)
- `binary_consensus.py profile.json` solves the general binary-output problem for any common-taxon profile, including polytomies, nonnegative rational weights and a positive rational cap. For example, `{"taxa":5,"trees":[[3],[5],[]],"weights":["1/2","1/3","1/6"],"cap":2}` has four ingroup taxa and a fifth outgroup. Each nontrivial split is encoded by the bitmask of its side away from the outgroup. The algorithm enumerates subsets of a vertex cover of the observed incompatibility graph, where the endpoints of a greedy maximal matching furnish the cover. [Solver](binary_consensus.py)

The hard family has midpoint cap equal to half the diameter of its support. The paper does not determine whether general data admit a fixed-parameter algorithm in the cap, or establish predictive gains on sampled biological data.

## Formalization

The Lean definitions use finite anchored split sides. A nontrivial side is proper and contains at least two ingroup taxa. Nested or disjoint sides give a hierarchy. The inclusion tree of the sides, singleton taxa and full ingroup recovers the underlying tree upon attaching the outgroup. Cardinality n−3 distinguishes binary trees on n taxa. These facts give the representation bridge to the original graph formulation. The code defines both clashing cherries and every common split on the explicit caterpillar backbone. [Definitions](lean/CappedRF/Defs.lean)

| Manuscript statement | Draft Lean declaration |
|---|---|
| Section 2, binary corner and corner distances | `cornerBinary` and `cornerDistance` |
| Lemma 1, arbitrary positive cap, nonnegative weights and unconstrained hierarchy | `roundDecision` |
| Theorem 2, signed paired-profile score | `pairedScore` |
| Corollary 3, exact threshold reduction under both output conventions | `decisionEquivalence` |
| Theorem 5, maximal observed split set at a binary optimum | `maximalOptimum` |

All six listed library proofs contain an explicit `sorry`. The Challenge has the same six intentional placeholders. The Solution delegates to the six library declarations. The manuscript proves the general results and algorithmic bounds. The draft does not encode machine complexity or the external sign-matrix hardness proof. [Theorem source](lean/CappedRF/Results.lean) · [Palomar metadata and targets](lean/palomar/CappedRF/)

## Checks and attribution

`python checks/verify.py` checked 170 paired sign matrices, 16 unpaired profile and cap cases, and 150 general binary-output profiles. At five and eight taxa the tests enumerate all 26 and 39,208 unrooted trees, including every polytomy. They score the split sets by literal symmetric difference. The general-profile tests compare the returned binary trees with exhaustive minimization over all binary decisions on six taxa.

The TeX was rendered with pdfLaTeX, and the Palomar metadata, module headers and target signature consistency were checked statically. Lean elaboration, compilation, kernel and axiom checks, Comparator and registry submission are deferred. The project is in `lean/` with a pinned manifest. Intended future commands include `lake build` and `lake env lake comparator --config=palomar/CappedRF/comparator.json` after the six proofs are filled.

The Formal Phylogenetics project provided the catalogue and research direction. OpenAI Codex developed this reduction, manuscript, source and checks. The cited authors are credited for the local loss, ordinary median results and matrix norm theorem. No human verification is claimed. Apache-2.0.
