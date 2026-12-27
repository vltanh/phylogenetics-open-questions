# Nonnegative ordinary least-squares branch lengths exist for every metric

**Question:** cavallisforza1967.12 (1967), [Cavalli-Sforza and Edwards, Evolution 21, p. 564](https://doi.org/10.1111/j.1558-5646.1967.tb03411.x).
**Status: Duplicated.** This package independently proves the balanced projection and metric OLS result recorded in #515. The pinned Lean build and local axiom audits passed for all six targets. [Canonical balanced projection package](../cavallisforza1967.12-balanced-least-squares/README.md).

For every finite metric (indeed pseudometric) on at least three taxa, some unrooted binary topology has an ordinary, *unconstrained* least-squares solution with every edge length nonnegative. More strongly, the globally optimal nonnegative least-squares fit is attained by such a topology, and every binary refinement of an optimum with signed pendants and nonnegative internal edges is an ordinary least-squares optimum on that topology. On strict triangle metrics its pendant edges are positive. General positive dissimilarities need not have this property; the three distances 1,1,4 (squared Euclidean) give a negative pendant. Even for strict Euclidean metrics the globally best *signed* fit can have a negative internal edge; the quartet with within-pair distances 3 and cross distances 5/2 is an example.

## Prior work and novelty boundary

The original question explicitly permits negative lengths in the fixed-topology normal equations and asks whether a change of form can remove them. Nonnegative regression alone is therefore not the answer. [Hosseini and Wormald (2022), §2.3 and §3.2](https://doi.org/10.1002/net.22090) prove that an NNI can make a negative internal edge positive but identify the difficulty that adjacent lengths can become negative. They also give the pendant formula used here. [Felsenstein (1997)](https://doi.org/10.1093/sysbio/46.1.101) treats constrained fitting. No global existence theorem in the scope above was found in these sources or the targeted search; this is not a proof of novelty. The repository catalogue marks the question open; exact ID and topic searches in drafts.tsv, code and all-state PR search yielded no earlier package.

## Proof and package

The paper proves the projection lemma using a positive dependence of all feasible refinements at a multifurcation. Contract all zero internal edges of a global internal-nonnegative fit (pendants signed). For each vertex of degree k, every incident split is a two-sided direction, every new split is a positive direction, and the sum of all oriented nontrivial cut vectors equals 2^(k-2) times the sum of singleton cut vectors. The residual is therefore orthogonal to every new split. A binary refinement solves the unconstrained normal equations. Averaged triangle inequalities force every pendant length nonnegative.

- [Manuscript source](docs/paper.tex): full mathematical proof and examples.
- [Lean core](lean/PositiveOLS/Core.lean): nearest-point existence, balanced local directions and least-squares optimality on the span of a refinement; the pendant inequality is also stated.
- [Challenge](lean/palomar/PositiveOLS/Challenge.lean) and [Solution](lean/palomar/PositiveOLS/Solution.lean): same statements.
- [Palomar metadata](lean/palomar/PositiveOLS/formalization.yaml), [Comparator configuration](lean/palomar/PositiveOLS/comparator.json).
- [Exact checks](checks/verify.py): verifies the cut-vector identity for degrees 3–10 and the rational quartet normal equations.

The Lean targets cover the abstract projection, local directions and scalar pendant inequalities. The manuscript supplies the closedness, contraction and cut-vector arguments for actual phylogenetic trees. Comparator and NanoDa validation remain pending.

Run `python3 checks/verify.py` for the finite exact checks and `latexmk -pdf paper.tex` in `docs/` to render the manuscript. In `lean/`, run `lake exe cache get`, `lake build` and `lake env lean scripts/Audit.lean`.
