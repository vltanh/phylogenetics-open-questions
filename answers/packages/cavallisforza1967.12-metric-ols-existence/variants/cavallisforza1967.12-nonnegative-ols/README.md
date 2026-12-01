# Claimed — Nonnegative ordinary least-squares phylogenies exist for every metric

**Question:** [cavallisforza1967.12](https://github.com/vltanh/phylogenetics-open-questions/blob/f1b72f26a0a0763302ac7caf90e0f060fc6fd719/questions.tsv), Cavalli-Sforza and Edwards (1967), p. 564. **Mathematical status: Claimed.** The pinned Lean build, local axiom audit and default-kernel Comparator passed all 15 algebraic targets. The manuscript proves the graph-level results. No claim of independent peer review or historical novelty.

The question asks whether changing topology can always remove negative ordinary least-squares branch estimates. For metric input the answer is yes for every number of taxa, with a constructive finite algorithm. For general positive dissimilarities the answer is no, with a counterexample for every n ≥ 3.

## Main results

1. For arbitrary dissimilarities and positive pair weights, every global optimum constrained only on internal edges has a binary zero-edge refinement that is an unconstrained least-squares optimum on that topology.
2. For metrics and product-form weights (including OLS), all pendant edges of the resulting fit are nonnegative. Every globally nonnegative optimum has such a refinement. Strict triangles imply positive pendant edges.
3. Finite descent on fixed-topology convex QPs constructs such a tree without global topology optimization; no polynomial-time bound is claimed.
4. A signed-star obstruction shows failure for nonmetric positive inputs of every size. A strict metric quartet also distinguishes unconstrained global optimization over signed trees from the existence theorem.

## Layout and verification

- [Manuscript](docs/paper.tex): self-contained proof and literature discussion.
- [Lean algebraic proofs](lean/NonnegativeOLS/Main.lean). The topology realization, projection existence, contractions and graph-to-sum identities are proved in the manuscript rather than mechanized. Thus this is not a full graph-level formalization.
- [Palomar statements](lean/palomar/NonnegativeOLS/Challenge.lean) and [solution](lean/palomar/NonnegativeOLS/Solution.lean): the 15 exact algebraic statements and their proofs, verified with the [Comparator configuration](lean/palomar/NonnegativeOLS/comparator.json). NanoDa replay is pending.
- [Independent check](checks/verify.py): exact rational checks for all 124 labelled binary topologies on three through six taxa and the strict metric obstruction.
- [Reproduction](REPRODUCE.md), [literature audit](LITERATURE.md), [Palomar manifest](lean/palomar/README.md).

The original question is settled at the mathematical level. The branch-length existence theorem is not a claim that global signed OLS must be nonnegative or that globally optimizing OLS is polynomial. The catalogue and PR map were searched for the exact identifier and related terms; no existing package was found. The PR introduces only this question directory.
