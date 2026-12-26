# Crossing arcs with two deletion budgets

[Manuscript (PDF)](docs/paper.pdf) · [TeX](docs/paper.tex) · [Research and formalization notes](docs/REPORT.md) · [Palomar metadata](lean/palomar/CrossingDeletion/formalization.yaml)

**Partial for `gramm2003-consensus.23`.** If the second input has no pair of crossing arcs, an exact algorithm takes time $O(4^{k_A}3^{k_B}(n+1))$. For two crossing inputs the problem is fixed-parameter tractable when the parameters are the deletion budget and the smallest number of arcs whose removal makes either input nested. The classification in terms of deletions alone for the second case remains open. [Gramm, Chapter 8, §8.4, question 2](https://d-nb.info/973911271/34)

[The search code](checks/solver.py) accepts words with zero-based positions and a matching of sorted endpoint pairs, sorted lexicographically. `mixed(A,B,kA,kB)` assumes that B is nested. `near_nested(A,B,kA,kB)` accepts matchings on both words. The reference nested subroutine uses a simpler recursion than the published subroutine used in the complexity bound.

Run the finite checks with `python3 -B checks/check.py`. The standalone package includes the paper, the executable checks and a pinned Lake project in `lean/`. The library has five unfinished proofs. Lean compilation, axiom audit and Comparator execution are deferred.

[Two-sided alignment with few viable matches](candidate-matches/README.md) gives a complementary algorithm for two crossing inputs, including instances having arbitrarily many crossing arcs to remove on both sides.
