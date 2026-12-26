# A quadratic parsimony search with selected full TBR cuts

This partial answer to [nakhleh2002-accuracy.3](../../../questions/nakhleh2002-accuracy.3.json) retains one greedy insertion order and searches its full SPR and 2-ECR neighborhoods. It adds complete TBR reconnection searches at eligible cuts within an `O(n²m)` budget for a fixed alphabet, where `n` is the number of taxa and `m` the number of alignment columns.

Two attachment choices with the same Fitch state-set signature at the sites that vary on both components can be represented by the choice with the better remaining score. Direct comparisons of these representatives or a minimum transform give the exact best pair for each selected cut. In the seven-taxon example, greedy insertion scores 189, the best SPR and 2-ECR moves score 173 and 179, and a TBR move reaches the unique global minimum of 172. The comparison of statistical accuracy to DCM-NJ+MP remains empirical.

- [Manuscript PDF](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Primary sources and prior-work audit](docs/SOURCES.md)
- [Exact reconnection and finite-tree checks](checks/verify.py)
- [Draft Lean statements](lean/QuadraticTBR/Main.lean) and [Palomar metadata](lean/palomar/QuadraticTBR/formalization.yaml)
- [Standalone Palomar source archive](palomar-quadratic-tbr.tar.gz)

The project pins Lean and Mathlib. Seven proof obligations remain unfinished. The graph-to-Fitch scoring identity, neighborhood topology and time bounds, and positive probability in the finite-sample RF argument remain manuscript bridges. Lean and Comparator compilation were deferred.

Luay Nakhleh, Bernard Moret, Usman Roshan, Katherine St. John, Jerry Sun and Tandy Warnow posed the question. Ganeshkumar Ganapathy, Vijaya Ramachandran and Tandy Warnow proved the starting neighborhood bounds. The-Anh Vu-Le directed this contribution. OpenAI Codex with GPT-6.2 prepared the mathematical draft, executable checks, and Lean statements.
