# Certified pairwise search regions for sum-of-pairs alignment

**Claimed · lipman1989.1.** Given any feasible total score, the algorithm produces a safe upper bound on the projected score for each pair. It subtracts excess alignment costs forced among the other pairs. A second test uses the cheapest triple alignments passing through a specified pair grid cell. On four strings the test excludes a cell that every safe scalar pair-cost cap must retain. Both rules preserve every alignment within the supplied total budget. [Original question, “Upper Bounds”](https://doi.org/10.1073/pnas.86.12.4412) · [Draft paper](docs/paper.pdf)

Carrillo and Lipman introduced the rigorous pair-only budget. Schrödl used higher-dimensional subproblem estimates. Colbourn and Kumar developed fractional decompositions and triple packings for global lower bounds. This package uses the target pair in two distinct ways, removing its score to certify a scalar cap and constraining its prefix position to certify a search region. The improvements proved here concern the strength and safety of pruning. [Original pair budget](https://doi.org/10.1137/0148063) · [Higher-dimensional search bounds](https://www.cs.cmu.edu/afs/cs/project/jair/pub/volume23/schroedl05a.pdf) · [Fractional alignment decompositions](https://doi.org/10.1186/1471-2105-8-140)

The reference solver handles unit-cost, column-additive sum-of-pairs alignment of arbitrary strings. The proof applies to weighted projected objectives whenever the stated local scores are valid. The solver computes exact rational packing certificates. Its regression check compares 1,220 cell bounds with complete four-way alignment scores and checks a strict fractional improvement on actual strings. Run the example from the question directory:

```sh
python3 checks/pair_bounds.py 0 1 01 010 --pair 0 3 --budget 9
python3 checks/verify.py
```

**Lean verified.** The pinned full build and all nine targets pass Lean and NanoDa; the enforcing whole-project audit checks 46 declarations with only the standard three axioms. Nine benchmark declarations cover the packing inequalities, scalar cap, cell exclusion, matching primal and dual certificates, path composition, and finite examples. The manuscript invokes standard strong linear-programming duality for the existence of an optimal certificate. [Lean draft](lean/PairBands/Bounds.lean) · [Standalone checker](checks/verify.py)

The standalone Palomar-format package has project path `lean`. [Comparator](lean/palomar/PairBands/comparator.json) · [Submission metadata](lean/palomar/PairBands/formalization.yaml) · [Credits](docs/CREDITS.md)

[Source review and formal boundary](docs/VERIFICATION.md) · [Review packet](SUBMISSION.md) · [Standalone archive](submission.zip).
