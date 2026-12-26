# Two minimum-weight realizations of the same path multisets

Among unrooted binary level-at-most-two networks, the complete simple-path length multisets on three named leaves force a three-port level-two theta. Its only nonnegative real weightings are two strictly positive assignments, both of total weight 39. The pendant weight at a named leaf distinguishes them. The manuscript also gives open regions with one or two real weightings on the same graph, extends the pair of minimizing classes by forcing cherries, and gives an unattained positive infimum on a two-port diamond. [Manuscript](docs/paper.pdf)

Van Iersel, Moulton and Murakami ask this question for total-weight minimization under complete inter-leaf path multisets. The published unit-edge and weighted shortest-metric results have their own scopes. The companion selected-path package takes one prescribed length per leaf pair. [Source question](https://doi.org/10.1016/j.aam.2020.102075) · [Published scope](../vaniersel2020.7-published-realization-scopes/README.md) · [Selected paths](../vaniersel2020.6-prescribed-paths/README.md)

~~~sh
python algorithm/solve.py algorithm/witness.json
python -B checks/certificate.py
python -B checks/verify.py
python -B checks/independent.py
cd lean
lake build
lake env lean scripts/Audit.lean
~~~

The solver takes a JSON object with a taxon count `n` and `rows` of the form `[i, j, values]` for each pair `0 ≤ i < j < n`. Lists preserve multiplicities. Integers, decimal numbers, and rational strings are read exactly. The output gives feasibility, infimum, attainment and minimizing classes for positive weights.

The Lean project checks the concrete graph and witness weights, the path-row arithmetic, the complete real fibre on the theta, the structural equal-cost swap, and the separate diamond and polytope positivity arguments. The manuscript uses the graph topology-forcing proof to apply the exact theta fibre to all realizations. [Claim map](CLAIM_MAP.md) · [Comparator](lean/palomar/WeightedPaths/comparator.json) · [Credits](docs/CREDITS.md)
