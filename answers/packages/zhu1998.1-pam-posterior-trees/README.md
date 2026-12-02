# Distance trees from alignment-integrated PAM marginals

**Question** [zhu1998.1](../../../questions/zhu1998.1.json)

The [manuscript](docs/paper.pdf) takes the finite PAM distance posterior from the Bayes block aligner for each taxon pair. It fits a distance tree by minimizing expected absolute path error, a sum that can be evaluated from the marginal posteriors alone. A fixed-topology linear program gives the optimal edge lengths. Nearest-neighbor interchange searches topology space. A worked example fits a resolved quartet even though the six posterior mean distances form a star.

For four taxa the method can also bound each split probability over all joint distance laws compatible with the given margins and nonnegative tree edge lengths. A reduced linear program gives sharp bounds when the input supports ensure the triangle inequalities. With general supports the direct enumeration gives sharp bounds and the reduced program gives outer bounds. The example has two coherent joint laws with the same six marginals and different most probable splits.

From the package directory, install the pinned numerical dependencies and run the example and checks.

~~~sh
python -m pip install -r checks/requirements.txt
python checks/trees.py checks/example.json
python checks/trees.py checks/example.json --full-quartet
python checks/verify.py
~~~

The input contains an ordered `taxa` list and `marginals` keyed by zero-based taxon pairs such as `"0,1"`. Each marginal is a list of `[PAM value, probability]` entries. Decimal and rational strings are accepted and probabilities must sum exactly to one. Supply this table from the upstream aligner on a common PAM scale. The numerical solver reports a tree at an NNI local optimum up to its configured comparison tolerance. Zero internal lengths represent unresolved edges. For four taxa the default output labels the quartet scope. A `null` interval table denotes solver-reported infeasibility for that scope.

The [draft Lean statements](lean/PamPosteriorTrees/Main.lean) match the separable decision risk, quartet geometry, reduced law equivalence and examples. The proof uses exact real arithmetic. The reference program uses floating-point LP optimization and the tests include exact rational calculations. Ten Lean proof bodies remain unfinished. The [standalone Palomar archive](submission.zip) holds the manuscript, checks and pinned Lean source. Lean and Comparator compilation were deferred.
