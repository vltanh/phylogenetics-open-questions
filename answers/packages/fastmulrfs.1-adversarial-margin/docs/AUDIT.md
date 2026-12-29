# From genealogies to the estimator

[Section 8](paper.pdf) and the [declaration index](../lean/scripts/paper-results.json) map the manuscript results to the proof library.

| Result | Proof and assumptions |
|---|---|
| Split and profile bounds | [Split restrictions](../lean/FastMulRFS/Splits.lean) and [weighted witnesses](../lean/FastMulRFS/Robustness.lean) work with equal-size split systems. The tree representation and published complete-family search rule supply the application. |
| Error probabilities | [Finite probability](../lean/FastMulRFS/Probability.lean) and the [estimator](../lean/FastMulRFS/Estimator.lean) push independent observations to witness, adverse and neutral categories. Exact optimization is an explicit hypothesis. |
| Gene-specific obstruction | [Genealogies](../lean/FastMulRFS/Examples.lean) give a common compressed star. The [common-atom argument](../lean/FastMulRFS/Obstruction.lean) bounds the sum of the risks under both truths. |
| Rate certificate | [Boundary histories](../lean/FastMulRFS/BoundaryHistory.lean) realize the pruning. The [recursion](../lean/FastMulRFS/BirthDeath.lean) uses endpoint and independence identities. The paper derives the process interpretation and traversal cost. |
| Sparse counterexample | [SingletonYHKContract](../lean/FastMulRFS/CounterexampleDefs.lean) specifies jointly observed split probabilities and a defect law. [The transfer](../lean/FastMulRFS/CounterexampleMain.lean) uses cancellation on smaller sets, exact YHK counts, thinning and a complete rival witness. |
| Coverage filters | [CoverageContract](../lean/FastMulRFS/CoverageDefs.lean) specifies clade marginals, a bound on split visibility, defect and absence bounds, and a positive complete rival witness. [Clade comparisons](../lean/FastMulRFS/CoverageMarks.lean), [restriction cases](../lean/FastMulRFS/CoverageSlices.lean) and [rate bounds](../lean/FastMulRFS/CoverageRates.lean) yield the [filtered estimator theorem](../lean/FastMulRFS/CoverageMain.lean). |

The paper derives the continuous-time examples using the branching law, Bernoulli sampling of the ranked tree, surjective marking counts, the clade probability formula and a union bound. It constructs the short-edge coupling and the positive witness histories. Lean takes their finite-law consequences as inputs. For equal rates the complete screen implies survival of both the ingroup stem and the outgroup, which permits conditioning before applying the comparison.
