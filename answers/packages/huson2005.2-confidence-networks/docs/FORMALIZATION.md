# Proof map

[Paper](paper.pdf) · [TeX](paper.tex) · [Declaration table](theorem-map.tsv) · [Proof references](paper_routes.tsv) · [Verification](VERIFICATION.md)

The declaration table gives the library proof, file and Comparator name for each formal target. The paper labels below refer to the named statements. [Defs](../lean/ConfidenceNetworks/Defs.lean), [GroupedDefs](../lean/ConfidenceNetworks/GroupedDefs.lean), [SiteDefs](../lean/ConfidenceNetworks/SiteDefs.lean) and [Statements](../lean/ConfidenceNetworks/Statements.lean) define the public interfaces without importing package proofs. The definitions of the Gaussian targets in the independent statement namespace and the proof namespace agree by reduction.

## Sites and distances

| Label | Lean source | Argument |
| --- | --- | --- |
| `lem:circular` | [Circular](../lean/ConfidenceNetworks/Circular.lean) | Cyclic jumps and linear inversion of the whole split matrix |
| `lem:site` | [Fair](../lean/ConfidenceNetworks/Fair.lean), [Lottery](../lean/ConfidenceNetworks/Lottery.lean) | Order-connectedness of the accepted set and box probabilities for the uniform bits and tie variable |
| `lem:tie` | [Fair](../lean/ConfidenceNetworks/Fair.lean) | Count masses summed over Boolean words and telescoping intersection lengths |
| `thm:sites` | [Sites](../lean/ConfidenceNetworks/Sites.lean) | Fair word after marginalization, product law of disjoint finite site samples |
| `prop:mean`, `prop:pair` | [Sites](../lean/ConfidenceNetworks/Sites.lean), [Distance](../lean/ConfidenceNetworks/Distance.lean) | Mean scores, logarithmic ratio and independent pair products |
| `thm:power` | [SitePower](../lean/ConfidenceNetworks/SitePower.lean) | Likelihood ordering below one half, lower-tail cap, factorization of square-root affinity |

The site definitions model a block of length `n` as a function on `Fin n`. The measure of `siteInterval` membership is evaluated over a product of independent continuous uniform measures. `allSiteProbability` sums over independent observation arrays, with independent auxiliary draws integrated coordinate by coordinate. `fair` sums over words with a specified number of heads, giving the combinatorial count used by the code.

## Gaussian measurements

| Label | Lean source | Argument |
| --- | --- | --- |
| `lem:helmert` | [Contrasts](../lean/ConfidenceNetworks/Contrasts.lean), [Helmert](../lean/ConfidenceNetworks/Helmert.lean), [Gaussian](../lean/ConfidenceNetworks/Gaussian.lean), [Results](../lean/ConfidenceNetworks/Results.lean) | Weighted orthogonality, transformed characteristic function, independence, identical laws and standardized coordinates |
| `lem:rank` | [Order](../lean/ConfidenceNetworks/Order.lean), [Coin](../lean/ConfidenceNetworks/Coin.lean), [Uniform](../lean/ConfidenceNetworks/Uniform.lean) | Order-statistic threshold, normalized rank mass, permutation invariance, almost sure injectivity and uniform ranks |
| `thm:groups` | [Blocks](../lean/ConfidenceNetworks/Blocks.lean), [Student](../lean/ConfidenceNetworks/Student.lean), [Groups](../lean/ConfidenceNetworks/Groups.lean) | Independent row blocks, common atomless studentized coordinate law and implementable coverage event |
| `thm:rectangle` | [Maximum](../lean/ConfidenceNetworks/Maximum.lean), [Scores](../lean/ConfidenceNetworks/Scores.lean), [Rectangle](../lean/ConfidenceNetworks/Rectangle.lean) | Finite maxima and equivalence of clipped coverage to the rank rule |
| `thm:marginal` | [Condition](../lean/ConfidenceNetworks/Condition.lean), [Cdf](../lean/ConfidenceNetworks/Cdf.lean), [Rectangle](../lean/ConfidenceNetworks/Rectangle.lean) | Independent threshold and standard normal absolute probability |
| `thm:balance` | [Balance](../lean/ConfidenceNetworks/Balance.lean) | Strict order of the integrated response to the scale ratio |
| `cor:selection` | [Rectangle](../lean/ConfidenceNetworks/Rectangle.lean) | Projection by event inclusion, independent pilot by measurable preimage |

Row zero has unknown mean error. The proofs check that calibration thresholds and denominator scales exclude this row. The grouping hypothesis is an injection with its first slot at row zero. Consecutive blocks give the injection `arrange`. The reported grouped intervals ignore a zero denominator in the specified coordinate. Such an event has probability zero under the assumptions.
