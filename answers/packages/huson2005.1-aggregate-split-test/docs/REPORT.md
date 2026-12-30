# Scope and assumptions

[Huson and Bryant](https://doi.org/10.1093/molbev/msj030) ask about efficiency and power on pages 254 and 263. Their confidence networks on pages 257 to 258 encode uncertainty in split weights, including zero weights. The Appendix on page 265 describes a bootstrap calculation. The [paper](paper.pdf) gives direct calibrations for the following experiments.

## Independent sites

Each site is a bounded vector with entries in the unit interval, a common mean vector and arbitrary within-site dependence. The site vectors are independent. The compatible null for a distance matrix is a nonnegative sum of cut distances with pairwise compatible positive support. At the mismatch interface this is a hypothesis about **expected mismatches**. Even a tree substitution process need not have additive expected mismatches.

Pair weights defining the confidence region, a capacity multiplier and the exponential parameter must be fixed independently of the analyzed sites. Weighted quartets and their orientations can depend on those sites subject to the pair constraints. The size bound applies to any feasible witness. A search that misses a large witness need not attain the power guarantee. The [panel evaluator](../checks/sites.py) uses the best orientation in each quartet and checks the supplied weights. The general search over weights is a linear program.

The simultaneous confidence intervals target split coefficients in all circular orders representing the population distance. This permits selecting among representing orders using the data. For other orders the untruncated contrasts estimate signed coefficients. Clipping a negative coefficient to zero changes that estimand.

## Split scores

The circle is fixed, or selected independently under the stipulated conditional law. All internal circular splits have scores, including absent splits. The additive noise law is independent of the signal. Its coordinates may be dependent for the supremum formula and simulation bound. Simulated noise vectors must be independent draws from that law. Fitting a bootstrap law on the analyzed data requires separate error control.

The explicit mixture, weighted-tree coverage and power comparison use independent standardized normal scores with known unit noise variance. Exact size means a supremum over compatible means. The weighted-tree set has at least the advertised joint coverage, with equality when the positive support has full compatible size. It can be empty. The common-mean detection scale and the finite power separation concern dense alternatives. The results do not imply a gain against every sparse conflict.

## Implementation boundaries

The proofs establish the scalar interval recurrence, optimality, residual identity, error and power bounds and confidence membership criteria in mathematical form. Complexity estimates count arithmetic operations. The optional lexicographic extension for unresolved candidates, floating-point quantiles, witness search strategy, applied model choice, numerical illustrations and Python behavior lie outside Lean. The [verification guide](VERIFICATION.md) explains the executable comparisons.
