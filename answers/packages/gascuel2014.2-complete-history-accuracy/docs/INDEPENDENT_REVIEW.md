# Mathematical checks

An attached subtree pays its Fitch score plus the cost of leaving the Fitch set. Grouping by root cost gap isolates the product of the child singleton weights. This product is largest with a singleton child and smallest with a two-leaf child. Its coefficient gives the exact prior threshold. The exponential uniform-prior bound controls the difference at every prior. For heterogeneous transitions, grouping by rounded messages preserves multiplicities. Nonnegative sums and maxima preserve the weaker factor while products multiply the factors, giving a relative guarantee.

The literal enumerator maximizes actual joint mass for each observed pattern. The edge-event oracle sums those masses separately by event before maximizing. The distinction matters whenever different hidden assignments imply the same event. The examples include zero transition weights, degenerate priors, ties and asymmetric stochastic matrices.

Lean proves optimality for actual binary assignments, uniform-prior randomized and edge bounds, the score enumeration and limiting laws. For arbitrary priors it proves the optimum, split formula, gain criterion, extremal product bounds and uniform error. For heterogeneous transitions Lean proves the error bound for the rounding operations. The pruning interpretation, event kernels, histogram algorithm and bit complexity are manuscript arguments.
