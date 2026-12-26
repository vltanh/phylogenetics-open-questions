# Exact-ratio QMC

For exact-ratio Quartets MaxCut with both parts of size at least two and weight-preserving marker recursion, the worst-case agreement relative to optimum has infimum $1/3$. Thin unweighted compatible inputs with a unique first split force agreement $(k+1)/(3k+1)$ for every positive integer $k$. Exhaustive cut search takes $O(m2^n+n^2)$ unit-cost operations on $n$ leaves and $m$ records.

The guarantee assumes exact maximization, preservation of every routed record and progress on both sides. It leaves the performance and running time of approximate and randomized implementations open.

Lean proves the six-taxon obstruction, class expansion and Pell bounds in the split model. For the sharp bound it proves the decision inequality, color and sibling identities, variance summation, strictness criterion and parameter estimates. The hierarchy, sampling law, cyclic expansion, recursion and cost analysis are manuscript arguments.
