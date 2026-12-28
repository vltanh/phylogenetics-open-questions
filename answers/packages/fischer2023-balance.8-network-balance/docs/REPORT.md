# Mathematical and Lean scope

The [manuscript](paper.pdf) studies a uniformly chosen forward arc at each vertex of a finite rooted DAG. Conditioning on the endpoint gives a distribution on complete routes. Reversing a path uses the incoming arc flow divided by the head's visitation probability. This expression gives the conditional entropy without enumerating paths. The path calculation and the longest-depth recurrence require linear arithmetic and logarithm operations.

The Sackin-penalized statistic meets the extremal criterion with the tree domain restricted to reduced phylogenetic trees. The caterpillar minimizes its value in that tree class and the star maximizes it across all rooted DAGs with the given leaf count. On trees that admit unary vertices, repeated subdivision of a pendant arc preserves the route entropy and makes the negative depth term arbitrarily low. [Knüver et al., Definitions 1–3](https://doi.org/10.1016/j.dam.2024.07.037)

Each binary level-1 gall has two directed arms with a common entry and one reticulation. Its attached subnetworks begin at the exits of the block. The largest gall gain and the most concentrated exit weights occur at the triangle for the unrestricted class and at the four-cycle for the normal class. Majorization bounds the remaining reward from the exit subnetworks, and the largest prefix masses can be selected in a prefix-closed order. This gives the greedy upper bound and its attaining shape. The [Python check](../checks/ambiguity.py) compares the flow calculation with complete path enumeration and the prefix construction with an exhaustive finite component recursion. Route probabilities are rational and the final logarithms are evaluated numerically.

[NetworkBalance/Verified.lean](../lean/NetworkBalance/Verified.lean) verifies the following statements.

- The recursive leaf, fork and gall representation is feasible exactly when the leaf count is at least one plus the minimum surplus of exits per gall times the prescribed gall count. The existence proof uses a chain of prototype galls and uses ordinary forks to attain each larger leaf count.
- The difference of route and endpoint entropies is the positive-mass-weighted sum of within-group entropies for a finite grouped route law.
- The three-leaf tree and the normal four-cycle example have the same endpoint law in the recursive representation. Their respective route entropy differences are zero and one half.

The graph-to-block representation, the general DAG forward and reverse sums, the Sackin extrema, and the sharp maximum and logarithmic bounds for the prefix construction remain manuscript arguments.
