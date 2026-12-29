# Literature and source audit

Steel and Penny's §9.4, p. 168 asks how the two minima for a given tree grow with the number of leaves when the state space is bounded. The finite cherry bound applies to each target tree. Combined with the following published results, it gives uniform logarithmic growth for maximum parsimony and uniform linear growth for homoplasy-free identification. [Original question, p. 168](https://www.math.canterbury.ac.nz/~m.steel/Non_UC/files/research/max_pass.pdf#page=6)

- Chai and Housworth construct a logarithmic number of binary characters that uniquely recover any given phylogeny by maximum parsimony. The publisher abstract states this explicitly, and Mike Steel's challenge page credits the solution. The manuscript cites the construction. [Publisher abstract](https://doi.org/10.1007/s11538-010-9579-3) · [Steel's challenge page](https://www.math.canterbury.ac.nz/~m.steel/challenges.shtml)
- Semple and Steel prove the lower bound $\lceil(n-3)/(q-1)\rceil$ for convex characters with at most $q$ states. The $n-3$ binary internal splits give a matching linear-order upper bound at any fixed alphabet size. [Semple and Steel, Proposition 4.2](https://www.math.canterbury.ac.nz/~m.steel/Non_UC/files/research/multi-state.pdf#page=6)
- Bordewich and Semple prove exact equality with the lower bound for every binary tree of sufficient size at each fixed alphabet size. The threshold for $q=4$ is 13. [Bordewich and Semple, Theorems 1.1–1.2](https://www.math.canterbury.ac.nz/~c.semple/papers/BS15a.pdf#page=2)
- Long and Wang's preprint reports thresholds 8 and 16 for $q=3$ and $q=5$. Li and Long's preprint gives an explicit $O(q\log q)$ upper bound on the threshold for $q\ge4$. [Long and Wang](https://arxiv.org/abs/2508.15533) · [Li and Long](https://arxiv.org/abs/2606.06905)

The exact value of the maximum-parsimony minimum for an individual tree remains outside the growth-rate result.
