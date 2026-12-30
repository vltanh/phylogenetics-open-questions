# Proof map

The labels refer to the [manuscript](paper.tex). The [proof dependencies](paper_routes.tsv) list the results cited by each proof.

## Route ambiguity in rooted phylogenetic networks

The verified paper covers entropy scaling and grouping, path probabilities and flows on finite rooted simple DAGs, both entropy sums, the tree characterization, the sharp local bound including equality, and the example and feasibility theorem in the recursive component model. The separate extremal manuscript studies longest-path Sackin depth and greedy maximization. Its optimization and complexity claims are outside the Lean comparison.

The proofs enumerate complete paths with a depth budget justified by the vertex order. Summing a vertex cost less its expected continuation gives flow conservation. The entropy identity cancels interior vertex terms. Strictness of the logarithm bound yields the exact equality condition. Finite tests compare path enumeration with the flow recursion, including unequal parent flows and the isolated root.

[Challenge](../lean/palomar/NetworkBalance/Challenge.lean) · [Solution](../lean/palomar/NetworkBalance/Solution.lean) · [Comparator](../lean/palomar/NetworkBalance/comparator.json)

| Paper | Verified declaration |
| :--- | :--- |
| groups | [`NetworkBalanceChallenge.entropy_scale`](../lean/palomar/NetworkBalance/Solution.lean#L8) |
| groups | [`NetworkBalanceChallenge.entropy_of_groups`](../lean/palomar/NetworkBalance/Solution.lean#L12) |
| example | [`NetworkBalanceChallenge.equal_endpoints_distinct_entropy`](../lean/palomar/NetworkBalance/Solution.lean#L17) |
| feasible | [`NetworkBalanceChallenge.slots_le_leaves`](../lean/palomar/NetworkBalance/Solution.lean#L22) |
| feasible | [`NetworkBalanceChallenge.feasible`](../lean/palomar/NetworkBalance/Solution.lean#L26) |
| visits | [`NetworkBalanceChallenge.routes_mass`](../lean/palomar/NetworkBalance/Solution.lean#L31) |
| visits | [`NetworkBalanceChallenge.cost_balance`](../lean/palomar/NetworkBalance/Solution.lean#L35) |
| visits | [`NetworkBalanceChallenge.occupancy`](../lean/palomar/NetworkBalance/Solution.lean#L39) |
| visits | [`NetworkBalanceChallenge.visits_pos`](../lean/palomar/NetworkBalance/Solution.lean#L43) |
| flow | [`NetworkBalanceChallenge.forward_entropy`](../lean/palomar/NetworkBalance/Solution.lean#L46) |
| flow | [`NetworkBalanceChallenge.twoEntropySums`](../lean/palomar/NetworkBalance/Solution.lean#L50) |
| sharp | [`NetworkBalanceChallenge.zeroExactlyTrees`](../lean/palomar/NetworkBalance/Solution.lean#L54) |
| sharp | [`NetworkBalanceChallenge.sharpLocalBound`](../lean/palomar/NetworkBalance/Solution.lean#L58) |
