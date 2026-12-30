# Certified component messages for best-tree network likelihood

[Paper](docs/paper.pdf) · [Lean proof map](docs/FORMALIZATION.md) · [Verification](VERIFICATION.md)

**Partial answer to `jin2006.1`.** For best-tree site likelihood, replacing a component table by statewise maxima can overestimate the optimum by a factor exponential in the number of galls. On the exhibited binary scaffolds, choosing every transfer is optimal and is uniquely optimal as soon as the scaffold branches. For heterogeneous four-state tables with a common state order, a linear scan finds an exact representative for decreasing contexts whenever one exists. Representatives compose under joins preserving that order in both messages and contexts.

## Which messages can be discarded

A component can use its statewise maximum against a fixed nonnegative context exactly when a feasible switching attains every positive-weight coordinate. The example shows why ignoring this condition can multiply the error at every gall.

For a known decreasing context, compare cumulative coordinate sums in the shared state order. The [representative test](checks/ordered.py) maximizes the sum of these prefixes and checks all the prefix inequalities. If no representative passes, keep the feasible table for further processing. The [reference calculation](checks/verify.py) includes unpruned and dominance-pruned versions.

The score sums ancestral states for each fixed switching. The algorithm is linear in supplied table size and tree size for certified joins of constant arithmetic cost. General table construction, topology search, branch optimization and mixture likelihood remain separate. NetRAX exploits reuse of displayed-subtree likelihoods.

Lean verifies the finite gall, amplification, exact tables, all-transfer optimum, uniqueness, prefix criterion and composition. The paper explains the graph construction and arithmetic cost. Independent checks prune literal switched DAGs and enumerate ordered contexts and candidate tables.

The [site likelihood](https://doi.org/10.1093/bioinformatics/btl452) uses inheritance weights. [NetRAX](https://doi.org/10.1093/bioinformatics/btac396) exploits shared subtrees, and [Mauá and de Campos](https://icml.cc/2012/papers/728.pdf) study component tables for marginal MAP.
