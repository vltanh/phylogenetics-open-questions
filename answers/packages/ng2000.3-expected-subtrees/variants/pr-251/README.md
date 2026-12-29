# Uniform half-probabilities for rooted triples

Given Betweenness constraints, the anchor construction prescribes a probability of one half for each requested rooted triple. A satisfying order gives an equal mixture of opposite caterpillars. Sorting by ancestor depths and breaking ties in opposite orders gives an approximate converse. If every probability is at least $1/2-\varepsilon$, an order violates at most a $9\varepsilon$ fraction. Including the reverse comparison of the last and middle labels reduces this bound to $8\varepsilon$.

The [paper](docs/paper.pdf) derives NP-hardness with a constant promise gap. This partial answer covers prescribed confidence levels through one half, including the restriction to triples with the same marginal. The [formal scope](docs/FORMALIZATION.md) maps statements to proofs. The [verification instructions](VERIFICATION.md) include literal restriction and exact extremal examples.
