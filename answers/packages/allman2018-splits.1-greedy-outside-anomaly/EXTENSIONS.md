# Expanding the witnesses

Use either caterpillar in the [manuscript](docs/paper.pdf). Replace a by a binary species clade with k+1 leaves for any positive k. This adds k proper internal populations including the stem. Keep the old proper internal lengths and give each added population length log(1000k). Pendant lengths can make the species tree ultrametric. To allow room for the added clade, increase the old divergence times by a common amount.

## Feature correspondence

Orient unrooted splits by their side away from f. The map from enlarged leaves to original leaves sends the full new group to a. It is onto, so taking inverse images preserves and reflects feature membership, disjointness and nesting. The k features of the added clade, including its stem, are forced on successful expansion. They lie within a single fiber. Every lifted old feature meets at least two fibers. Their union with the forced features is a hierarchy of size k+3. This is the binary bound in either setting. The expansion is injective, so the matching and greedy topologies stay distinct.

## Joint law

Proceed upward through the added populations. Conditional on the mergers required so far, exactly two lineages enter the next population. Their probability of failing to merge within that population is 1/(1000k). The product rule gives success probability (1−1/(1000k))ᵏ, at least 1−1/1000. Given success, the single lineage entering the original root population carries the prescribed new clade. Independence of population processes gives the original law on the remaining choices.

For any topology or feature event, its joint probability with success equals the ideal expanded probability times the success probability. The total remaining mass is at most 1/1000. Every decisive comparison has ideal gap greater than 1/250, including comparisons against unsupported features and topologies and against forced features. Even concentrating all remaining mass on the losing event cannot reverse a comparison. Greedy accepts all the forced features, in any order, followed by the lifted greedy features.

Strict margins persist on an open set because the topology probabilities are finite polynomials in the branch survival parameters. The [proof map](docs/FORMALIZATION.md) identifies the hierarchy and probability theorems and the conditional law used by the construction.
