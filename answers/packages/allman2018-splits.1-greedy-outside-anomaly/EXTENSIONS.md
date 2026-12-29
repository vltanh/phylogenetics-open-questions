# Every number of taxa at least six: a hand proof

This note strengthens the six-taxon separation to an unbounded class. The exact
six-taxon certificate and scalar contamination bound have Lean proof drafts.
The tree expansion and its stochastic coupling below have not been formalized;
they are not included in the Palomar theorem claim.

Fix `n >= 7` and put `k = n - 6`. Replace taxon `a` of the six-taxon species tree
by any rooted binary clade with `k+1` leaves. Give each of its `k` internal
populations, counting its stem, length

`L = log(1000*k)`.

Other proper internal branch lengths remain those of the six-taxon witness.
Choose pendant lengths so that this is a temporal species tree; the original
species divergence times may all be shifted upward by a common constant without
altering any of their proper internal lengths.

Let E be the event that, successively from the tips upward, the two lineages
entering each added internal population coalesce before leaving it. The Markov
property and independence between populations give

`Pr(E) = (1 - 1/(1000*k))^k >= 1 - 1/1000`.

On E the new clade has its species-tree topology and contributes exactly one
lineage to the original six-taxon process. Conditional on E, all other gene-tree
choices have the original six-taxon law: the random variables governing the
added populations are independent of the original population processes.
Consequently the expanded gene-tree law is

`P_new = (1-epsilon) E_* P_old + epsilon R`, with `0 <= epsilon <= 1/1000`,

where `E_*` denotes the injective deterministic expansion of each old topology
and R is some probability law on enlarged topologies. This expression is a
coupling identity, not an assumption that conditional routes remain independent.

For an expanded rival topology, the matching probability exceeds its probability
by at least `(1-epsilon)*delta - epsilon`, where `delta > 1/250` is the old
modal margin. This is positive. A topology outside the image has probability
at most epsilon, whereas the expanded matching tree has probability at least
`(1-epsilon)*0.0645 > epsilon`. Thus the expanded matching tree remains uniquely
modal among *all* enlarged topologies, including those that break the new clade.

There are exactly k forced new splits in every topology in the image of E.
Each has probability at least `1-epsilon`; they are mutually compatible and
compatible with all embedded old splits. Embedded old split probabilities
change by at most epsilon, and their maximum is at most `0.6048+epsilon`.
Any other split has probability at most epsilon. Hence greedy consensus first
accepts all k forced splits, in any order. It then accepts the embedded old
splits `ef`, `ab`, and `cd` in that strict order, because every relevant old gap
exceeds `1/250 > 2*epsilon`. This produces `k+3=n-3` compatible splits and an
incorrect binary tree.

The separation therefore exists with finite positive internal lengths for every
n >= 6. Each construction has strict modal and decisive greedy comparisons, so
it persists on a nonempty open set of lengths. Ties among the forced new splits
are harmless because these splits are mutually compatible.

The general family, rather than only a fixed-size phenomenon, is the intended
strengthening. Remaining formal work is to define the tree expansion map and
prove its split correspondence and MSC coupling in Lean.
