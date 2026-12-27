# The finite even-tree conjecture

For every $1\le k\le n$, the even rooted binary tree $E_n$ maximizes the number of leaf subsets inducing $E_k$ among all rooted binary trees on $n$ leaves. For $k=5$ equality holds exactly when every subtree with at least five leaves has child sizes differing by at most one. For $k=8$, a root split of four and six can tie the equal split.

Recombining grandchildren requires the nonnegativity of the second-order minors only for patterns up to the ceiling half of the target size. For that smaller cutoff, deletion bounds the relative first differences and doubling bounds the fraction of copies internal to a child. The resulting positive separation of consecutive differences implies the required order, so induction on the pattern size closes. The unbalanced tie at eight leaves in a host of size ten demonstrates why general uniqueness would be stronger.

The split comparison expands into nonnegative linear terms and a quadratic term that vanishes or factors as a product of ordered minors. Deletion and doubling follow from split inequalities at the current cutoff. Strong induction on host size separates the relative differences of successive pattern counts and yields the minor inequalities. Pattern induction uses only smaller cutoffs. The subset proof sums indicator identities over Boolean choices, distinguishing empty sides and suppressing unary vertices.

The [paper](paper.pdf) gives the proof and the [formalization](../lean/EvenFive/Selections.lean) states the comparison directly for sets of leaf selections. A leaf is identified by its position, so selecting different occurrences of the same subtree shape counts separately. Exchanging the children at an internal vertex gives a bijection on masks.
