# Reading the sparse data

A comparison $(ab,ac)$ says both LCAs are defined and the LCA of $ab$ is a descendant of, or equal to, that of $ac$. The input contains every such comparison. It omits all comparisons involving an undefined LCA. The task is to find what all exact realizations on the same labelled leaves share.

## The least table and optional supports

For each pair $q$ appearing in the data, take its two leaves and every pair $p$ with $(p,q)$ observed. Close these sets by the rule that containing both endpoints of a pair forces its seed. The resulting least rows are contained in every exact table. An unlisted comparison produced by the least table certifies inconsistency.

For an unobserved pair $p$, check whether any overlapping forced row contains both endpoints. Such a row would immediately force a new comparison if $p$ became defined. Otherwise the new row with value $p$ is feasible. Different pairs of size two do not contain each other, so individually feasible additions can be combined freely. Each selected pair becomes a cluster that cannot occur when that pair is undefined.

## When the support is insufficient

In [the unique example](examples/unique-undefined.json), the only observation is $(ab,ac)$. The least rows are $ab$ and $abc$, writing a string for its leaf set. Defining $bc$ forces $(bc,ac)$, while enlarging the first row forces the reverse comparison. Both tests fail, even though the LCA of $bc$ is undefined.

In [the fixed-support example](examples/ambiguous-membership.json), the pairs $bc,ad,bd,cd$ have least rows $bc,ad,abd,abcd$. The other pairs are blocked. Adding $a$ to the first row is feasible. Every original row equal to $bc$ must contain the added leaf under this closure, so the cluster $bc$ disappears.

In [the joint membership example](examples/nonjoint-membership.json), the data are $(ab,af),(ae,af),(ce,cd)$. The row of $ab$ can gain $c$ or $d$ individually. Containing both would force the entire $cd$ row, including $e$, and hence the absent comparison $(ae,ab)$. The program reports individually possible leaves. Taking their union as one attainable row would give a false answer.

The [proofs and time bounds](docs/paper.pdf) cover the independent support choices, marginal membership tests and reconstruction of explicit witnesses.
