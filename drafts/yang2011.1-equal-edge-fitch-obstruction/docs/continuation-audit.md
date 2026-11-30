# Continuation audit: fixed-alphabet limits

The further exploratory pass did not change the paper's
theorems or the Lean targets. The original question remains **Partial**.

## Repository and source check

After fetching all origin heads, all-ref path/commit searches and all-state PR
searches for `yang2011` found only our [PR #310](https://github.com/vltanh/phylogenetics-open-questions/pull/310).
A separate search for `yang2011.2` found no prior PR. The
[original paper](https://doi.org/10.1186/1471-2105-12-18), Results and Discussion,
explicitly emphasizes large height and asymptotic behavior. Searches of later
primary literature did not locate a resolution of its general fixed-alphabet
UA crossover or large-alphabet equilibrium-boundary question.

## A weaker limiting comparison is already known

Herbst, Li and Steel, *Quantifying the accuracy of ancestral state prediction in
a phylogenetic tree under maximum parsimony*, Journal of Mathematical Biology
78 (2019), 1953–1979, **Corollary 3, p. 1974**, proves `RA_MP(T) >= 1/r` for
every rooted binary tree under the symmetric r-state model. The inequality is
strict for finite continuous-time edge parameters. See the
[publisher record](https://doi.org/10.1007/s00285-019-01330-x) and
[author-hosted full text](https://www.math.canterbury.ac.nz/~m.steel/Non_UC/files/research/lina.pdf).
The componentwise bias result is Theorem 5; Corollary 2 handles a stem edge.

For fixed alphabet r and retention `0 <= x < 1`, this already implies
`liminf_h AA_h >= 1/r = lim_h singleLeaf_h`. That weak limiting inequality is
therefore prior work. It does not establish eventual finite-height dominance
or the separate UA crossover. The existing repository package
`herbst2019.2-fitch-ancestral-reconstruction` also uses the componentwise bias
argument, so it was excluded as a new contribution.

## Why the infinite-alphabet route does not close the question

When every redraw introduces a fresh distinct label, child subtrees can share
only the parent's state. Root-state inclusion then obeys
`rho_(h+1) = 1 - (1 - x rho_h)^2`, and correct-singleton probability is
`UA_(h+1) = x^2 rho_h^2`. This gives a threshold at `x=1/2` in the
infinite-alphabet-first model.

The source's `yang2011.2` question takes height to infinity at each fixed finite
alphabet before asking about alphabet growth. No justification for exchanging
these two limits was established. Likewise, extending counterexamples to every
finite height with the alphabet and retention depending on height would still
not settle fixed-alphabet infinite-height behavior. Such an extension was not
added to this package.

## Stopping point

No credible short route to eventual fixed-alphabet dominance or the full UA
crossover was found. The sharp four-leaf characterization remains the claimed
result. Continue with another untouched question rather than relabeling a
reversed-order limit or varying-parameter family as a solution.
