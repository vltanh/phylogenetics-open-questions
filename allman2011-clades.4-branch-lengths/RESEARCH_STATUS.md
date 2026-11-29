# Branch lengths from gene-tree clade probabilities

Catalogue question: `allman2011-clades.4`, Allman, Degnan and Rhodes (2011),
DOI [10.1016/j.jtbi.2011.08.006](https://doi.org/10.1016/j.jtbi.2011.08.006).

**Status: open; no solution or verified MSC identifiability theorem claimed here.**

The original paper's discussion conjectures that the internal coalescent branch
lengths of arbitrary species trees are identifiable from probabilities of gene-tree
clades. The literature search did not find a proof of that conjecture. Recovering
branch lengths from the full distribution of rooted or unrooted gene-tree topologies
is a different, already solved, problem.

## Routes checked

1. Full-tree clade probabilities cannot in general be marginalized to clade or rooted
   triple probabilities on fewer leaves. On four labels, the uniform distributions
   on the following two triples of rooted trees have identical probabilities for
   every full-tree clade:

   - `(a,((b,d),c))`, `((a,(b,c)),d)`, `(((a,b),d),c)`;
   - `(a,((b,c),d))`, `(((a,b),c),d)`, `((a,(b,d)),c)`.

   The probability of the restricted triple `ab|c` is respectively `1/3` and `2/3`.
   This is an obstruction for arbitrary gene-tree distributions, **not** a
   counterexample within the multispecies coalescent. It rules out a tempting
   universal marginalization shortcut.

2. Clade probabilities determine expected gene-tree internode distances by summing
   probabilities of clades separating pairs of leaves. Existing internode-distance
   results identify a species-tree topology, but a general inverse from the
   transformed metric weights to coalescent lengths was not established here.

3. A potentially useful route to *generic local* identifiability is to put
   `x_e = exp(-t_e)` and evaluate the Jacobian of the probabilities of the true
   species clades at complete sorting, `x = 0`. On a coordinate axis only one
   species edge can fail to coalesce its two input lineages. The proposed diagonal
   derivative is `-2/3`, with other true-clade derivatives zero. A rigorous proof
   from a general MSC construction would establish a nonzero Jacobian polynomial;
   it would not by itself prove global injectivity. This route is unformalized and
   no novelty claim is made.

The agent pivoted to the explicit six-taxon root exception `allman2018-splits.3`.
That directory now contains a linear root test and a compiled Lean development;
the general clade-length conjecture above remains open.
