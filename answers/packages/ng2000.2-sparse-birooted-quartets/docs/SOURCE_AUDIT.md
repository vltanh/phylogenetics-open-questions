# Source and model audit

[Ng, Steel and Wormald](https://www.math.canterbury.ac.nz/~m.steel/Non_UC/files/research/two-root.pdf) define restriction in Section 1. The binary equivalence on page 228 permits a binary witnessing tree. The frequency discussion on page 229 concerns the distinguished reference set of size two. The input uses labels from an explicit set. Counting its unused labels changes the effect of a frequency promise. The [paper](paper.pdf) treats both the explicit ambient set and the union of observed labels.

## Source reductions

Theorem 1 on pages 230 and 231 maps a Betweenness triple to a constant-size collection of quartets. Reuse ordering elements by name and introduce separate auxiliary labels for each triple. The source's proof obtains an order from a common caterpillar realization. Comment 1 on page 231 describes the version with exactly one reference per record. The [tests](../checks/verify.py) enumerate unrooted trees for the local ordering gadget and compare the resolutions admitted by the one-reference replacement with its defining quartet. The reduction from Betweenness is a published input to the complexity argument.

Section 3, page 233, uses the possible attachments of the common label to each exceptional quartet. Rooted compatibility is supplied by [Aho, Sagiv, Szymanski and Ullman](https://doi.org/10.1137/0210030). A reference of frequency `R` leaves `m−R` exceptional quartets. Each contains the other reference. The algorithm takes polynomial time when this number is logarithmic.

[Bryant and Steel](https://doi.org/10.1006/jagm.2000.1133), Section 2.3, optimize quartet weights by decomposition tables and count quartets meeting the current cluster in at least three labels. The decision recurrence uses this threshold and tests local pair containment on all splits of retained labels. The bound on the retained label set follows from the reference frequency identity.

[Impagliazzo, Paturi and Zane](https://doi.org/10.1006/jcss.2001.1774) give the sparsification lemma used to pass from ETH to a lower bound in the number of clauses. The [ordering proof](../lean/SparseBirooted/Orders.lean) establishes the size and equivalence of the intervening strict order constraints. The superlogarithmic conclusion assumes ETH and a bound computable in time polynomial in the explicit taxon count.

## Interpretation

A joint upper bound on active reference frequencies implies a lower bound on the larger frequency through coverage. A bound on just one reference leaves room for the other to cover a dense set of constraints. If unused labels count, appending unused labels also works for the joint promise. These conclusions address frequency alone. They impose no distance on the two references and do not address the [fixed-distance question](../../../../questions/ng2000.1.json).

The [formalization map](FORMALIZATION.md) specifies the precise proof boundary, including the role of the published reductions. The polynomial-time and NP-completeness deductions use explicit lists and consecutively encodable labels. The asymptotic threshold separates logarithmic and uniformly superlogarithmic allowances, leaving oscillatory upper bounds outside its scope.
