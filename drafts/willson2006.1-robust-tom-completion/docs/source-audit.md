# Source-model audit

The model follows Section 5 of S. J. Willson, *Unique reconstruction of tree-like
phylogenetic networks from distances between leaves*, Bulletin of Mathematical
Biology 68 (2006), 919–944, [DOI](https://doi.org/10.1007/s11538-005-9044-x).
The accessible [author manuscript](https://studylib.net/doc/10763088/unique-reconstruction-of-tree-like-phylogenetic-networks-...)
was checked against the definitions and observation regime.

The proper directed ancestry graph is represented by its finite partial order
and cover relation. The most recent common ancestor is the meet operation;
Willson's tree-like condition is `BreadthTwo`. The base observes the root,
leaves and every outdegree-one vertex. Originating weights are nonnegative,
the root weight is zero, single-parent vertices have positive weight, and each
two-parent vertex has two positive-weight parents. A hybrid's own weight may
be zero. The source symmetric-difference distance is defined directly in Lean
before its depth expression is proved.

Two agents independently reviewed these hypotheses, the source-distance bridge,
the zero-hybrid separation argument and the reconstruction statements. The
paper's ordinary finite-order interpretation of the directed-graph definition
is mathematical exposition; no claim of machine-checked source text is made.

## Vertex-count caution

The accessible manuscript's Lemma 5.11 states a linear bound on the number of
vertices in terms of the base. Its compatibility with products of two chains
merits separate review: the explicit structural and positivity conditions appear
to permit such products, whose vertex counts can be quadratic in the required
boundary base. The full publisher text was not accessible during this audit, so
the final published wording was not verified. This package makes no dependency
on that lemma. Its own proved pair coverage gives the sufficient bound `|V| ≤ |X|²`,
and the implementation's operation count uses that bound throughout.
