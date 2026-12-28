# Common RNA branching without endpoint alignment

`sankoff1985.1` · [Sankoff, pp. 817–819 and 824](https://doi.org/10.1137/0145048) · [Catalogue question](../../../questions/sankoff1985.1.json)

Which pairs have to correspond across folds? Mark each external pair and each pair accessible in a multiple loop. In sequence order the marked endpoints must induce the same pairing pattern in every row. Their alignment columns can be chosen freely.

## What the folds still share

The [draft](../../../answers/packages/sankoff1985.1-free-endpoints/docs/paper.pdf) minimizes the original sequence score independently. The folds must still agree on the ordered branching pattern. A chain of 2-loops can have a different length in every row. The algorithm sums the optimal chain costs around a common group of children, minimizing over one row at a time. It takes $O(n^{3r})$ operations and $O(n^{2r})$ space for fixed $r\ge2$ rows of length at most $n$.

[Examples using the published edit rules](../../../answers/packages/sankoff1985.1-accessible-external-pairs/README.md) illustrate unmatched pairs in a model with supplied folds. [The endpoint-constrained problem](../../../answers/packages/sankoff1985.2-relaxed-loop-alignments/README.md) permits alignments across loop boundaries while aligning the marked endpoints.

[Proofs and checks](../../../answers/packages/sankoff1985.1-free-endpoints/README.md) · [Scope](../../../relationships/sankoff1985.1--answer--sankoff1985.1-free-endpoints.json)
