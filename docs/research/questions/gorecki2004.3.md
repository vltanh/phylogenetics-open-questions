# Search jointly over species backbones and transfers

`gorecki2004.3` · Section 6 (Future work), p. 324; Section 1, p. 317. [Original paper](https://github.com/formal-phylogenetics/lean4-phylo-library/blob/1902133f51dd36a553df644cf03a1f2bbc1b747b/papers/lean4-phylo-species-tree/gorecki2004/paper.pdf#page=9) · [Archived source formulation](https://github.com/formal-phylogenetics/lean4-phylo-library/blob/1902133f51dd36a553df644cf03a1f2bbc1b747b/papers/lean4-phylo-species-tree/gorecki2004/questions.toml#L54)

Develop heuristics for the NP-complete General-DLT problem of finding a species graph of minimum total reconciliation cost for a set of gene trees.

A draft on GitHub implements a beam-search heuristic for General-DLT. It explores ranked species trees, proposes transfers and recomputes decorations after rooted nearest-neighbor interchanges. The output is a shared time-consistent graph with the exact summed reconciliation cost on that graph. Global optimality of the heuristic is unproved.

## Results and evidence

- **Ranked species-tree and transfer search for General-DLT** (resolution). Supplies an executable heuristic for the stated General-DLT objective with joint backbone and transfer search. No worst-case quality guarantee is asserted. [Answer](../../../answers/answer--gorecki2004.3-ranked-search.json) · [Scope record](../../../relationships/gorecki2004.3--answer--gorecki2004.3-ranked-search.json)

Proofs and source comparisons are in [gorecki2004.3-ranked-search/README.md](../../../answers/packages/gorecki2004.3-ranked-search/README.md).

## Executable checks

- [answers/packages/gorecki2004.3-ranked-search/verify.py](../../../answers/packages/gorecki2004.3-ranked-search/verify.py) returned success. Shared transfer, topology move, restricted species sets and repeated labels passed.

Source-page evidence for this comparison: normalized full quotation found. Physical PDF page(s): 9.
