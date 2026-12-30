# Scope of the Lean proofs

The [paper](paper.pdf) takes branch order from the rooted species tree. Each edge is indexed by the vertex at its younger end. The location of a sampled label records a vertex from which it moves vertically until the next applicable jump.

## Common chronology and gene clades

[Time](../lean/StrictTransfer/Time.lean) proves an equivalence between the endpoint test and existence of a monotone gap assignment. [Ranks](../lean/StrictTransfer/Ranks.lean) constructs strict transfer times using a supplied rank increasing with ancestry. A common present follows by placing leaves at zero as in the paper.

[Routing](../lean/StrictTransfer/Routing.lean) proves invariance of the clades formed at species vertices under compatible changes of calendar. The proof requires comparable ancestors above each vertex. [Search](../lean/StrictTransfer/Search.lean) minimizes the finite word length with a sentinel for failure. The target is a family of nonempty leaf sets. The paper proves its genealogical interpretation and gives an unconditional budget using pendant edges.

## Restrictions and witnesses

[Obstruction](../lean/StrictTransfer/Obstruction.lean) proves that a missing rooted triple forces an event with recipient along one of its paths. Disjoint demands give a cardinality bound. [Donors](../lean/StrictTransfer/Donors.lean) shows that sampled leaves and chosen donor witnesses cover all endpoints of a word with occupied recipients. Restriction to that species subtree, insertion of ghost tips and the argument for omitting vacant recipients are in the manuscript.

[Example](../lean/StrictTransfer/Example.lean) uses the clades in [ExampleDefs](../lean/StrictTransfer/ExampleDefs.lean) and computes the obstruction to a single sampled transfer with kernel reduction. It proves the optima on the sampled tree and on a specified extension. [Width](../lean/StrictTransfer/Width.lean) verifies the size, edge coverage and connected traces of the doubled bags. Minor monotonicity, the MSO translation and the cited treewidth and model checking results enter the paper proof of the parameterized bound.

The [proof map](theorem-map.tsv) pairs each numbered statement with its Lean results. The [checks](../checks/verify.py) compare the direct algorithm to an independent search and reconstruct clades using the reported chronology. The implementation is outside the kernel verification.
