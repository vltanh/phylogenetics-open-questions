# Draft formalization inventory

| Declaration | Manuscript | Draft scope |
| --- | --- | --- |
| `rawMargin` | Theorem 1 | The integral bound from the correct-locus vote and the copy-count envelope. |
| `rawTail` | Theorem 1 | The one-rival Hoeffding bound for independent loci. |
| `normalizedTail` | Theorem 2 | The Chernoff bound for the ternary envelope shared by both rivals on a quartet. |
| `noLossRooting` | Lemma 3 | Loss-free exact gene families, species-overlap tags, Algorithm 1 pruning, rerooting by root-edge moves and restriction by quartet display. The draft uses a deterministic left-child tie rule. |
| `smallLossMargin` | Theorem 4 | The raw population contrast from the coupled loss budget. The derivation of the budget from the Yule moments is in the manuscript. |
| `internodeTransfer` | Section 5 | The distance-ratio bound given a centered numerator bound and a positive population count margin. |

`DiscoErrors.Model` defines the finite trees, loss-free relation, rerooting moves and pruning with tags computed from the full child supports. Each declaration in `DiscoErrors.Main` has a `sorry`. The Palomar Challenge repeats the statements as proof obligations and Solution points to the library.

The strong-law and whole-tree assembly arguments, sharpness examples, population loss coupling, and ASTRAL search-space certificate are in the manuscript. The Python checker covers the finite examples and tests the loss-free statement on all edges of its finite sample. The proofs and their statements received a draft self-assessment. Lean elaboration and Comparator compilation were deferred.
