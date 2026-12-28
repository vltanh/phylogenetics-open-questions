# Two reference taxa in a quartet supertree

Ng, Steel and Wormald asked in 2000 which fixed distances between two reference taxa allow efficient quartet compatibility testing. Distances 2 and 3 have polynomial algorithms. The reduction here proves NP-completeness for every fixed distance at least 4, both exact and upper-bounded. Each input quartet contains exactly one reference taxon. A compatible binary tree is supplied in both outcomes.

[Draft paper (PDF)](paper/birooted_quartets.pdf) · [LaTeX source](paper/birooted_quartets.tex) · [Original question, p. 228](https://doi.org/10.1016/S0166-218X(99)00160-2)

For any positive integer $t$, the reduction has minimum distance 4 for a two-colorable 3-uniform hypergraph and $2t+4$ otherwise. It constructs a tree of the latter distance for every input. Amplifying this gap rules out a polynomial-time approximation within a factor of $N^{1-\varepsilon}$ for any fixed $0<\varepsilon<1$ unless P = NP, where $N$ counts taxa.

## Reproduce

From this directory, with Lean 4.19.0 and Python 3 installed, run

```sh
lake build
python3 verify.py
```

To rebuild the manuscript with LaTeX, run

```sh
cd paper
latexmk -pdf birooted_quartets.tex
```

## What Lean verifies

[Birooted.lean](Birooted.lean) uses only the Lean standard distribution. It represents a tree by its occupied reference path and binary words specifying each pendant subtree. The paper gives the equivalence with ordinary unrooted binary trees.

| Declaration | Statement |
|---|---|
| `depth_is_lcp`, `crossing`, `ordered_iff` | Views from either reference encode the rooted triples, including coincident attachment positions. |
| `input_correct`, `quartet_labels_distinct`, `input_size`, `leaf_count` | The explicit finite reduction produces the stated constraints with the stated sizes. |
| `block_gap`, `amplified_lower` | Every realizing tree yields a coloring or incurs a distance of at least $2t+4$. |
| `long_witness`, `spread_witness`, `exact_gap` | Constructive witnesses attain the two minima, with an unconditional feasible tree. |
| `fixed_distance_iff` | For every fixed k ≥ 4, exact and upper-bounded feasibility each encode two-colorability. |
| `amplified_size_gap` | The exact integer inequality that yields hardness for every fixed exponent below one. |

The draft supplies the polynomial-time complexity argument, invokes published hypergraph NP-completeness, and interprets the encoded trees as graphs. Independent review and confirmation of priority are pending.

[verify.py](verify.py) tests the tree interpretation separately using path distances on ordinary adjacency lists. It checks 56,700 ordered triples on all 945 seven-leaf trees and validates 474 complete constructed trees. The examples include the Fano plane and all seven ways to delete one of its lines.
