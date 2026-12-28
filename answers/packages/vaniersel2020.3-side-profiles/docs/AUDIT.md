# Source and verification record

Van Iersel, Moulton and Murakami, Section 6, p. 28, ask for shortest-distance reconstruction in the simple, binary, unrooted, unit-edge model of Definition 2.1. Section 5.2.2 and Figure 6 define the pendant form by four chain lengths, with the final pair on the side of the nontrivial attachment. The numerical meaning of “enough” is open in the question. The six-taxon example tests the structural condition obtained by retaining any one attachment of a rank-two blob and reducing each of the other branches to a leaf. [Published source](https://doi.org/10.1016/j.aam.2020.102075)

Huber et al. impose distinct leaf splits at cut edges in Section 2.1. Section 5.1 and Lemma 8 give the colour-swap family and its matrix equality. Corollary 3, Theorem 4 and Corollary 4 give the characterization for the reduced class. Conjecture 1 on p. 160 addresses arbitrary strings of two-attachment blobs. The macaron-suppression manuscript recovers bridge splits and multiplicities from the original observation and obtains the graph-level lifting bijection. Its formalization verifies the transfer under incidence-chart and reduced recognition hypotheses. [Published article](https://doi.org/10.1016/j.dam.2021.09.026) · [Frozen macaron manuscript and proof scope](https://github.com/vltanh/phylogenetics-open-questions/tree/2b251263fd852bebe337fac1150d232635b4c5f3/answers/packages/huber2022.3-macaron-suppression)

## Mathematical scope

Rank two and binary degree force two poles and three internally disjoint strands. Every interior strand vertex is a port. An embedded theta saturates the permitted cycle rank of its block. Suppression preserves the profiles of the remaining theta blocks. A black internal vertex of the published proper two-colouring gives profile $(1,1,1)$, and a black leaf gives $(0,1,2)$ or $(0,1,3)$. The sufficient direction combines this local obstruction with the unrestricted macaron criterion.

For sharpness, swapping the pendant modules preserves their within-chain distances and exchanges a unit socket-distance increment across the joining bridge. The tripod exchanges two-edge transit inside the central theta for the unit increment at both pendant endpoints. A fixed label's neighbor has a different shortest cycle length in each pair of witnesses. The manuscript translates the central theta ports into the pendant reduction forms and accounts for a linear-time test on adjacency lists.

`checks/witnesses.py` uses breadth-first search and bridge deletion. `checks/review_witnesses.py` checks the explicit expected matrices by all-pairs closure and extracts maximal blocks by depth-first low links. It checks binary degrees, actual attachments and fixed-label shortest cycle lengths. Both use the module constructions in the manuscript.

## Lean scope

`Network` gives a finite labelled simple graph, connectivity, binary degrees and a cycle-rank bound on every induced biconnected set. The bound on maximal blobs implies this formulation by cycle-rank monotonicity on connected subgraphs. `theta` states the three finite strands and their shared poles. `sufficient` quantifies over all admissible inputs with at least two taxa, and `identifiable` compares to all networks on the same labels. Lean's `SimpleGraph.dist` supplies the unweighted shortest distance.

| Target | Kernel statement |
|---|---|
| `sharp_rule` | The equivalence for every allowed profile set, assuming `HasForbidden` and `HasSharpWitnesses`. |
| `two_ports_suffice` | The middle count bound, assuming `HasForbidden`. |
| `pairTwo_equal_matrices`, `pairThree_equal_matrices` | Shortest-distance equality for explicit edge lists for the pendant examples. |
| `six_equal_matrices`, `six_taxon_matrix`, `six_not_isomorphic` | Shortest-distance equality and the exact matrix for the literal six-taxon graphs, with a vertex order obstruction to isomorphism. |

The premise `HasForbidden` packages the manuscript's deduction from reduced alt-path recognition and macaron suppression. `HasSharpWitnesses` includes the graph-level `Network` validity, unique theta profile and ambiguity. The explicit Lean edge lists are checked at the distance and six-taxon isomorphism scope above. The block membership, level and profile arguments for those edge lists, pendant operations, and runtime are mathematical and executable evidence outside the Lean declarations.
