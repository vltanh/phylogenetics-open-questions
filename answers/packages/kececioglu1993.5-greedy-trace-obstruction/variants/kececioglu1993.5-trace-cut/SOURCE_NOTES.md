# Source interpretation

[Kececioglu, CPM 1993](https://doi.org/10.1007/BFb0029800) defines adjacency in the sequence order by immediate succession in Definition 1 on [p. 108](https://www2.cs.arizona.edu/~kece/Research/papers/K93a.pdf#page=3). The pairwise promise on p. 109 is an increasing matching between each pair of sequences. Pages 112–115 describe exposed characters, the source supercomponents and the constrained cut construction. [Section 4.2, p. 116](https://www2.cs.arizona.edu/~kece/Research/papers/K93a.pdf#page=11) uses free characters and selects a least-loss column within a source. The question on [p. 118](https://www2.cs.arizona.edu/~kece/Research/papers/K93a.pdf#page=13) allows variants of this policy.

A component extension includes unprocessed neighbors. When testing immediate precedence, extending the tail as well as the head does not affect the obstruction. The short-row proof checks both tests. A future neighbor behind an intervening position can escape detection by immediate succession. The manuscript therefore makes no appeal to optimality of the source restriction.

[Fauster, TU Wien, 2004](https://ac.tuwien.ac.at/files/pub/fauster_03.pdf), §4.1, pp. 35–37, considers dependencies to the right and replaces nonfrontier vertices by a sink for the cut. The three-row example uses full row order. Computing components with exposed edges to future vertices leaves the same frontier components in this example. A valid next column contains at least one exposed character. No individual exposed character is prescribed to be in it.

The examples use weights on input edges. They require no assumption that one fixed substitution table generated the alignments.
