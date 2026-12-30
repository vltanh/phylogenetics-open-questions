# Source interpretation

[Kececioglu, CPM 1993](https://doi.org/10.1007/BFb0029800) defines traces and the increasing matching promise on [pp. 108–109](https://www2.cs.arizona.edu/~kece/Research/papers/K93a.pdf#page=3). Each pair of rows in this example has one edge. The graph uses positive input weights without a requirement that one fixed biological substitution matrix produce them.

Pages 112–115 describe the frontier, source supercomponents and constraints for exact search. [Section 4.2, p. 116](https://www2.cs.arizona.edu/~kece/Research/papers/K93a.pdf#page=11) treats characters as free and takes a least-loss column in the selected source. Every frontier encountered here is connected for $n\ge5$. The argument therefore needs no rule for choosing among sources and no choice between immediate and full precedence.

An admissible column contains at least one exposed character. An auxiliary source alone advances no row. Edges to future characters contribute to the sink side of the cut. Taking all remaining characters is legal when they are all exposed and costs zero. [Fauster, TU Wien, 2004](https://ac.tuwien.ac.at/files/pub/fauster_03.pdf), §4.1, pp. 35–37, describes contraction of the future vertices and a global minimum cut. A rule that prescribes a terminal such as $Y_0$ for the chosen side can exclude the minimizing singleton.

The question on [p. 118](https://www2.cs.arizona.edu/~kece/Research/papers/K93a.pdf#page=13) allows a simple variant. The adaptive direction rule is one such extension. The counterexample leaves other local objectives and the general approximability of maximum weight trace open.
