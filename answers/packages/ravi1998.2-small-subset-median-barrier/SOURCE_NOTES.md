# Sources and interpretation

[Ravi and Kececioglu](https://doi.org/10.1016/S0166-218X(98)00079-1), Discrete Applied Mathematics 88 (1998), 355–366, define tree alignment by total edit length on a given tree. See also the [author manuscript](https://www2.cs.arizona.edu/people/kece/Research/papers/RK98.ps). The introduction, including the footnote on p. 357, permits metric spaces with efficient fixed-size Steiner computation. Alphabet size enters the sequence preprocessing cost. Section 2 computes a Steiner sequence for each nonempty subset through the chosen size and optimizes internal labels over the resulting pool. It selects a leaf for a singleton or pair. Section 4, p. 365, asks whether triples permit a ratio below two on arbitrary trees.

On a star there is just one internal vertex. Enlarging the source pool to include every tie can only improve its best cost. Repeated generation in the [paper](docs/paper.tex) permits every tied median of every nonempty multiset of at most the prescribed number of available labels. A lower bound on this closure therefore applies independently of how ties are resolved. An unrestricted refinement that can propose other labels falls outside the rule.

[Wang and Gusfield](https://doi.org/10.1006/jagm.1997.0882) and [Wang, Jiang and Gusfield](https://doi.org/10.1137/S0097539796313507) develop approximation algorithms and schemes under other tree hypotheses. The star family has unbounded degree. [Lancia and Ravi](https://www.contrib.andrew.cmu.edu/~ravi/gestalt.pdf) describe the use of triples in GESTALT along with heuristic refinements.

The gap-inclusive metric is supplied explicitly. The number of symbols grows with the example. No computational hardness premise is needed.
