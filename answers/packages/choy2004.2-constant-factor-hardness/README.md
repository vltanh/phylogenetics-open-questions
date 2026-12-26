# Constant-factor inapproximability of maximum agreement subnetworks

A draft answer to **choy2004.2** proves that a polynomial-time approximation
with any fixed factor for topological maximum agreement subnetwork on two
networks implies $P=NP$, even when one input is a binary tree. The question
leaves the factor unspecified. Guarantees for factors that grow with input
size remain open in this review.

- [Manuscript (PDF)](docs/paper.pdf) and [TeX source](docs/paper.tex)
- [Finite checks](checks/verify.py) and [recorded results](checks/results.json)
- [Lean draft](lean/MasnHardness/Draft.lean) and [Palomar project](lean/palomar/MasnHardness/)
- [Standalone Palomar source archive](palomar-source.tar.gz)

## Source and prior work

Choy, Jansson, Sadakane and Sung pose the question in §5, p. 146 of their
2004 conference paper. Its §1.1 refers to a subgraph of each topological
restriction. The recurrence and traceback in §3 use topological containment.
The manuscript includes a two-label example separating an unsubdivided
subgraph interpretation from that operational objective. The result uses the
explicit definition in Jansson and Sung’s later account, which allows
suppressing unary vertices after edge deletion. [Original paper](https://doi.org/10.1016/j.entcs.2003.12.009) · [Expanded Choy et al. paper](https://doi.org/10.1016/j.tcs.2004.12.012) · [Jansson–Sung, §1.1](https://www.df.lth.se/~jj/Publications/nested12_NTTCS2008_corrected090224.pdf#page=3)

Theorem 14 of Jansson and Sung establishes NP-hardness for two inputs, even
with one tree. Their construction supplies the spine, permutation routing
and merge funnels. The new construction uses fallback pairs and charges a
lost separator against at most six triple labels. Its score is the maximum
degree-three matching size plus a linear offset. Leaf-wise grafting
multiplies the optimum exactly. The hardness proof starts with Petrank’s
quality-one gap for degree-three matching and derives the corresponding
matching-cardinality gap. [Jansson–Sung, §4.1 and Theorem 14](https://www.df.lth.se/~jj/Publications/nested12_NTTCS2008_corrected090224.pdf#page=13) · [Petrank, Definitions 2.1 and 4.2, Theorem 4.4](https://csaws.cs.technion.ac.il/~erez/Papers/gap.pdf)

The repository's earlier [source review](../moulton2017.3-relabelled-distance-moments/STATUS.md)
flagged the original construction's padding as an obstacle to transferring
an approximation gap. Searches of the catalogue, package history and open
and closed PRs by stable ID and by agreement-subnetwork terminology found
no earlier answer to this approximation question. Primary-source searches
covered the authors’ follow-up and later work using agreement terminology.
Agreement forest and agreement graph distances have different objectives.

## Checks and Lean status

Run the check from this package.

    python checks/verify.py

The check enumerates every display and reduced set of labels on the two
one-slot reductions, constructs a concrete route for every matching on all
193 degree-three families with two entries in each part, and checks the graft
identity on 16 small network pairs. In the one-slot checks each identical
pendant guard cluster is represented by its weight. Such a cluster may be
kept whole whenever it is represented, so the weighted checks preserve the
optimum. The check keeps unary vertices in the constructed graph and
suppresses them when reading each displayed tree.

The source project pins Lean v4.37.0-rc1 and Mathlib revision
31ce06eaadf4a200c0e1407c5f10953cf606b8f8. The three theorem proofs and nine
graft well-formedness obligations are unfinished. The Lean gap statement
expresses the uniform transformation, polynomial vertex bound and rational
score separation. The proof of polynomial construction time and the
complexity-class implication remain in the manuscript. Lean elaboration,
the kernel audit and the Palomar Comparator were deferred.

The-Anh Vu-Le directed the research. OpenAI Codex developed the argument and
drafted the paper, finite checks and Lean code. Credit for the posed problem,
exact hardness construction and source gap belongs to the cited authors.
