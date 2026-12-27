# The fixed-tree problem

[Manuscript](docs/paper.pdf) · [Proof map](docs/FORMALIZATION.md) · [Verification](VERIFICATION.md)

## Sources and conventions

[Jin, Nakhleh, Snir and Tuller](https://doi.org/10.1093/bioinformatics/btl313) ask in Section 6, p. e128, for the complexity of FTMPPN and efficient algorithms. Section 4 describes choosing additional edges on an input organismal tree. Section 2.1 places fresh endpoints on edges by subdivision and obtains trees by deleting one incoming arc per reticulation and suppressing unary vertices. Definition 1 scores each site on its cheapest display. Section 3 proves hardness for scoring a supplied network, a different choice of input.

[Nakhleh, Jin, Zhao and Mellor-Crummey](https://www.cs.rice.edu/~nakhleh/Papers/CSB05.pdf) define the network cost in Definition 4 by an equal-length partition of the sequence positions, with a common display within a block. Definition 5 gives the input tree, alignment and transfer bound and asks for a minimizing network. The reduction in the manuscript permits any prescribed partition. Its upper witness has a single common switching. The lower bound permits independent switchings. Both apply even when the taxon rows must be distinct.

[Moret et al.](https://doi.org/10.1109/TCBB.2004.10), Definitions 1 to 4, classify edges by the head, define positive paths using tree edges, prohibit certain co-parent pairs and exclude adjacent reticulations. Section 2 of [Nakhleh et al.](https://doi.org/10.1109/CSB.2005.47) describes equality of times across edges entering a reticulation. This motivates separate checks in the manuscript.

| Test | Meaning for placements |
| --- | --- |
| Path test | In a binary acyclic graph without adjacent reticulations, prohibit a positive path or a sequence of positive paths separated by co-parent jumps between co-parents. |
| Co-parent clock | Time is equal on arcs entering recipients and strictly increases on the other arcs. A jump between co-parents preserves time, so the clock certifies the path prohibition. |
| Vertical clock | Time increases strictly down the original tree subdivision and agrees across every transfer. The vertical input of a recipient therefore differs from the co-parent convention. |
| Both clocks | Supply each time function separately. For the model excluding passive subdivision points, the bound in `quadratic_budget` applies whether or not adjacent recipients are allowed. |

A witness for the reduction uses a matching of transfers between distinct main pendant branches. Every endpoint is immediately above a taxon. Both clocks exist, each internal vertex has a child of indegree one and the common switching has no unlabelled dead end. Every such network is admissible for the path test. Conversely the mask argument needs only a subdivision, a budget and acyclicity. It charges every original branch with a possible lost vertical input before inspecting a switching. It continues to apply to networks with repeated subdivisions of a branch. If a model imposes a stricter condition, hardness still follows whenever all the constructed witnesses meet it.

For a general switching the score fixes the observed taxa. An unlabelled leaf created by deletion is unconstrained and can copy its parent for zero cost. This convention matters for the large-budget certificate argument. The reciprocal layer construction can leave a donor without a child in one display. The proof of the lower bound on complexity uses no such leaf. The manuscript's path test uses Moret et al.'s co-parent prohibition. It does not assume an equivalence between that test and the existence of a co-parent clock.

## Complexity inputs

- [Garey, Johnson and Stockmeyer, Theorem 1.2](https://doi.org/10.1016/0304-3975(76)90059-1) supplies NP-completeness of Simple Max Cut. A simple graph can have its edges oriented arbitrarily for indexing. The cost identities of the manuscript hold for every such list. Extra loops and repeated edges are permitted in the formal identities. The decision reduction uses \(0\le k\le q\), the number of vertices written explicitly, and polynomially many repetitions of binary columns.
- [Foulds and Graham](https://doi.org/10.1016/S0196-8858(82)80004-3) give the hypercube Steiner hardness underlying the independent one-block argument. Tree edges of Hamming length \(d\) expand into \(d\) hypercube steps. Labelled tips can be attached at their word for zero cost, and `Resolve.resolve` controls binary resolution and rooting.
- [Kelk, Pardi, Scornavacca and van Iersel, Theorem 1](https://doi.org/10.1007/s00285-018-1282-2) concerns choosing a displayed tree inside a given network. The input to FTMPPN specifies the species tree and a budget. A hardness argument for FTMPPN must control alternative placements of the reticulation arcs.

The [formal results](lean/FixedTreeParsimony/Main.lean) establish finite threshold reductions without a complexity-theory oracle. The polynomial-time interpretation and use of the cited hardness classifications are in the paper.
