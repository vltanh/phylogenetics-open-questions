# Scope of the encoding question

[Van Iersel, Jones, Linz and Zeh](https://arxiv.org/pdf/2603.07000#page=20)
ask in Section 6 about inter-taxon distances, embedded trees and
embedded networks on four leaves. Their Definition 1 counts consecutive
bridge-incident **vertices** on each cycle. The network is a finite
simple connected undirected graph, with a bijection of the taxa onto
the degree-one vertices and degree three elsewhere. The question
leaves the length model and a possible reduction convention unspecified.

## Distance observations

The paper compares shortest path lengths in the unit model and under
positive integer weights. Section 4 proves the unit obstruction at
arbitrary cuttability. Section 3 gives a separate obstruction even
if every displayed quartet accompanies the weighted distances. These
results do not address data containing every simple path length.

The forest promise of Section 2 is sufficient for reconstruction in the
unit model. The underlying triplet-cover principle appears in
[Grünewald, Huber, Moulton and Steel, Theorem 2.1 and Proposition 2.2](https://doi.org/10.1016/j.aam.2018.04.002).
The direct proof compares two forests by matching medians and
transferring observed distances when removing a cherry. It requires
the retained internal markers to have observable bracketing pairs.
Subdivided joins on a caterpillar give examples of unbounded level.

[Huber et al., Figure 1, Theorems 1 and 4 and Corollary 4](https://doi.org/10.1016/j.dam.2021.09.026)
give a low-level collision, the case of a leaf on every generator
side, and the level-two shortest-distance characterization. Their
network convention requires distinct bridges to give distinct splits.
A blob with exactly two bridge attachments in a 1-cuttable graph is
a diamond. It fails 2-cuttability. Each alt-path structure in their
Section 5.1 contains a cycle with no adjacent potential ports. This
gives the low-level implication for 2-cuttable graphs in Section 9
of the manuscript. The executable checks include the exchange of a
pendant theta and a pendant cycle in their Figure 1.

## Four-leaf observations

The displayed quartet test asks for disjoint paths between the two
specified pairs. The quarnet data consist of all simple binary
four-leaf networks displayed as subdivisions, with no restriction on
their level. The argument uses a greatest display among those whose
bridges separate selected labels. Suppression and duplicate-edge
removal can leave a simple blob with just two occupied ports.

[Van Iersel and Moulton, Definition 8.1 and Corollary 8.7](https://doi.org/10.1137/17M1111930)
use recursively induced restrictions, including collapse of a blob
with two bridge attachments. Their result covers level at most three
under that convention. [Erdős, van Iersel and Jones](https://doi.org/10.1007/s00285-019-01405-9)
establish non-reconstructibility from the single-leaf-deletion deck
in general. The present argument uses the forest obtained when all
marked edges are removed from a folded kernel. A cycle left there
would violate 1-cuttability.

[The proof map](FORMALIZATION.md) distinguishes the machine-checked
reconstruction from normalized observations from the manuscript's
derivation of those observations. The graph conclusion assumes at
least four taxa. In the full deck, maximum-size displays detect an
extra branch without taxa. In the recursively induced convention,
all original bridge splits are nonempty and distinct. The exposed
branches then give the same local observations without any length
measurements. The pair reduction is performed inside a blob exposed
by three directions. This applies to 2-cuttable inputs of unrestricted
level. Only the reference network needs the cuttability hypothesis.
