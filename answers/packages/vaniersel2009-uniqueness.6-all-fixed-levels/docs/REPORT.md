# Source conventions and scope

## Which network problem?

[Van Iersel, Kelk and Mnich](https://doi.org/10.1142/S0219720009004308) ask in Section 7, page 621 about APX-completeness at positive levels. Their Theorem 3 establishes NP-hardness on dense inputs. The reduction here uses sets of distinct, unweighted requests on the taxa appearing in them. It imposes no density condition. The tree approximation result is due to [Byrka, Gawrychowski, Huber and Kelk](https://doi.org/10.1016/j.jda.2009.01.004).

The networks are binary rooted directed acyclic graphs. Each maximal nontrivial biconnected block has at most $k$ reticulations and at least three outgoing arcs. The objective counts triplets displayed individually. Each may select its own incoming edges. The paper explains why the switching and subdivision definitions agree.

## Positive profiles

The source's Theorem 1 treats levels at least two. Its conclusion uses containment of every positive triplet on the frame labels. Equality of the entire displayed profile is unnecessary. The paragraph following the theorem treats a four-leaf gall. A gall with a single marker on each of its two arms would be ambiguous. See Figures 5, 6(b) and 7(a) of the journal article or Figures 4, 5(b) and 6(a) of the [CWI preprint](https://ir.cwi.nl/pub/13333/13333B.pdf).

The source theorem applies on the selected labels. Restriction to ancestors in a larger competitor may introduce unary vertices and blocks with too few exits. The paper proves the cleaning step by preserving all displayed triplets on these labels while extracting a reduced network. Lean uses the resulting marked subdivision as the precise [frame hypothesis](../lean/AllLevelsAPX/GeometryDefs.lean). It proves the restriction step and the internal arc count that exhausts a maximal blob in the original network.

A private sink and the fixed marker on the opposite terminal arm suffice to compare a packet's two endpoint profiles. Different packets can occupy different blobs. A partial order on labelled leaves, defined from all vertex reachability sets, gives the same direction to every fully successful packet. There is no common-side or expander assumption in the direct transfer.

## Hardness inputs

In [Theorem 3.1](https://doi.org/10.1016/S0304-3975(98)00158-3), Alimonti and Kann prove APX-completeness of subcubic vertex cover. Replacing each vertex by the directed path with positions 0 through 5 keeps total degree at most three. A cover of minimum size $\tau$ gives exactly $\tau$ backward arcs. Taking the vertex groups of backward tails decodes a cover. This gives the scale bound $26B_k+25$ and loss factor one.

The quantitative gap uses the degree-three restriction from [Newman, Theorem 3](https://doi.org/10.1007/3-540-44666-4_18). The order score of an opposite arc pair is always one, so deleting and restoring such pairs preserves the relevant ratio guarantee. The paper proves the $2m/3$ fallback for oriented inputs. Lean proves the strict numerical transfer with an explicit lower bound on the available score.

The optional linked construction uses [Gabber and Galil](https://doi.org/10.1016/0022-0000(81)90040-4). Hoory, Linial and Wigderson give [Construction 8.1 and Theorem 8.2](https://www.math.ias.edu/~avi/PUBLICATIONS/MYPAPERS/HLW06/hlw06.pdf) for the degree-eight spectral bound. Loops contribute twice to degree and zero to cuts. Parallel non-loop occurrences have distinct indices in the list of links. The resulting cut estimate is the input to the Lean component bound.

## Related drafts

[PR 203](https://github.com/vltanh/phylogenetics-open-questions/pull/203) treats level one with common anchors. [PR 652](https://github.com/vltanh/phylogenetics-open-questions/pull/652) studies conditional approximation thresholds. Neither is a premise of the direct reduction.

[Manuscript](paper.pdf) · [Lean proof map](FORMALIZATION.md) · [Verification](VERIFICATION.md)
