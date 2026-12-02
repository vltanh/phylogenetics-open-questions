# Prior work and scope

Gramm's thesis (Ch. 8, p. 137) defines APS by deleting vertices and their incident arcs. In an ordered unary contact map, both adjacency and nonadjacency among selected vertices therefore matter. Section 8.4, p. 154, asks for a polynomial APS algorithm on a pattern class that captures structural consensus in a family or domain. The adjacent catalogue question `gramm2003-consensus.25` instead seeks bounded search for the maximum number of matched contacts. A near-perfect overlap need not be an induced embedding. [Gramm's thesis](https://d-nb.info/973911271/34)

- Gramm's later polynomial-time contact-map pattern matching algorithm takes a subset of host arcs and covers patterns whose pairs of arcs are either disjoint in order or crossing. The host may contain additional arcs on the selected endpoints. That makes the result applicable to parallel ladders for the non-induced matching problem. It does not imply induced matching in unrestricted hosts. Gramm, Guo and Niedermeier already distinguish APS with induced adjacency from the non-induced arc-substructure model in §2. Their Theorem 3 treats APS when both arc structures are nested. [Gramm 2004](https://doi.org/10.1109/TCBB.2004.35) · [Gramm, Guo and Niedermeier 2002](https://link.springer.com/book/10.1007/3-540-36206-1)
- Imamura et al. formulate the same induced ordered embedding problem. Corollary 2 in arXiv v2 shows NP-completeness for arbitrary ordered matchings on both sides. The new positive result restricts the pattern to sequences of single parallel or antiparallel ladders. Their Theorem 7 uses orderings induced by decompositions of bounded width on both inputs. [Imamura et al.](https://arxiv.org/abs/2507.11115v2)
- Kabsch and Sander, Figure 4 and Table AII, give parallel and antiparallel bridge ladders and explain that a strand can be part of two ladders. An idealized single one-to-one ladder keeps the order of its bridges without retaining all contacts. Classifying contact maps of complete protein domains by this restriction would need empirical evidence. [Kabsch and Sander](https://doi.org/10.1002/bip.360221211)

The reduction from Independent Set exploits that the left half of either ladder contains no pair of adjacent vertices. A graph of conflicts in the first host block rules out selecting adjacent vertices, and pendant bridges guarantee that every input vertex has a contact. An embedding preserving only pattern edges would ignore those conflicts. The reduction applies to either orientation and extends to any computably enumerable class containing arbitrarily large single ladders. For matching hosts, the new polynomial result admits nesting and crossings in the same pattern in separate blocks.

An exact-ID and semantic all-state PR search found no existing answer for this ID. No domain-scale conclusion or claim about the geometric realizability of the hardness host is made. The finite replay passed 722 reduction cases and 70,544 pattern/host comparisons.

| Declaration | Unfinished library proof |
| --- | --- |
| `bridge_host_valid` | Prove that the bridges cover the two ordered copies. |
| `independent_iff_ladder` | Show that a selected left endpoint cannot lie in the independent suffix and lift any independent set by its matched copies. |
| `ladder_cut_exact` | Split an embedding at its two strands and prove that sequence order and the one-contact host constraint suffice in the reverse direction. |
| `earliest_finish_exact` | Replace the first block by one finishing earliest and concatenate without introducing an interblock edge. |

The manuscript's complexity bounds, including the standard complexity of Independent Set, are outside the Lean statement draft. No statement elaboration, kernel check or independent mathematical assessment is claimed.
