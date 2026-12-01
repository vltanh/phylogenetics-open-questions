# Source bridge and executed checks

## Source scope

Van Iersel, Moulton and Murakami give the network convention on pp. 4–5 (Definition 2.1), distinguish construction from reconstruction on p. 3, and pose the selected-path construction problem on pp. 28–29. Definition 2.1 permits a cut edge with all leaves on one side. A simple path visits each vertex at most once. All edges have weight one. The given entry can occur among several lengths for the same pair. The local singleton convention and positive off-diagonal cases are handled in the manuscript and Python. The Lean hypotheses give the positive off-diagonal problem on at least two taxa. [Published paper](https://doi.org/10.1016/j.aam.2020.102075)

The earlier weighted satisfaction condition appears in Chang et al., p. 253, abstract. Their promised source class and parameter objective differ. A repository and all-state PR search on December 1, 2026 found no earlier submission for this row. PR #663 concerns positive edge weights and complete path multisets. The 2022 shortest/longest-distance theorem in the catalogue specifies both extremes on a restricted class. Neither supplies a selected-path realization procedure in the present model. [Chang et al.](https://doi.org/10.1089/cmb.2017.0148) · [Huber et al.](https://doi.org/10.1016/j.dam.2021.09.026) · [PR #663](https://github.com/vltanh/phylogenetics-open-questions/pull/663)

## Statement map

Vertices and taxon labels have finite index types. A graph comes with an injective labelling. The network predicate checks degree, connectivity and labels. A path of length d uses an injection from d+1 indices that preserves consecutive adjacency and both endpoints. The admissibility predicate represents a partition by the image of each position in a finite class set, requires every class to be used, and takes exactly the union of consecutive edges. A labelled degree-one vertex cannot be internal to an injective path.

| Manuscript | Draft declaration | Coverage |
|---|---|---|
| Theorem 1 | partition_iff | Equivalent realizability and admissibility |
| Theorem 1 | bounded_realization | Explicit witness order bound |
| Theorem 2 | row_necessary | Necessary row Kraft inequalities |
| Theorem 3 | code_sufficient | Sufficient ordered code lengths |
| Corollary 4 | large_distances | Uniform construction threshold for every integer height with sufficient slots |
| Corollary 4 | constant_lower | Necessary bound in exponentiated integer form |
| Theorem 5 | three_taxa | Four exact cases, with the taxa relabelled in ascending order of demands |

All seven proofs in Results.lean are explicit `sorry` placeholders. The seven Challenge placeholders mirror these targets. Solution delegates to Results. The program’s branching, output complexity, unary NP membership, singleton/two-taxon constructions and nonuniqueness example have manuscript arguments. No Lean construction of the executable or proof of its complexity has been supplied.

## Checks performed on this version

- PDFLaTeX compiled the TeX twice. PDF text extraction and the page-count check ran.
- Python generated small labelled graphs with two to four taxa and at most eight vertices. Choosing one path length independently per pair produced 321 distinct positive matrices from 2,718 generated graphs whose labels lie in one component. Both the search and the combined solver returned witnesses. The separate witness reader checked edge simplicity, connectivity, labelled degrees, vertex count and every path length.
- The combined solver agreed with the exact partition search for all 125 three-taxon instances with positive entries at most five. Tests covered 1,296 Kraft rows by rational arithmetic, 23 seeded large-distance instances, 39 two-taxon lengths, the singleton and an infeasible forced cherry. Finite tests exercise examples and algorithms; the general statements are proved in the manuscript.
- Static Palomar metadata parsing, Lean module-header and length inspection, and comparison of the seven Challenge, Solution and library declaration headers ran. No Lean compilation, comparator, axiom audit, kernel verification or registry submission ran.
