# Research and verification report

## Original scope

Dagstuhl §5.1 item 10, p. 150 asks for a network displaying every rooted binary input tree on its own leaf set. The parameters are the rank bound and the total number of taxa absent from at least one input. §4.2, p. 147 of the same published report announces fixed-parameter tractability by a kernel and, separately, tractability parameterized by rank and number of input trees. The kernel rules and their proofs are absent from the report. Searches of the repository, open and closed PRs, and primary literature found the published equal-leaf-set kernel and practical incomplete-tree heuristics, and no full proof of the claimed overlapping-leaf-set kernel.

## Contributions and remaining scope

The paper provides an independent constructive proof using display-graph width and rooted supertree compatibility after cutting the incoming reticulation arcs. For each observed leaf set there are at most (2^k) distinct input trees in any yes-instance. This bounds the number of trees in terms of the rank and the number of distinct leaf sets, giving an FPT algorithm for these parameters. A second proof uses changes to the arcs of a largest reference tree and boundedly many additional vertices. Both proofs allow singleton and two-leaf inputs, roots of embedded trees below the network root, and missing taxa internal to a subtree. The announced polynomial kernel size is credited to the working group and remains unverified by this manuscript.

## Checks performed

- Tectonic compiled the five-page PDF, and PDF text extraction checked the mathematical and bibliography output.
- Independently enumerated binary networks of rank zero and one on two, three and four labels by adjacency in topological order. Counts at ranks (0,1) were (1,2), (3,27), and (18,462), respectively. The duplicate topological labellings at four leaves were retained.
- For each oracle network, enumerated all choices of incoming arcs and restricted the results to every possible nonempty leaf subset. Both the reference-edit solver and the component/BUILD solver agreed on 1,508 profile/budget cases. These include every nonempty profile whose union has two or three labels, and sampled feasible and arbitrary four-label profiles. Every returned graph was checked for acyclicity and minimum rank. Its switches were tested against every requested tree.
- Both solvers produced rank-two witnesses for the three mutually distinct full triplets on three taxa. The component algorithm also produced a rank-zero witness for two trees on disjoint 25-taxon sets. The observed domains give (p=2) and (\ell=50).
- The reference programs implement explicit combinatorial search. The bounded-treewidth model checker underpinning the FPT bound was specified in the manuscript. It was not executed.
- Compared the eleven library, Challenge and Solution signatures, the comparator theorem list, Palomar metadata and static Lean source-policy checks. The library targets for per-domain and overall counts, width, parameter comparison, edits, component compatibility and FPT remain unfinished (ten proof holes). The implication from a constructive FPT machine to a decision machine has a proof script.
- The Lean model represents incomplete binary trees and concrete switched networks by arcs and rooted triples. Its final time targets use a finite-control Turing machine, length-delimited binary input, and an explicit polynomial factor. The equivalence of topological embedding to switch restriction and reduction from general to binary witnesses are proved in the paper. Lean compilation, Comparator and kernel auditing were deferred.
