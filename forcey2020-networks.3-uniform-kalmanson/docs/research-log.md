# Research and selection log

Screen date: 29 November 2026 (America/Chicago). Catalogue status for this directory: **Partial**.

## Original problem and exact scope

`forcey2020-networks.3` asks for necessary conditions for a network's resistance distance to be Kalmanson. The original source is Forcey and Scalzo, *Phylogenetic Networks as Circuits With Resistance Distance*, Frontiers in Genetics 11 (2020), article 586664, [Section 5.3](https://doi.org/10.3389/fgene.2020.586664). Their example attaches leaves to the vertices of `K3,3` and obtains a resistance metric that is not Kalmanson.

This draft fixes an abstract finite connected graph and a circular terminal order, and asks whether all positive conductances satisfy the inequalities. Its answer is exactly absence of a vertex-disjoint linkage joining alternating terminals. This is the selected new claim. The fixed-weight forest equations are supporting standard combinatorics, not the novelty claim. The original source question has broader quantifiers and therefore remains Partial.

The repository and PR inventory available in the session contained no earlier `forcey2020-networks.3` work. This is a session-specific screen, not a claim that all research on resistance geometry has been exhausted.

## Primary sources checked

| Source | Relevant result and boundary |
| --- | --- |
| [Forcey–Scalzo 2020](https://doi.org/10.3389/fgene.2020.586664), Section 5.3 | Source open question and non-Kalmanson network example. |
| [Forcey 2023](https://doi.org/10.1137/22M1473844), Theorem 4.2; [author manuscript](https://sforcey.github.io/sf34/kron.pdf) | Circular planar networks are Kalmanson in the boundary order. Remark 4.3 distinguishes fixed-weight Kalmanson metrics from circular planar realizability. It does not state the arbitrary-support, all-weight linkage equivalence proved here. |
| [Chaiken 1982](https://doi.org/10.1137/0603033) | Weighted all-minors matrix-tree theorem: the classical basis for the resistance/two-forest quotient. No novelty is claimed for that quotient. |
| [Shiloach 1980](https://doi.org/10.1145/322203.322207); [IBM primary record](https://research.ibm.com/publications/a-polynomial-solution-to-the-undirected-two-paths-problem) | Undirected prescribed two vertex-disjoint paths in `O(|V||E|)`, used for the recognition consequence. |
| [Gorbounov–Kazakov 2025](https://arxiv.org/abs/2501.01383) | Electrical phylogenetics, positive Grassmannians, and planar electrical Kalmanson metrics. |
| [Gorbounov–Kazakov 2026](https://arxiv.org/html/2601.08465v1), Theorems 3.3–3.4 | Characterizes whether a metric has a circular electrical realization using Grassmannian or response-matrix data. This is different from requiring a specified graph to work for every positive conductance assignment. |
| [Tarasov 2026 thesis abstract](https://www.hse.ru/en/edu/vkr/1162697106) | Explicitly describes grove split decompositions and fixed-order Kalmanson tests via response-matrix minors. Full text was not available from the public record, so full priority assessment against it remains incomplete. |

Searches combining Kalmanson with “all weightings”, “every conductance”, “vertex-disjoint”, “disjoint paths”, and “spanning forests” found no explicit duplication of the all-weight statement. This supports a provisional result, not an unqualified assertion of priority.

## Proof development and checks

1. For one two-forest, compute its contribution to each quartet slack. All `1 | 3` and `4 | 0` assignments cancel; the noncrossing pairing has coefficient `+2`, the crossing pairing `-2`.
2. Prove the graph bridge rather than assuming it. Grow two disjoint path supports to a connected bipartition; choose spanning trees of the two induced pieces.
3. Isolate a crossing forest by setting its edge conductances to one and all others to epsilon. Every different spanning two-forest has the same number of edges and therefore an outside edge. The explicit `epsilon = 1/(2^m+1)` defeats the at-most-`2^m` competing terms.
4. Test both inequalities, not only one. The construction makes both strictly fail.
5. Separate fixed weights from all weights. Equal-conductance `K4` is Kalmanson although the support has crossing linkages.
6. Independently compare rational grounded-Laplacian inversion, forest enumeration, and direct path search. All 766 connected labeled graphs on four and five vertices pass; exact counts are in `checks/results.json`.

## Candidates excluded before selecting this question

- **`asano2012.6` (minimum spread).** General NP-hardness had already been reported by original coauthor Jesper Jansson in the [October 2012 guest post](https://phylonetworks.blogspot.com/2012/10/an-open-question-about-computational.html), crediting independent reductions by Guillemot and Gambette. The original [author manuscript](https://www.df.lth.se/~jj/Publications/RF_phylogenetic_netw8_IS_2012.pdf) defines spread using interval counts of descendant-leaf sets. General hardness was therefore excluded, rather than presented again as new.
- **`cardona2009-metrics2.1` and `.2` (nodal diameters).** Existing session-accessible prior notes already explored the tree and TCTC diameter directions. They were excluded under the user's instruction to avoid previously attempted problems. No nodal-diameter claim is submitted in this directory.

## What remains open here

The fixed-weight structural problem, finding a useful circular order for a supplied weighted network, and descriptions of the geometry of favorable weight regions are not settled. The forest criterion is exact for fixed weights but may involve many terms; the practical polynomial support test applies to the universal-weight question. The supplied prototype uses exhaustive paths and is suitable for small instances, not an implementation of Shiloach's algorithm.

## Final publication selection

The coordinating agent's final exact-question search across all PR states returned no match for `forcey2020-networks.3`, so this directory remains selected for publication. The same check found earlier `asano2012.2` work in [PR #10](https://github.com/vltanh/phylogenetics-open-questions/pull/10); that candidate was excluded from the publication batch under the instruction to avoid previously worked questions. This final repository screen does not strengthen the separate, provisional literature-priority assessment above.
