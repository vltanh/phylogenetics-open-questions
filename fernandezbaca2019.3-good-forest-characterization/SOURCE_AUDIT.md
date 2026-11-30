# Source and overlap audit

Audit date: 2026-11-29 (America/Chicago). Question: `fernandezbaca2019.3`.

## Repository

The main checkout and the first 285 PRs (all states, pages 1–3) were searched for `fernandezbaca2019`, `BuildNT`, and `PPSS`. No earlier attempted result for this question was found. The broader perfect-phylogeny batch excludes earlier work on Gusfield's query bound and PPH uniqueness, haplotyping approximation, missing-data separators, row splitting, convex spectra and compatible tree counting. This directory changes no other question.

## Original source

David Fernández-Baca and Lei Liu, *Tree Compatibility, Incomplete Directed Perfect Phylogeny, and Dynamic Graph Connectivity: An Experimental Study*, Algorithms 12(3):53 (2019), [doi:10.3390/a12030053](https://doi.org/10.3390/a12030053).

Read §§4.1, 4.2, 7 and 8. Section 8 defines good informally by the proportion of semi-universal vertices that have one tree edge. It asks about existence and efficient construction/maintenance. The paper does not specify a numerical threshold. Our static objective is an explicit precise interpretation; a whole-run algorithm remains outside the result.

## Prior results found — essential attribution

1. M.S. Rahman and M. Kaykobad, *Complexities of some interesting problems on spanning trees*, Information Processing Letters 94 (2005), 93–97. Its bipartite leaf/connector characterization is restated as Theorem 1.3 in the next paper. Its prescribed-leaf characterization is cited there in §3. The generic characterization is not new.
2. P.C. Li and M. Toulouse, *Variations of the maximum leaf spanning tree problem for bipartite graphs*, Information Processing Letters 97 (2006), 129–132, [doi:10.1016/j.ipl.2005.10.011](https://doi.org/10.1016/j.ipl.2005.10.011). Full primary PDF inspected. **Theorem 2.1 uses exactly the common-anchor Set Cover incidence graph of this draft.** Theorems 2.4 and 2.6 give stronger general-graph bounded-degree hardness. Theorem 3.3 addresses minimum edge weight with prescribed leaves; our degree-two implementation penalizes internal marked vertices. We credit the reduction and make no claim to a new graph-hardness theorem.
3. Giulia Bernardini, Paola Bonizzoni and Paweł Gawrychowski, *Incomplete Directed Perfect Phylogeny in Linear Time*, WADS 2021, LNCS 12808, 172–185, [doi:10.1007/978-3-030-83508-8_13](https://doi.org/10.1007/978-3-030-83508-8_13), [arXiv:2010.05644](https://arxiv.org/abs/2010.05644). Optimal `O(nm)` IDPP algorithm already exists. The source explicitly takes the 2019 experiments as motivation. It does not establish the total cost or probability distribution of the particular good-forest optimization studied here.

## Search record and limits

Queries included the exact original title; `semi-universal spanning forest`; `spanning tree maximize leaves prescribed subset degree two`; and the exact Li–Toulouse title. Search engines 1 and 2 were both used, with primary papers inspected. No claim is made that a short search certifies novelty. The deliverable is a literature-informed partial answer to the source's phylogenetic question.

## Rejected overclaims

- The leaf/connectivity theorem and common-anchor reduction are known, not newly discovered theorems.
- No positive fraction is guaranteed without hypotheses, but “good” in the original paper is not a formal threshold.
- Degree at most four applies to each input star's outdegree; the shared taxon may have unbounded graph degree.
- The binary MST construction is a snapshot algorithm. Rebuilding it at every iteration can be expensive.
- Counting marked internal vertices and counting marked leaves have additive complementary objectives; approximation ratios do not automatically transfer.
- The Lean draft proves the finite graph equivalences, not a machine model of NP-completeness or the actual BuildNT implementation.

## 2026-11-30 full-run extension

Re-read the original Sections 3.3, 4.1, 4.2, 7 and 8. Two-taxon inputs are valid for BuildNT, but the strengthened obstruction now uses rooted triples `(x_i y_i)|z` and nontrivial IDPP columns with two ones and a zero. It survives the stated preprocessing and forces zero good vertices at every nonterminal batch. This is a negative existence answer under every positive-fraction interpretation of “good”.

The new binary online reduction uses the **published** decremental minimum-spanning-forest theorem, not a new dynamic graph data structure: Holm, de Lichtenberg, and Thorup, JACM 48 (2001), 723–760, Theorem 6, DOI https://doi.org/10.1145/502090.502095, primary PDF https://u.cs.biu.ac.il/~rodittl/p723-holm.pdf. That theorem includes initialization and all deletions in `O(m log² n)`. The new application identifies the exact marked-leaf objective with edge costs, shows each parent edge has lifecycle `0 -> w(parent) -> deleted`, and uses only deletions in a constant-size copy gadget. The binary full-run bound is therefore `O(M log² M)`.

Also re-read Bernardini–Bonizzoni–Gawrychowski's primary PDF https://ir.cwi.nl/pub/31064/31064.pdf. Its component forests need not be subgraphs of the original graph (Section 2), and it does not optimize the marked-leaf objective. General MSF and offline reverse-time connectivity are established background, not novelty claims. Search terms included exact original title, “BuildNT HDT(0) spanning forest”, “good spanning forests phylogenetic”, and “dynamic maximum leaf degree two”.

Status is now **Claimed** for the precise negative-existence / binary-maintenance / general-hardness results. The previous static-only maintenance limitation is superseded. The HDT(0) scan bound and empirical explanation remain separate questions `.1` and `.2`. The final package identifies all formalization boundaries explicitly.
