# Review and Lean coverage

[Manuscript](paper.pdf) · [Witness data](../checks/witness.json) · [Exhaustive verifier](../checks/verify.py) · [Lean development](../lean/CassThreeTrees/Verified.lean)

## Sources and algorithm

Kelk, Scornavacca and van Iersel ask about minimizing level for the softwired cluster union of three binary trees. Figure 9 gives their four-tree input and Figure 10(a) gives a level-three network representing it. The four-tree cluster sets are transcribed in the witness data. Their union differs from the three-tree union only by `{1,5}`. Lemma 1 reduces level minimization for a separating family to simple networks. [Journal article, Lemma 1, Section 7.2 and Section 8](https://doi.org/10.1109/TCBB.2011.128)

The original CASS Algorithm 1 uses proper ST-sets, a dummy root and a dummy taxon whose deletion skips collapse. Kelk et al. also permit the active taxon set itself as an ST-set. The verifier checks both definitions, and their level-four traces use different attachment indices. It suppresses no valid candidate by allowing two attachments on one edge for the negative search. Each positive trace uses only distinct edges. The source choice is any qualifying simple network at the first successful budget. The trace witnesses success, and exhaustive failure through budget three makes the first successful budget independent of candidate order. The uncapped PhyloCass replay checks the result for a specific implementation. [Original CASS, Algorithm 1 and Section 4](https://arxiv.org/abs/0910.3082) [Kelk et al., Sections 4.1 and 7.1 and Appendix A.2](https://arxiv.org/abs/1103.1834) [Pinned native implementation](https://github.com/leovaniersel/PhyloCass/tree/9adde9de121d663c02e5ed1e55811bcd60789ed0)

## Formal coverage

| Verified fact | Lean declaration |
| --- | --- |
| Sizes, distinctness, and laminarity of the input cluster hierarchies | `three_binary_inputs` |
| Separating property of the input | `separating_input` |
| Cluster support and reachability in the incompatibility graph | `connected_input`, `incompatibility_paths` |
| An incompatible cluster triple after deleting each taxon | `leaf_deletion_triple` |
| Degree conditions, clusters from switchings, internal connectivity after any vertex deletion, and the reticulation numbers of the explicit networks | `representing_level_three_witness`, `representing_level_four_witness` |

The level-four graph in Lean is the cleaned proper-ST-set trace graph. The exhaustive recursive CASS transition search and the trace replay are checked in Python. The manuscript proves why the separation and deletion certificates rule out all networks of smaller level. The lower-bound proof invokes Kelk et al.'s general separating-family reduction.

## Reproducibility

The frozen [PR source](https://github.com/vltanh/phylogenetics-open-questions/tree/7a3832c35a44b8d587c6e6b9415cf8f6070f2e3c/answers/packages/kelk2012.3-cass-three-trees) passes the Python replay under its ST-set convention and the archived-file hash. Its Lean build stops at the reserved `local` binder and its proof files contain holes. The pinned package builds with warnings treated as errors and its axiom audit allows `propext`, `Classical.choice`, and `Quot.sound`.
