# Sources

[Tabatabaee, Roch and Warnow](https://doi.org/10.1089/cmb.2023.0185) ask in Section 6, p. 1168, whether estimated branch lengths can improve rooting, especially under low incomplete lineage sorting. The [RECOMB paper](https://doi.org/10.1007/978-3-031-29119-7_3) poses the same problem on p. 54. Both the QR-STAR comparator and the paired methods here take a supplied unrooted species topology.

[Dasarathy, Mossel, Nowak and Roch](https://doi.org/10.1007/s00285-022-01731-5) give identifiability and a sequence-level reconstruction method with heterogeneous population rates. In Section 3.1, Propositions 1 and 2 of the [author preprint](https://arxiv.org/abs/1707.04300), quantile events select a rooted gene triplet and a constant cross-distance difference estimates a height offset. The paired procedure cancels that offset and uses agreement across independent loci. The assumptions here include a positive rate lower bound, a bounded pair hazard and a shared additive locus effect.

[Allman, Degnan and Rhodes, Proposition 1](https://doi.org/10.1007/s00285-010-0355-7) give the coalescent restriction to a triple and its gene topology probabilities. Proposition 3 and Theorem 9 address identifiability from unrooted topology distributions. The common-observation bound in the draft concerns finite samples. [Hoeffding](https://doi.org/10.1080/01621459.1963.10500830) gives the independent bounded-variable inequalities used within a matching.

## Related work

The [STELAR study](https://doi.org/10.1371/journal.pcbi.1014782) evaluates separately rooted gene trees as input to triplet inference. [Branch length transforms](https://doi.org/10.1093/sysbio/syag025) address metric fitting on given topologies. Here the target is a root edge selected from contrasts across loci. Related catalogue studies address [nonlinear root scores](https://github.com/vltanh/phylogenetics-open-questions/pull/249), [direct reconstruction](https://github.com/vltanh/phylogenetics-open-questions/pull/1449) and [topology-only information bounds](https://github.com/vltanh/phylogenetics-open-questions/pull/146).

The external comparison uses the [S201 data](https://gitlab.com/esayyari/ASTRALIII) of [Zhang et al.](https://doi.org/10.1186/s12859-018-2129-y). QR-STAR Appendix Table C1 classifies the 500K conditions as high ILS. The [implementation](https://pypi.org/project/qrstar/1.3.0/) runs with the method settings of Appendix C.2. The [replication protocol](EXPERIMENTS.md) describes the input serialization and score checks.
