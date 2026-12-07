# Review and Lean coverage

[Manuscript](paper.pdf) · [Estimator checks](../checks/verify.py) · [Lean proof](../lean/TripletMetric/Verified.lean)

## Source and mathematical scope

STEQ averages counts of separating unrooted quartets over loci containing each pair. Section 4.4 gives its expected quartet matrix cost for reasonably balanced gene trees and a cubic worst case in the number of taxa per locus. Section 5 asks for a triplet-based extension. The anchored method applies to rooted gene trees with one lineage per species per locus. [Saha et al., Sections 2.1, 4.4 and 5](https://doi.org/10.64898/2026.02.27.708511)

Rhodes reconstructs the rooted tree by metrizing the modal triplet on every taxon triple. Yourdkhani and Rhodes give a weighted version that estimates internal lengths by rescaling an ultrametric obtained from weighted triplets. Degnan et al. justify modal rooted-triplet consistency. These published results supply the all-triples approach. Sayyari and Mirarab combine anchored distances across anchor pairs for unrooted quartets. [Rhodes, Theorem 1 and Section 7](https://pmc.ncbi.nlm.nih.gov/articles/PMC7650847/) [Yourdkhani and Rhodes, Theorem 3.1 and Remark 5.4](https://arxiv.org/abs/2002.04564) [Degnan et al., Theorem 3](https://rosenberglab.stanford.edu/papers/DegnanEtAl2009-SystBiol.pdf) [Sayyari and Mirarab, Theorem 1](https://doi.org/10.1186/s12864-016-3098-z)

A witness across the root for a same-side pair realizes the largest possible species triplet edge, while a cross-root pair has no concordant witness. The anchor tournament compares two orientations of the same observed triple, so they have the same denominator. The concentration bound conditions on the number of surviving loci for each triple and takes a union bound before anchor selection. Deletion may be taxon-specific and correlated within a locus when the full deletion pattern is independent of the tree. Average linkage preserves the correct merges if the estimated distance error is below half the separation of adjacent internal heights. Logarithmic height differences give the original internal coalescent lengths. The original pendant lengths are outside that identification result.

Allman, Degnan and Rhodes give the descendant-count caterpillar in the limit of zero and infinite coalescent lengths. Rhodes discusses the equivalence with the rooted-triple separation distance for averaging. The manuscript gives strictly positive finite lengths for that shape and a separate rooted UPGMA failure on four taxa. [Allman, Degnan and Rhodes, Section 2](https://arxiv.org/abs/1204.4413) [Rhodes, Remark 17](https://pmc.ncbi.nlm.nih.gov/articles/PMC7650847/)

## Formal coverage

| Result | Lean declarations |
| --- | --- |
| Population exponential depth and maximality across all witnesses | `opposite_anchors_recover_depth`, `all_witnesses_bounded_by_anchors` |
| Strict order and ties in two triplet orientations, and the tournament's opposing anchor | `anchor_comparison_orders_depth`, `tournament_finds_opposite_root` |
| Ultrametric properties and conversion to internal coalescent length | `anchored_distance_ultrametric`, `anchored_distance_separation_and_symmetry`, `log_height_difference` |
| Uniform perturbation by frequency error | `frequency_perturbation_bound` |

The Lean model assumes the rooted MSC triplet probabilities and the three-point property of MRCA depths. The manuscript proves the probability bound, average-linkage recovery and the streaming complexity. The Python checks compare pair counts to rooted LCA enumeration, verify the finite averaging counterexamples and replay the estimator on a seeded MSC simulation with missing taxa. The working memory bound counts the stored counters and distance values. The integer counters grow logarithmically in the number of loci, and the exact rational implementation can use additional bits.

## Reproducibility

The frozen [PR source](https://github.com/vltanh/phylogenetics-open-questions/tree/c105f23f72e1aa4ac2b4cb31d19fc2246d7079f7/answers/packages/steq.2-rooted-triplet-metric) passes its Python fixtures and archive hashes. Its Lean build elaborates statements with proof holes. The pinned Lean package builds with warnings treated as errors and its axiom audit allows `propext`, `Classical.choice`, and `Quot.sound`.
