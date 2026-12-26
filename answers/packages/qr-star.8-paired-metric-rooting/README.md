# Species-tree rooting by contrasts of paired gene distances

A paired-distance vote uses estimated gene-tree lengths to locate the root on a supplied unrooted species topology. Under the multispecies coalescent with population-specific rates and a shared additive locus effect, the method has finite risk bounds and uses logarithmically many triplet queries. Two exact gene metrics suffice with high probability as incomplete lineage sorting vanishes, while topology observations alone can require exponentially many loci. In a controlled sequence experiment the pooled vote improves exact recovery over QR-STAR, including at low lineage sorting discordance.

[Paper](docs/paper.pdf) · [TeX](docs/paper.tex) · [Question](../../../questions/qr-star.8.json) · [Sources](docs/SOURCES.md)

## Scope

The estimator uses estimated gene-tree branch lengths and needs no distance-error tolerance for its nearest-contrast votes. The benefit depends on the data. On the high-ILS S201 simulations, QR-STAR has higher exact success and pooled voting has slightly lower mean normalized clade error. The analysis assumes a correct unrooted species topology and allows a shared additive locus effect. Exact unrooted species substitution lengths alone give only chance minimax success with unknown population rates.

## Rooting a tree

Install the dependencies listed in [requirements.txt](checks/requirements.txt). Run `python3 -B rooting.py checks/species.tre checks/genes.tre`. Supply a binary species tree in Newick and one unrooted gene tree per line with nonnegative finite edge lengths, using the same simple labels on every tree. The output includes a root on the selected edge and omits branch lengths. A noisy query pointing outside the remaining subtree returns the least remaining edge.

The default votes across every pair of loci using the smallest absolute paired contrast. `--disjoint` pairs consecutive loci. `--eta` uses the threshold rule, with the exact-arithmetic zero threshold susceptible to floating-point roundoff. Combine `--eta` with `--disjoint` for Theorem 2. Theorem 7 treats nearest voting for either pairing scheme.

## Checks and proof map

Run `python3 -B checks/verify.py` for exact checks and `python3 -B checks/summarize.py` for empirical results. The [replication protocol](docs/EXPERIMENTS.md) gives the commands and inputs for the [controlled](checks/paired.csv) and [external](checks/s201.csv) experiments. The [standalone Lean archive](palomar-paired-metric-rooting.tar.gz) and [manifest](MANIFEST.sha256) identify the sources.

In `lean/` run `lake build` and `lake env lean scripts/Audit.lean`. The [Challenge](lean/palomar/PairedMetricRooting/Challenge.lean) contains comparison statements with proof placeholders. The [Solution](lean/palomar/PairedMetricRooting/Solution.lean) imports [Main](lean/PairedMetricRooting/Main.lean) independently. The audit checks the library and Solution. The [Comparator configuration](lean/palomar/PairedMetricRooting/comparator.json) specifies the targets.

Lean verifies contrast identities, the paired atom from marginal bounds, error control, independent-sample concentration, pooled voting with dependent matchings, halving and path risk, the log correction, lower-bound arithmetic and rate realization. The manuscript supplies the coalescent marginal and hazard argument, tree separator, matching construction, translated-cube limit and dated-tree realizations. Experiments and implementation are separate checks.

[Defs](lean/PairedMetricRooting/Defs.lean) specifies the contrasts and probability formulas. [Ballot](lean/PairedMetricRooting/Ballot.lean) defines safe pairs and vote totals.

[Formal scope](docs/REPORT.md) · [Credits](docs/CREDITS.md)

| Theorem | Implementation | Manuscript |
| :--- | :--- | :--- |
| `contrast_by_sister` | [Contrast](lean/PairedMetricRooting/Contrast.lean) | Lemma 1, three gene-sister cases |
| `rate_preimage_width` | [Contrast](lean/PairedMetricRooting/Contrast.lean) | Lemma 1, width of a time preimage |
| `paired_atom` | [Contrast](lean/PairedMetricRooting/Contrast.lean) | Lemma 1, atom and enlarged interval |
| `gap_and_two_locus` | [Contrast](lean/PairedMetricRooting/Contrast.lean) | Equation (4) and Theorem 2, two-locus remainder |
| `vote_certificate` | [Main](lean/PairedMetricRooting/Main.lean) | Theorem 7, unsafe votes on failure |
| `pooled_risk` | [Main](lean/PairedMetricRooting/Main.lean) | Theorem 7, pooled triplet risk |
| `common_observation_risk` | [Minimax](lean/PairedMetricRooting/Minimax.lean) | Theorem 4, common-observation lower bound |
| `three_root_prior` | [Minimax](lean/PairedMetricRooting/Minimax.lean) | Proposition 5, three-root one-metric minimax calculation |
| `realize_species_substitution_length` | [Minimax](lean/PairedMetricRooting/Minimax.lean) | Proposition 6, realizing the common species substitution metric |
| `nearest_one` | [Nearest](lean/PairedMetricRooting/Nearest.lean) | Theorem 7, strict pair vote |
| `gap_mono` | [Nearest](lean/PairedMetricRooting/Nearest.lean) | Theorem 3, nonnegative length bound |
| `one_pair` | [Nearest](lean/PairedMetricRooting/Nearest.lean) | Theorem 2, single-pair bound |
| `pair_risk` | [PairBound](lean/PairedMetricRooting/PairBound.lean) | Theorem 7, joint concordance |
| `matching_vote` | [Pool](lean/PairedMetricRooting/Pool.lean) | Theorem 7, across-matching concentration |
| `paired_product` | [Product](lean/PairedMetricRooting/Product.lean) | Lemma 1, independent pairing and residual interval bound |
| `triplet_risk` | [Ranking](lean/PairedMetricRooting/Ranking.lean) | Theorem 2, probability of a ranking error |
| `uniform_risk` | [Risk](lean/PairedMetricRooting/Risk.lean) | Theorem 4, common observation over all roots |
| `path_length` | [Risk](lean/PairedMetricRooting/Risk.lean) | Theorem 3, halving along the true path |
| `path_risk` | [Risk](lean/PairedMetricRooting/Risk.lean) | Theorem 3, true-path union bound |
| `upper_frequency` | [Tail](lean/PairedMetricRooting/Tail.lean) | Theorem 2, upper tail |
| `lower_frequency` | [Tail](lean/PairedMetricRooting/Tail.lean) | Theorem 2, lower tail |
| `error_sandwich` | [Tolerance](lean/PairedMetricRooting/Tolerance.lean) | Theorem 2, deterministic distance-error sandwich |
| `strict_triplet_ranking` | [Tolerance](lean/PairedMetricRooting/Tolerance.lean) | Theorem 2, concentration-to-ranking implication |
| `halving_step` | [Tolerance](lean/PairedMetricRooting/Tolerance.lean) | Theorem 3, integer candidate-set halving |
| `jc_distance_error` | [Tolerance](lean/PairedMetricRooting/Tolerance.lean) | Equation (9), deterministic clipped JC estimate |
