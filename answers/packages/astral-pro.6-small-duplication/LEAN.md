# Statement and proof correspondence

Lean proves the single-copy class score, pointwise and expected margins, sufficient rate regions and finite-sample bounds for unrestricted and witness-retaining searches. On sorted histories it derives the common margin from historical representatives, speciation triples and invariance of admission. The continuous-time distribution, loss-free rooting lemma, historical interpretation, quartet encoding and Algorithm 2 retention are inputs justified in the manuscript.

| Paper | Library | Declaration |
|---|---|---|
| Theorem 1, lower-score moments | [Moments](lean/SmallDuplication/Moments.lean) | `lower_margin_moments` |
| Theorem 1, explicit rate interval | [Moments](lean/SmallDuplication/Moments.lean) | `positive_duplication_interval` |
| Theorem 2, complete sorting under bounded coalescence | [Decay](lean/SmallDuplication/Decay.lean) | `complete_sorting_conditioning` |
| Equation (1), size-biased Poisson gap integral | [Decay](lean/SmallDuplication/Decay.lean) | `poisson_gap_expectation` |
| Theorem 2, finite coalescent-rate threshold | [Decay](lean/SmallDuplication/Decay.lean) | `low_ils_region_nonempty` |
| Theorem 2, nested clades | [Concordance](lean/SmallDuplication/Concordance.lean) | `sorted_split` |
| Theorem 2, loss-free margin | [Top](lean/SmallDuplication/Top.lean) | `sorted_margin` |
| Theorem 1, tie-uniform lower score | [Top](lean/SmallDuplication/Top.lean) | `pointwise_lower_margin` |
| Theorem 1, expected quartet margin | [Top](lean/SmallDuplication/Top.lean) | `expected_quartet_margin` |
| Theorem 1, unrestricted search | [Top](lean/SmallDuplication/Top.lean) | `unrestricted_failure_probability` |
| Theorem 1, Algorithm 2 search | [Top](lean/SmallDuplication/Top.lean) | `restricted_failure_probability` |
| Theorem 2, common margin and moment bounds | [Top](lean/SmallDuplication/Top.lean) | `low_ils_margin_moments` |
| Theorem 2, common margin and moment bounds from historical trees | [Top](lean/SmallDuplication/Top.lean) | `from_history_margin_moments` |
| Theorem 2, unrestricted search failure bound | [Top](lean/SmallDuplication/Top.lean) | `low_ils_unrestricted_failure` |
| Theorem 2, unrestricted search failure bound from historical trees | [Top](lean/SmallDuplication/Top.lean) | `from_history_unrestricted_failure` |
| Theorem 2, candidate-restricted failure bound | [Top](lean/SmallDuplication/Top.lean) | `low_ils_restricted_failure` |
| Theorem 2, candidate-restricted failure bound from historical trees | [Top](lean/SmallDuplication/Top.lean) | `from_history_restricted_failure` |

## Trees and quartet classes

`Defs` encodes the simple-path condition, labelled leaves, overlap cost and quartet classes. `Side`, `Ports` and `Clade` prove cut separation, unique directions and the order of ancestor cones. `LCA` and `Cap` derive existence, uniqueness and the internal-vertex cap. `Branch`, `Median` and `Anchors` identify the anchor pair and `Score` proves the exact single-copy vote, including absent species. The general cap only needs a binary tree and a root edge. The definition of allowed roots imposes Algorithm 1 for the inference results.

`Hierarchy` uses nested species clades. For `SortedTree` the paper supplies representatives at the historical root, transfer of admission to all minimizing roots, and the clade separating a speciation triple. `Concordance` uses that triple fact on each outsider of a pair. The corresponding clades are nested. Their smaller member resolves the quartet, even when the pair itself arises across a duplication. The `from_history` results take `SortedLaws` and derive the margin internally. The `low_ils` results use `LowILSLaws` with that margin as a premise.

## Probability

The history constructions in Sections 2 and 3 justify the joint no-birth, MSC and witness probabilities, Yule moments and the integral bounds on loss exposure, sorting failure and the sum of gap weights. The model instantiates `CalendarPaths` with the positive durations along each species path. `Decay` uses a supplied product law for complete sorting and evaluates the integrals from the Poisson calculation. `Moments` and `Fast` prove the mean and second moment estimates.

`Sample` proves the one-sided risk bounds by applying Chebyshev to product samples. `Applications` counts discordant comparisons for strictly increasing quartets. `FastApplications` uses the common low-ILS bound. The single-family expected margin assumes integrability for the chosen root rule. The sample results bound the outer probability of existence of bad root choices. Distinct binary trees are represented by distinct quartet systems. The restricted results use the complete-witness retention property of supplementary Algorithm 2.

## Checks

`checks/verify.py` enumerates loss marks and evaluates the rate condition. `checks/low_ils.py` checks the joint coalescent constraints on small binary trees by rational transitions and gives a seeded simulation. `checks/sorted.py` evaluates every root on loss-free histories with up to two births, for balanced and pectinate four-species trees. It checks invariance of admission, including a duplication separating selected leaves, and proves the numerical inequalities of Section 3 by rational bounds.

The pinned Lake target includes independent comparison statements in [Challenge](lean/palomar/SmallDuplication/Challenge.lean). The axiom audit covers the library and [Solution](lean/palomar/SmallDuplication/Solution.lean). Challenge placeholders specify the targets and are excluded from the audit.
