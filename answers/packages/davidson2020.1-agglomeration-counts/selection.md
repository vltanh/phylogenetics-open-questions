# Selection and remaining questions

The catalogue was searched within statistics, beginning with older questions in fast convergence, reconstruction, and information bounds. Source definitions and existing repository PRs were checked before choosing a target. This note records the scope decisions; it does not claim progress on deferred questions beyond the observations stated.

| Candidate | What was checked or established | Why deferred |
|---|---|---|
| `janson2004.4` | The original robust-reconstruction question asks for uniform noise parameters over trees with `br(T) λ₂² < 1`. The paper's reconstruction criterion uses an infimum over antichains. | A finite high-degree prefix does not refute this statement: uniformity in depth is a different quantifier. No valid uniform-parameter counterexample or proof was established. The exact question remains open here. |
| `janson2004.2`, `.3` | Existing PR inventory showed overlapping work in PR 32 and PR 9. | Avoid duplicate packages. |
| `evans2000.6`, `.7` | Inspected the Ising information question and later information-percolation work. Conditional independence gives a familiar special-case information inequality. Later chi-squared/synchronization bounds have a different scope from the original KL question. | The easy observation would not settle the intended general information inequality. No general KL result established. |
| `bhatnagar2011.1` | Inspected the population-dynamics question. Olvera-Cravioto's 2019 paper proves Wasserstein convergence for a broad recursion class. | A generic resampling/convergence lemma would risk repackaging established work while leaving the original faithfulness question unresolved. |
| `erdos1999-part1.1` | Considered compatibility and sequence-length guarantees. | The remaining consistency and quantifier issues did not yield a short, trustworthy general result within the throughput budget. |
| **`davidson2020.1`** | Definition 3.1 and Problem 3.5 concern labels on the fixed internal vertices, decreasing away from infinity. This is exactly a rooted linear-extension count summed over roots. | Chosen: complete fixed-input algorithm, exact definition bridge, and sharp unique minimizing shape can all be established. Classical counting tools are credited explicitly. |

## Sources used in selection

- Janson and Mossel, *Robust reconstruction on trees is determined by the second eigenvalue*, [arXiv:math/0406447](https://arxiv.org/abs/math/0406447), especially Theorem 3.3 and the uniformity question.
- Evans, Kenyon, Peres and Schulman, *Broadcasting on trees and the Ising model*, [author-hosted paper](https://users.cms.caltech.edu/~schulman/Papers/evansKPS00Ising.pdf).
- Abbe and Boix-Adsera, *An information-percolation bound for spin synchronization on general graphs*, [arXiv:1902.02431](https://arxiv.org/abs/1902.02431).
- Bhatnagar, Sly and Tetali, [arXiv:0903.4812](https://arxiv.org/abs/0903.4812).
- Olvera-Cravioto, *Convergence of the population dynamics algorithm in the Wasserstein metric*, Electronic Journal of Probability 24 (2019), [DOI:10.1214/19-EJP315](https://doi.org/10.1214/19-EJP315).
- Davidson and Martin del Campo (2020), [original full article](https://www.frontiersin.org/journals/genetics/articles/10.3389/fgene.2020.584785/full).
- Shah and Zaman (2011), *Rumors in a network: Who's the culprit?*, [MIT primary repository](https://dspace.mit.edu/entities/publication/4237f531-2bb9-400c-90c6-a55add1efe3c), DOI:10.1109/TIT.2011.2158885.

## Established here

The complete fixed-tree count is the sum of classical rooted hook-length counts, with a practical exact reroot implementation. The source-definition correspondence and the leaf-removal recurrence are proved directly in the manuscript and supplied as Lean drafts. All finite trees obey `A(H) ≥ 2^(m−1)`, with equality exactly for paths, and the stronger `A(H) ≥ L 2^(m−2)` holds for `m ≥ 2`. Hence precisely the caterpillar phylogenetic shape minimizes the count for each taxon number.

## What remains outside this package

The package does not characterize the maximizing subcubic skeletons, determine the measure of NJ cones, infer topology probabilities from combinatorial counts, or solve the older deferred information/reconstruction questions. It does not claim that the classical hook formula, its reroot algorithm, or the general tree extremum are previously unknown. Gao and Peng give the equivalent shelling count and a stronger general
degree-factorial bound. Their published results apply through the two-to-one
edge-shelling correspondence in the manuscript. [Gao and Peng](https://doi.org/10.1007/s10801-020-00965-0)
