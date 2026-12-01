# Primary-source and novelty screen

The catalogue ID is **allman2017.1**, from *Split Scores*, DOI [10.1093/sysbio/syw103](https://doi.org/10.1093/sysbio/syw103). It is distinct from `allman2017-statistically.1`, the indel/k-mer question. Existing PR #124 abbreviates that other ID in its title; its body and mathematical contents do not overlap this package.

## Sources read

| Source | Relevant existing contribution | Boundary of this draft |
|---|---|---|
| Allman, Kubatko and Rhodes (2017), [primary article](https://academic.oup.com/sysbio/article/66/4/620/2684527), [PMC](https://pmc.ncbi.nlm.nih.gov/articles/PMC6075200/) | Defines the normalized rank-four flattening score; discusses effects of split size, sequence length and branches; asks for the sampling law and comparison with same-size splits. | The score itself, its fixed-taxon consistency rationale and empirical balance effects are credited. The contribution is an exact common empirical spectrum and a uniform probability bound over all eligible splits. |
| Long and Kubatko (2021), [primary article](https://www.frontiersin.org/journals/genetics/articles/10.3389/fgene.2021.664357/full), [PMC](https://pmc.ncbi.nlm.nih.gov/articles/PMC8283673/) | Rank-score hypothesis testing, distributional approximations and tail bounds; discusses the need for joint-score theory. | Generic concentration, rank testing and normal approximations are not claimed as new. The new atom arises from a discrete collision event of the actual data, with simultaneous collapse over exponentially many splits. |
| Stevenson, Holland, Charleston and Sumner (2023), [primary article](https://link.springer.com/article/10.1007/s11538-023-01120-z), [PMC](https://pmc.ncbi.nlm.nih.gov/articles/PMC9886601/) | Subflattenings, their computational behavior, empirical score distributions, balance effects and sparsity calculations. | Computational sparsity and subflattenings are prior work. The lower bound here is specifically for balanced ordinary-flattening score vectors, not subflattenings. |
| Snyman, Fox and Bryant (2023), [primary article](https://pmc.ncbi.nlm.nih.gov/articles/PMC9911492/), [DOI](https://doi.org/10.1007/s00285-023-01875-y) | Population flattening rank from vertex separation, and its relation to parsimony on binary trees. | Population rank characterization is prior work. The new result concerns empirical spectra at finite sample sizes. |
| Hoeffding (1963), [primary publisher](https://www.tandfonline.com/doi/abs/10.1080/01621459.1963.10500830) | Bounded independent-variable concentration. | Used as standard background. Lean applies Mathlib’s existing bounded-MGF and independent-sum results; no new Hoeffding inequality is claimed. |

## Repository screen

The batch initially screened 213 PR bodies/titles and found no selected-ID overlap. The coordinating agent subsequently checked PRs 214–236 and again found no candidate-ID or relevant conceptual overlap. Adjacent work on ambiguity-induced quartet rank reversal, population sampled-state rank and indel moments was treated as distinct and excluded from the novelty claim.

Primary-source searches included combinations of “split scores”, “permutation matrix”, “collision”, “birthday”, “sample complexity”, “sparse”, “identical”, “sequence length”, “exponential” and “flattening”. They found the sources above and the familiar sparsity/runtime and balance-bias discussions, but no simultaneous collision certificate, weighted/bootstrap persistence theorem, or the stated exponential information gap. Absence from these searches is a documented novelty screen, not a guarantee that no unindexed result exists.

## Selection decision

Generic random-matrix asymptotics and concentration bounds were rejected as insufficiently new in light of Long–Kubatko. The chosen route directly addresses the authors’ desired score distribution: it specifies a large exact atom shared by the true and false balanced scores, gives a practical exact diagnostic, and proves an information bound that persists through weighting and bootstrap. The positive binary comparison separates loss in that score input from absence of a recoverable central split in the alignment.

The result is deliberately reported as partial progress on `allman2017.1`. The unrestricted score distribution, off-atom behavior and a sharp converse sampling threshold are not settled.
