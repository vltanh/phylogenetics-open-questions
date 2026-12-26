# Primary-source screen and provenance

The source row and papers were checked during this research session. No bibliography entry is used to assert a new weighting method.

| Source | Direct primary link | Role |
| --- | --- | --- |
| Sayyari and Mirarab (2016), *Fast Coalescent-Based Computation of Local Branch Support from Quartet Frequencies* | https://doi.org/10.1093/molbev/msw079 | Original question, local quartet model and branch-support motivation |
| Zhang and Mirarab (2022), *Weighting by Gene Tree Uncertainty Improves Accuracy of Quartet-based Species Trees* | https://doi.org/10.1093/molbev/msac215 | wASTRAL and its weighted localPP; establishes the broad weighting proposal has already been pursued |
| Rabiee and Mirarab (2022), *QuCo: quartet-based co-estimation of species trees and gene trees* | https://doi.org/10.1093/bioinformatics/btac265 | Equation (5) supplies the existing marginalized likelihood and its conditional-model simplification |
| Ng, Barketau, Cheng and Kovalyov (2010), *Product partition and related problems of scheduling and systems reliability: Computational complexity and approximation* | https://doi.org/10.1016/j.ejor.2010.05.034 | Source NP-completeness of Product Partition on positive integers; our explicit polynomial reduction is separate |
| Repository question catalogue | https://github.com/vltanh/phylogenetics-open-questions/blob/main/questions.tsv | Exact question identity and wording |

Searches covered the original paper and later weighting work, QuCo, BUCKy/Bayesian concordance uncertainty approaches, exact posterior uncertainty, and Product Partition complexity. General Bayes-factor, importance reweighting and mixture identities are not claimed as new. The searched literature did not expose a duplicate of this sharp scalar completion range or this explicit high-support reduction. This is a bounded novelty screen, not certification that no related result exists.

The organizing agent screened existing repository directories and previous PR topics before assignment. Previously developed exact topology tests, dependent-locus evidence and split-size contraction inconsistency were excluded from this package.

## Model provenance

The MSC three-topology quartet law and conditional-independence/Bayes interpretation are cited background. The paper states its observation-channel assumptions before using the formula. For a nonuniform known reference prior, likelihoods would be proportional to posterior coordinates divided by that reference prior; a single scalar coordinate generally does not provide this correction. This package deliberately fixes the uniform reference prior throughout rather than silently treating arbitrary reported support as likelihood.
