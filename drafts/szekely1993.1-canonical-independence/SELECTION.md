# Selection and stopped-route checkpoints

The session began with longstanding algebraic questions and checked the existing pull requests before committing new work.

| Candidate | Established before stopping | Remaining scope | Decision |
| --- | --- | --- | --- |
| `matsen2008.2` | [PR #39](https://github.com/vltanh/phylogenetics-open-questions/pull/39) already supplies an exact averaged pair/fourth-moment projection for all orders, reconstruction using at most three cardinalities, and strict proper-marginal obstructions for every `n ≥ 6`. | A simple full inequality/facet description of the star mixture polytope is not supplied by that projection result. | Stopped the duplicate projection route; no new claim is made here. |
| `matsen2008.3` | A fixed-anchor quartet route suggested cubic work, but [PR #42](https://github.com/vltanh/phylogenetics-open-questions/pull/42) already gives a stronger adaptive quadratic-query pair-disentangling algorithm with linear auxiliary space. | Its pair result does not determine faster or optimal complexity for all larger mixture multiplicities. | Stopped the dominated pair route; no new claim is made here. |
| `szekely1993.1` | The 1993 conjecture has a direct characteristic-zero Jacobian consequence; the coefficient-ring and normalization-slice strengthening admits a short uniform leading-monomial proof. No prior PR in the checked index treated this question. | Ideal generation, global stochastic membership and the statistical usefulness of invariant tests remain separate. | Selected for the mathematical draft and exact proof package in this directory. |

This record explains throughput decisions. It adds no theorem or improvement for either Matsen question and does not supersede the cited pull requests. Novelty of the strengthened 1993 result should receive normal literature review; the paper explicitly credits the routine characteristic-zero argument.
