# Statement alignment and checks

The paper considers a known-parameter likelihood and a separate finite nuisance-profile experiment. The source keeps these likelihoods distinct. Under equal topology priors the data-generating likelihood determines the probability of recovering the true topology. Agreement with at least one exact ML winner is computed using the whole tied maximum set. Distances break their ties uniformly.

| Manuscript | Compared targets | Content |
| --- | --- | --- |
| Brownian likelihood insertion | `quadratic_identity`, `closest_pair` | Contrast cost as a topology-independent term plus a strictly positive coefficient times the putative sister distance |
| Theorem 1 | `exact_factor`, `independent_loci`, `offdiag_range`, `metric_properties`, `distinct_winners`, `forced_pair`, `all_equal`, `universal_metric_iff` | Conditional pair likelihood, product across loci, explicit metric and sharp repeated-value criterion |
| Theorem 2 | `radical_order`, `same_count_obstruction`, `four_reduction`, `success_reversal`, `agreement_reversal`, `profiled_reversal` | Rational Wright–Fisher count probabilities, exact chord comparison, fixed and profiled decision reversal, and identical-pair obstruction |

The 16 statements have an uncompiled Lean implementation, independent Challenge and forwarding Solution with matching signatures. Four direct holes remain in the duplicate-permutation case of `universal_metric_iff`, the integer-radical order lemma, the four-triple reduction and the 45-setting profiled enumeration. The reference code performs all four comparisons numerically using exact rationals and integer operations except for the displayed decimal conversions. Kernel decision tactics in the draft have not been run. Elaboration and kernel verification are pending.

The six-copy calculation exhausts all 343 ordered observations and validates the marginal and joint drift tables. A separate rational square-root enclosure checks unambiguous chord orders through fourteen copies. The fourteen-copy profile checks every strictly ordered observation changing the decision and all 45 nuisance settings. Any permutation has the same contribution after relabelling. The likelihood-ratio witness on (1,2,2) is checked independently. [Executable checks](../checks/verify.py)
