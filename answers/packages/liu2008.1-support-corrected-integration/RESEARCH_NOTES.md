# Research status and next steps

## Selected question and prior-work audit

Primary catalogue row: `liu2008.1`, Liu–Pearl–Brumfield–Edwards (2008), *Estimating Species Trees Using Multiple-Allele DNA Sequence Data*, Algorithm, p. 2083; DOI [10.1111/j.1558-5646.2008.00414.x](https://doi.org/10.1111/j.1558-5646.2008.00414.x).

The requested algorithm chooses automatically how many species trees to sample in the first-stage approximation of the joint gene-tree prior. The exact source uses **posterior harmonic means**, not bounded prior Monte Carlo averages. The main text proposes a pilot comparison against a longer recalculation. Treating its integrand as an arbitrary bounded variable and merely applying Hoeffding would miss its support problem.

At selection, the repository had 124 rows in the exact species-tree family “Full likelihood and Bayesian inference.” No `liu2008.1` directory/draft/PR was found on main, the inspected PRs #5–104, or branch names. Search and inspection are not exhaustive publication-priority certification.

Shortlist and exclusions:

| Question | Decision | Evidence |
|---|---|---|
| `ane2007.1` | Highest initial priority; parallel worker | The 2024 “Meaning and Measure of Concordance Factors” still describes BUCKy shrinkage strength as chosen a priori; DOI 10.1093/molbev/msae214. |
| `ane2007.4` | Candidate, not developed here | One-stage concordance sampling requested explicitly on p. 422 of Ané et al.; no specific later solution found in targeted searches. |
| `liu2008.1` | Developed here, **partial** | Exact support correction and finite-count impossibility; no optimal adaptive integrator. |
| `ane2007.5` | Candidate | Balanced gene-cluster priors; must distinguish new characterization from standard finite-mixture theory. |
| `ane2007.3` | Exclude broad original request | Larget 2013 conditional clade distributions estimate unsampled-tree probabilities; DOI 10.1093/sysbio/syt014. |
| `yang2014.2` | Already addressed | BPP Priors 2 and 3 assign equal probabilities to species counts; implemented by Yang 2015 and documented in the official BPP manual. |
| `huggins2011.1` | Already worked on and outside this family | PR #14. |

## Published work that limits the claim

The harmonic-mean/generalized reciprocal-importance identity is classical (Newton–Raftery 1994; Gelfand–Dey 1994). Zero-likelihood support must not be silently cancelled outside the posterior support. We claim a specific application, exact counterexamples and quantitative coalescent consequences, not invention of reciprocal importance sampling.

Liu's *BEST: Bayesian estimation of species trees under the coalescent model* (2008), DOI [10.1093/bioinformatics/btn484](https://doi.org/10.1093/bioinformatics/btn484), explicitly says BEST 2.0 merged the two-stage algorithms of versions 1.6/1.7 into a joint update algorithm. This published change already bypasses the numerical subproblem. The manuscript does not claim a bug in BEST 2.0 or any modern program. Historical executable behavior was not audited.

## Established in the manuscript and Lean source

- Arbitrary-measure integral identity: reciprocal moment = compatibility mass / evidence.
- Exact correction and an all-candidate characterization: uncorrected odds agree iff support masses are constant.
- Actual two-species, arbitrary-locus exponential coalescent densities: any prescribed factor B>1 at every positive inner sample count, including an adaptive realized count. Inner traces have zero variance.
- Actual continuous power kernel under an exponential divergence prior: arbitrary distortion for every locus count.
- Explicit no-data joint-density integration gives a polynomial marginal of the transformed minimum gene age. Its normalization and CDF are finite sums; the CDF bound tends to zero using harmonic-series divergence. The paper explicitly records the stochastic change-of-variable bridge.

See [verification](VERIFICATION.md) for the proof scope.
