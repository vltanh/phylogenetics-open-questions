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

Lean is source-reviewed and **uncompiled**. The probability-space construction, sampling-chain ergodic theorem, and ordinary exponential-distribution transformations are background interpretations; the integral identities, finite coalescent products, polynomial integrals and limit are actual Lean statements, not assumed hypotheses.

## Additional extension: exact divergence-age mean

This calculation is recorded for follow-up and **is not a manuscript/Lean theorem target**. With rate r, L>=2 loci and no sequence likelihood, set m=L-1. The uncorrected marginal density of x=exp(-r tau) is proportional to

`h_L(x) = sum_{k>=0} L/(L+k) x^k`.

Its normalizer is `A_L = L/(L-1) H_(L-1)`. Termwise integration against `-log x` gives

`E[tau] = (1/r) [zeta(2)/H_(L-1) - 1/(L-1)]`.

The underlying partial-fraction identity is

`1/[(k+L)(k+1)^2] = (1/(L-1))/(k+1)^2 - (1/(L-1)^2)[1/(k+1)-1/(k+L)]`.

All terms of the original series are nonnegative, justifying interchanges by Tonelli. The intended prior mean is 1/r. The polynomial CDF theorem in the paper already proves collapse without this infinite-series calculation.

An even broader unformalized extension: for any continuous divergence prior F with lower endpoint zero, and positive independent waiting times whose minima decrease to zero almost surely, the distortion weight conditional on tau tends to 1/F(tau). Its prior integral diverges, whereas its mass above epsilon is bounded by (1-F(epsilon))/F(epsilon). Thus normalized age mass collapses to zero. Shared positive random coalescence rates can be conditioned on first, covering many population-size mixtures. Check finiteness of each finite-L normalizer before applying this argument; the inverse-gamma population-size model appears to meet it, but that complete statement is not claimed here.

## What remains open

1. Compute/certify the compatibility mass for broad species-tree priors at useful cost.
2. Design an adaptive allocation rule for the **corrected** evidence, with an explicit error criterion and optimality class.
3. Preserve nonnegative unbiased evidence estimation if a pseudo-marginal outer sampler is used; naive optional-stopping averages are biased.
4. Extend the explicit no-data analysis to all positive population-size mixtures and non-exponential divergence priors.
5. Compile and kernel-check the Lean draft, run the Palomar comparator, and obtain independent mathematical/publication-priority review.
