# Prior-work and selection audit

Audit date: November 29, 2026. Question: `gavryushkin2016.2`, Metric geometry and geodesic algorithms.

## Repository exclusion check

The coordinating agent searched current repository contents, open/closed PRs and branches. No exact `gavryushkin2016.2` package, PR, or branch was identified. The full-family audit excluded previously worked questions, including Amenta bounds (#33), Owen–Provan means and Lin hulls (#44), Kupczok medians (#200), and Lin tropical regression (#180). This directory advances a distinct source question and does not revise those packages. Search absence is evidence, not a guarantee against undiscovered overlap.

## Primary literature

1. Gavryushkin–Drummond, *The space of ultrametric phylogenetic trees*, JTB 403 (2016), 197–208, doi:10.1016/j.jtbi.2016.05.001; final arXiv 1410.3544v5. Problem 15 explicitly asks about prior continuity and probability-based distances. The earlier arXiv versions differ elsewhere; the final version was used.
2. Koskela, *Zig-zag sampling for discrete structures and nonreversible phylogenetic MCMC*, JCGS 31 (2022), 684–694, doi:10.1080/10618600.2022.2032722, Section 3 Eq. 9. Provides the interval-coordinate Kingman density and sampler. We credit this existing realization; we do not claim a first density formula or first sampler in tree space.
3. Heled–Drummond, *Calibrated birth–death phylogenetic time-tree priors for Bayesian inference*, Systematic Biology 64 (2015), 369–383, doi:10.1093/sysbio/syu089, Eq. 5 and surrounding discussion. Establishes the uniform ranked-history factor for uncalibrated birth–death priors and discusses nontrivial calibration effects.
4. Gernhard, *The conditioned reconstructed process*, JTB 253 (2008), 769–778, doi:10.1016/j.jtbi.2008.04.005, Theorems 2.3 and 2.5. Gives uniform ranked histories and conditioned event-time densities. The package's birth–death example uses this precise positive-origin conditioning.
5. Kingman, *The coalescent*, Stochastic Processes and their Applications 13 (1982), 235–248, doi:10.1016/0304-4149(82)90011-4. Original merger process and holding-time law.

Queries included the original title with “Problem 15”, “continuous”, “prior”, and “density”; “tau-space t-space bi-Lipschitz”; coalescent boundary density; birth–death continuity; ranked-history priors; calibrated birth–death priors. Both available search engines were used, with final claims supported by primary sources. No direct published version of the exact-marginal repair characterization was found. Quotient descent and determinant-one changes of coordinates are standard mathematics, and are not individually advertised as new discoveries.

## What is proposed here

- One necessary-and-sufficient quotient trace criterion for arbitrary continuous chamber densities.
- A precise rigidity conclusion for independent fixed topology weights with a positive common-star trace.
- An exact-marginal positive continuous repair for every positive finite topology distribution, with a simple sampler.
- A pointwise L1 identity and removed-mass bound for arbitrarily small repairs in the exponential example.
- Explicit account of full-dimensional versus fixed-root reference volumes and the limits of density-only metric constructions.

## Remaining source question

No objective defining “optimal parameterization” is selected or solved. Curvature, means, inference mixing and geodesic complexity remain separate considerations. General singular priors and discontinuous rates are outside the claimed continuous-kernel class. Overall status is Partial.
