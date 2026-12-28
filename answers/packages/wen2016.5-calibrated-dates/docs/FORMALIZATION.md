# Proof map

[Paper](paper.pdf) · [TeX](paper.tex) · [Statement table](theorem-map.tsv) · [Dependencies](paper_routes.tsv) · [Scope](REPORT.md) · [Checks](VERIFICATION.md)

The [statement table](theorem-map.tsv) maps each paper label to library declarations and independently stated targets. [Challenge](../lean/palomar/CalibratedDates/Challenge.lean) imports [Statements](../lean/CalibratedDates/Statements.lean) and its definition modules. [Solution](../lean/palomar/CalibratedDates/Solution.lean) uses proofs from the [library](../lean/CalibratedDates.lean).

## Random losses

* [Core](../lean/CalibratedDates/Core.lean) defines the geometric weights, reported expectation, clipping map and zero test. [Geometric](../lean/CalibratedDates/Geometric.lean) proves range, support and tail bounds.
* [Correction](../lean/CalibratedDates/Correction.lean) proves the renewal identity, inverse and identification by a vanishing test with some positive shifted mean. The algebra uses expectations that preserve the unit interval.
* [Dates](../lean/CalibratedDates/Dates.lean) proves strict underestimation before binning, order preservation and the zero-test preimage formula. For a probability law with an almost surely positive designated coordinate, `calibrator` establishes a positive denominator and the rate identity.

## Whole-tree likelihood

* [EpochDefs](../lean/CalibratedDates/EpochDefs.lean) defines `backward` by the first-event integral, and `compileEpoch` by signed exponential coefficients. [Epoch](../lean/CalibratedDates/Epoch.lean) integrates a single term, collects successor coefficients, verifies the recursive compilation and proves stabilization at sufficient depth. The rate theorem compares population pair counts across a merger.
* [BayesDefs](../lean/CalibratedDates/BayesDefs.lean) defines product likelihoods, finite posterior means and the Metropolis transition. [Bayes](../lean/CalibratedDates/Bayes.lean) proves likelihood positivity, the truncation bound and its effect on posterior means. [Sampler](../lean/CalibratedDates/Sampler.lean) proves transition nonnegativity, unit row sums, detailed balance and stationarity.

## Inference under sampling error

* [SampleDefs](../lean/CalibratedDates/SampleDefs.lean) specifies weighted observations, candidate fit inequalities and their error bounds. [Sampling](../lean/CalibratedDates/Sampling.lean) gives a simultaneous score radius using Mathlib's bounded sub-Gaussian inequality.
* [Enclose](../lean/CalibratedDates/Enclose.lean) proves bounds for all fitted parameters on one event. [Consistency](../lean/CalibratedDates/Consistency.lean) shows that every fit concentrates in rate and latent test means as the sum of squared weights vanishes.

## Hybrid species and dates

* [GallDefs](../lean/CalibratedDates/GallDefs.lean) specifies the waiting-time integrals for parental, hybrid-parent and within-hybrid pairs. [Coalescent](../lean/CalibratedDates/Coalescent.lean) evaluates their Laplace tests. [Identifiability](../lean/CalibratedDates/Identifiability.lean) recovers compression, parental ages and inheritance, proves the monotonicity identifying hybridization time and finds the basal pair. [Gall](../lean/CalibratedDates/Gall.lean) proves uniqueness with fixed roles.
* [NetworkDefs](../lean/CalibratedDates/NetworkDefs.lean) defines the labelled network code and its signature. [Signal](../lean/CalibratedDates/Signal.lean) proves the analytic forms and bounds. [Orientation](../lean/CalibratedDates/Orientation.lean) determines the hybrid label and proves signature injectivity. [Separation](../lean/CalibratedDates/Separation.lean) derives separation outside any neighbourhood on a compact admissible set.
* [DataDefs](../lean/CalibratedDates/DataDefs.lean) specifies independent reported vectors with a common measurement law. [Observed](../lean/CalibratedDates/Observed.lean) proves the finite and asymptotic guarantees from these reports and the latent pair marginals. In particular `network_consistency` controls every feasible candidate in the compact search domain.
* [Limits](../lean/CalibratedDates/Limits.lean) gives the confounding example for arbitrary unknown age loss, invariance of the between-species pair laws under variation of hybridization age and a probability bound for a strictly positive minimum estimate.
