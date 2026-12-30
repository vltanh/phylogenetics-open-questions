# Verification record

## Biological interpretation

[Rosenberg](https://rosenberglab.stanford.edu/papers/topconc.pdf), Section 2.1 and Figure 2, defines concordance using a collapsed genealogy for multiple sampled lineages per species. Section 5.6, pp. 244–245, asks whether a joint model could assign relative probabilities to explanations and estimate exchange from concordance. This is a model-building question. Uniqueness of every parameter from an arbitrary uncalibrated fraction is impossible if the calling mechanism can ignore the true tree.

[Wen and Nakhleh](https://doi.org/10.1093/sysbio/syx085) describe sequence likelihoods conditional on genealogies under a network model. [Li et al.](https://doi.org/10.1093/sysbio/syaa084) combine coalescence with gene-family processes. The selected copy and observed report still need a sampling rule. [Dalquen, Zhu and Yang](https://doi.org/10.1093/sysbio/syw063) estimate migration using genomic sequences. The stopping-rate experiment in the paper uses population frequencies of reported concordance and assumes an exponential duration with supplied rate for each stratum.

## Mathematical checks

* A finite probability kernel integrates a copy law, conditional genealogy, alignment distribution and caller. Event marks distinguish actual transfers from opportunities. The probability interpretation requires nonnegative rates, valid conditional laws and positive probability of the event for conditioning.
* The generator has a common constant null vector. The minimum principle makes the shifted operator invertible. Resolvent comparison applies to the direct sum and the difference of initial averages. A zero denominator forces zero joint probability on both sides.
* In the switching triplet, forward and reverse rates refer to changes of ancestral location backward in time. Cancelling a pole can hide exchange even with a nonconstant concordance curve. The lower bound on the number of observations uses explicit positive biological parameters for arbitrary stopping rates. The posterior segment preserves the dependence between the explanations.
* The single-population bounds admit all row-stochastic callers consistent with the error cap. Disintegration uses arbitrary conditional laws on rows of zero mass. The positive lower bound on the observed event permits the reciprocal transformation in the optimization.
* The opportunity calculations combine equal products before testing the signed weights. The lower bound allows arbitrary interior binary tables. Visibility assumes distinct subset sums, observable contrasts and a bound on competing model size. Inactive controls need no additional probes. Recovering the full table by division requires positive diagonal costs.

## Exact computations

[verify.py](verify.py) regenerates the values in [results.json](results.json) from exact rational inputs. The example in the [package guide](../README.md) uses [clocks.py](clocks.py). Its triplet inverse requires regular parameters and rational poles. It checks each supplied frequency, including any beyond the fitting design. A separate calculation enlarges the chain to mark whether a switch occurred, integrates copy errors and enumerates the informative and constant alignment cases. It tests the first-event formulas against the resulting conditional frequencies, including a zero-probability conditioning event and cancelled poles.

[discordance.py](discordance.py) sweeps breakpoints of the mandatory excess and constructs joint witnesses. The tests maximize over arbitrary category subsets to check the cost independently. The case of complete contamination tests the algebraic extension at `R = 1`. The exposure checks include perturbations of both signs and reject geometric increments whose limiting law is invalid. [bounds.py](bounds.py) uses exact simplex pivots and the reciprocal transformation. The tests check endpoint tables directly against the constraints, including fixed exchange fractions and infeasible programs.

[panels.py](panels.py) compares a direct sum over patterns with grouped moments, reconstructs active survivals and response tables from adaptive queries, and supplies interior binary witnesses for insufficient consecutive scalar designs. The numerical checks supplement the proofs. The Python implementation has no formal refinement proof.

## Formal checks

The [map](../docs/FORMALIZATION.md) links every numbered result to its exports. The declaration audit permits only `propext`, `Classical.choice` and `Quot.sound` in the proof library and Solution. Only the independent Challenge uses proof placeholders. Comparator checks the exports with Lean, verified Con-Ron and NanoDa. The route check compares the references inside the paper's proofs with the dependencies obtained from the proof terms. The [local verification instructions](../SUBMISSION.md) cover the checks, archive and manifest.
