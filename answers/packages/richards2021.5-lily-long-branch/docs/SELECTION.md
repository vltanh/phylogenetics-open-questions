# Selection and stopped routes

Review date: 29 November 2026. Catalogue base:
`0960bcc7ac47dc7e28b8be676aaefecac5665507`.

## Why this question

`richards2021.5` requests criteria under which clock violation makes Lily-Q
or an assembly method select a wrong tree in the infinite-data limit.
The source is Richards and Kubatko (2021),
[DOI 10.1007/s11538-021-00918-z](https://doi.org/10.1007/s11538-021-00918-z),
Section 5. The contribution sought here is an explicit sufficient condition
for the published Lily-Q score, including its data-dependent prior rate
and its summation over rooted representations of an unrooted quartet.

This route follows completion or recording of older questions from 2010
and 2011. Its useful output is an analytic inconsistency region with finite,
strictly positive parameters. A simulation in which the wrong tree happens
to win is insufficient for that purpose.

## Overlap and model screen

A targeted all-state repository PR search for the exact identifier
`richards2021.5` returned no existing package. Searches for Lily-Q
inconsistency and long-branch criteria found the original paper and its
subsequent relaxed-clock work, but no matching theorem. This is a targeted
screen, not a claim of exhaustive literature coverage.

The original paper already reports sensitivity to departures from the
molecular clock. Richards and Kubatko's later work,
*Site pattern probabilities under the multispecies coalescent and a relaxed
molecular clock: Theory and applications* (2022), likewise motivates
relaxed-clock inference by this sensitivity. Those observations are prior
work. The new claim must be the explicit asymptotic criterion for the
specified published procedure.

The publisher's Appendix 1.1 specifies independent Yule waiting times
with rates `4 beta`, `3 beta`, and `2 beta`. For a balanced rooted quartet,
the two orders of the first cherries receive equal probability. These are
the priors used here. The earlier arXiv root-age prior with conditional
uniform internal ages is a different model and is not substituted for
the published one.

Primary source inspected:
[publisher's article and Appendix 1.1](https://link.springer.com/article/10.1007/s11538-021-00918-z).
The companion thesis is used to inspect the empirical prior-rate formula
and the algorithm's treatment of rooted and unrooted trees. The paper and
checks explicitly disclose the repeated-index ambiguity in that formula
and cover both readings.

## Routes stopped or kept outside the claim

- A fixed-parameter likelihood comparison cannot establish inconsistency
  of the data-dependent Lily-Q procedure. The empirical prior rate and
  its infinite-data limit are included in the present argument.
- General misspecified-Bayes/KL theory does not by itself identify a wrong
  Lily-Q topology. The model-specific Fourier bounds must supply the
  strict wrong-topology score gap.
- The claim concerns Lily-Q on four taxa and its exact quartet output.
  It does not assert that every possible assembly method fails on every
  larger tree.
- The unrelated unrestricted-ML singularity route for `wascher2021.5`
  was stopped because Liu, Yu, and Edwards (2010),
  [DOI 10.1186/1471-2148-10-302](https://doi.org/10.1186/1471-2148-10-302),
  already establish the relevant unbounded-likelihood phenomenon.
- PoMo calibration and enlarged-alphabet routes were also stopped after
  relevant prior work was located. They are not repackaged here.

The arbitrary-taxon likelihood calculation for `richards2021.1` is pursued
in a separate directory and PR. Its algorithm is not needed as an
assumption of this inconsistency result.
