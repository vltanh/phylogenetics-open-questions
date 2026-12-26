# Research checkpoint

## Completed result

The six-taxon, permutation-invariant criterion in the paper disproves
Kleinman (2012), Conjecture 3.4.7. Its BME-like class membership is checked
against the literal source formula, its exact half safety radius is proved
over all positive real edge weights and all real perturbations, and its
strict global disagreement with BME is certified on an explicit strict
metric. This already settles the conjecture on its stated fixed taxon set.

The generic weighted-observation theorem also characterizes when mixtures
preserve strict reconstruction. Its application to arbitrary taxon-subset
BME mixtures uses the published BME safety-radius theorem as explicitly
identified background. The six-taxon counterexample does not depend on
assuming that background theorem.

## Deferred strengthening: disagreement for every number of taxa

The same invariant criterion

`C_n(T,D) = BME(T,D) + sum_x BME(T-x,D-x)`

has half safety radius by the mixture argument for every applicable taxon
count. A possible route to a strict disagreement example for every n >= 6
was identified but is not a theorem of this submission and is not covered
by its Lean proof draft.

For a leaf pair i,j, let b_T(i,j) be its BME coefficient and let s_T(i,j)
count singleton off-path branches. Direct deletion counting suggests

`sum_x b_(T-x)(i,j) = b_T(i,j) * (n - 2 + s_T(i,j))`,

where summands deleting i or j are zero. Consider an NNI edge with one
incident clade A of size n-3 and three singleton incident clades. Choosing
A with both a direct leaf and a deeper cherry should make the deletion
score difference across the NNI nonproportional to its BME difference.
At a metric with the central edge collapsed, the three binary refinements
tie. A small perturbation involving the third refinement's split, followed
by two coordinate perturbations, should separate the first two rankings
while preserving the gap to every other topology.

Remaining work is a full coefficient proof for all shapes of A, an explicit
perturbation with quantitative bounds, and a proof that every competitor
outside the chosen refinements retains a positive gap. These steps need
both independent mathematical review and a corresponding Lean development.
They are unnecessary for the completed six-taxon refutation, so work was
stopped at this checkpoint to prioritize a complete, auditable submission.

## Verification boundary

Exact Python replay, independent split enumeration, graph/deletion checks,
and independent mathematical/source audits were performed. Lean and the
Palomar Comparator were deliberately not executed. Closed Lean checks are
proof source intended for ordinary kernel reduction, not reported as an
already executed kernel verification. Bibliographic priority remains
subject to independent review.
