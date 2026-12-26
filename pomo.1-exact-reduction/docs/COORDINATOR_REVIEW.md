# Coordinating and independent review

Reviewed 2026-11-29 against the pinned Mathlib source at
`31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. The coordinating agent reviewed
the paper and source; a separate research agent independently reviewed the
mathematical argument and formal scope. No compilation was performed.

## Established result

The full matrix of ordered, with-replacement allele samples has rank
`q + choose(q,2) min(N−1,k−1)`. Literal word probabilities are related to
canonical columns, including all zero columns, rather than replacing the
observation model with the full hidden population state. Positive explicit
minors prove every rank case. At `k=N`, a two-sided sampled split gives a
full-rank witness and excludes every smaller finite-state or signed real
linear representation through a single separator on that same split.

The independent reviewer found the sampling rank, same-split obstruction and
positive binary-tree perturbation mathematically sound on inspection. The
rank argument excludes smaller linear representations; arbitrary nonlinear
continuous latent encodings are expressly outside it.

## Review and corrections

The source now supplies the full-word/canonical-column bridge, distinctness
of the frequency vectors and positivity of the explicit minor. The continuity
proof was corrected to use the pinned Mathlib `Continuous.matrix_det` API.
The shared definitions contain the necessary `noncomputable section`.
No proof-source admissions or custom axioms were found. All 16 independent
target signatures and shared definitions match their sources.

## Executed validation

`checks/verify.py` passed exact rational checks of **216 canonical ranks**,
**216 minor determinants**, **48 full-word ranks**, **1,960 full-column
classifications**, and **12 split determinant identities**.

The coordinator wrote a separate checker, `checks/independent_ctmc.py`.
It passed **48 exact full-word probability-table checks**, including
normalization, and literal pruning calculations on **36 strictly positive
binary neutral-Moran CTMC trees**. Every selected flattening had the predicted
numerical rank; the smallest relative singular value was
`6.427820606178743e-7`. The floating-point calculation corroborates the
biological interpretation and is not part of the proof.

The final five-page PDF was visually inspected. Metadata validates against
the official v0.4 schema. The deterministic archive and payload manifest are
checked by `checks/package_submission.py --check`.

## Boundaries retained

`k=N` is the sharp threshold for independent sampling from one population,
or a zero-length star. It is not the optimal number of tips for every
positive-tree configuration. The `2N`-tip construction is a sufficient
witness. Comparisons use the same displayed split and one separator.

Finite-state pruning, invertibility/continuity of the matrix exponential and
the graph interpretation of binary resolutions are identified classical
background. The Lean targets prove the literal sampling and finite-matrix
statements, including persistence under any continuous matrix perturbation.
Approximate reductions, restricted likelihood families and exact algorithms
retaining the full state dimension remain open.

Lean elaboration, kernel checking, runtime axiom inventory, Comparator and
NanoDa have not run. Only the Challenge has deliberate target holes.
No Palomar submission or human specialist review has occurred.
