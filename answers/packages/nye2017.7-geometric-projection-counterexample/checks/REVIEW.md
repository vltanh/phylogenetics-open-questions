# Review record

Updated December 1, 2026. Catalogue status: **Partial**; keep the original PR open.

## Source and novelty audit

The original source was read at the published DOI and in [arXiv:1609.03045](https://arxiv.org/pdf/1609.03045). Published Algorithm 3 uses step size `1/(i+2)`, constructs a candidate on the geodesic to each vertex, and chooses the nearest candidate to the target. The separate weight estimate does not affect selection. For three vertices it permits perimeter initializations. The source already suggests local minima after empirical failures, so the manuscript does not present possible local failure itself as a new observation.

The counterexample and exact error ratio were checked against the original update, including steps crossing the spine. The alternative point is explicitly a mean with weights `(0,1/2,1/2)`, not merely a point in a convex hull. A separate calculation characterizes every positive-radius mean on page zero and proves the exact global optimum.

Existing repository PRs were checked before choosing the question: signed means on stars and BHV flow bounds already had packages, so those directions were not duplicated. The new result concerns `nye2017.7`. Focused primary-source searches for the algorithm, convergence and counterexamples found no publication of this exact family; this is not an exhaustive priority determination.

## Mathematical review

The parent agent independently reviewed the construction and found the argument sound. It requested an explicit common-split convexity explanation for the BHV interpretation, which was added. The Lean theorems themselves use the explicit open-book metric coordinates; the graph/split and standard CAT(0) identifications are not silently assumed as theorem hypotheses.

All statements quantify over arbitrary real `R ≥ 2`. On the initial stem the two nonzero-vertex candidates have the same target-distance polynomial, and their parameter exceeds the zero-vertex candidate's parameter by exactly the step size. The polynomial has strictly positive derivative on nonnegative parameters. This establishes every selection, the exact recurrence, and the basin without numerical inference.

## Actual validation

`python checks/verify.py` passed:

- 3,645 exact-rational geodesic checks;
- 330 strict candidate-selection checks, including spine-crossing steps;
- 2,750 exact trajectory steps;
- 685 mean-locus/optimal-distance checks;
- 15 aligned Challenge/Solution/proof-library signatures;
- no proof holes or additional axiom declarations in the proof sources.

The updated paper was built from its TeX source, rendered to PNG pages, and visually inspected. All pages were legible, with intact formulas, citations and correspondence table.

The build passed under Lean `v4.37.0-rc1` at Mathlib commit `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. All 15 exact-target axiom checks pass. The added enforcing full audit traverses all 108 declarations from the legacy library/Solution modules, including private/generated helpers, and permits only `propext`, `Quot.sound` and `Classical.choice`. The unchanged bundled configuration now passes Comparator using both NanoDa and Lean default kernels. Actual evidence hashes are retained in `checks/kernel-verification.json`; all 30 original theorem/lemma headers, the mathematical definitions and Challenge/Solution types are preserved. The existing main proof sources are unchanged by this replay.

## Remaining work

Algorithm 3 asks to repeat the update until the sequence of iterates converges. The published discussion leaves convergence unproved. This package establishes convergence to a wrong limit for the stated family. General convergence of the iterations, sufficient conditions for correct global projection, and a replacement algorithm with guarantees remain open. The present family establishes that the published local update and perimeter initialization alone cannot provide such a guarantee.

## Literal catalogue coverage and literature

The published [primary article](https://doi.org/10.1093/biomet/asx047),
Algorithm 3 on p. 914, specifies the step size 1/(i+2), nearest-candidate
selection, and a loop ending when the iterate sequence converges. The
weight counter does not influence the chosen candidate. The subsequent
numerical stopping rule uses a finite window of small diameter; this
package studies the underlying infinite sequence. Discussion p. 921 asks
for convergence theory and properties in arbitrary geodesic metric spaces.
The original PDF was read directly, SHA-256:
`e20f5a036bdacf560b2134944cad12c3484ff755110cfedbac050ccb7fbc6411`.

The counterexample proves an explicit convergent sequence and unbounded
error relative to the precise nonnegative-weight Fréchet mean locus.
Consequently it answers one requested property negatively, while leaving
the literal general convergence task unanswered. A bad limit alone is
neither a divergent orbit nor a theorem proving convergence for arbitrary
runs. This is a source-scope reason for **Partial**, independent of the
formal coverage boundary. Keep the PR open and remove any complete-claim
label. The original article already reports empirical local failures;
that published observation is credited and is not a complete literature
answer to its own future convergence question.

Fresh focused searches for the named algorithm, convergence and later
counterexamples found the original article and related geometric work,
without locating a complete published convergence result or this exact
unbounded family. This is bounded screening, not proof of priority.
The question-path map identifies only PR 77 for this package. Raw and
canonical copies are provenance copies of the same contribution.

## Formal model boundary and package checks

The formal result uses a concrete three-page open book, squared distance,
its explicit geodesic formula, exact candidate selection and the actual
published step schedule. Zero-radius page representatives are at zero
distance, so convergence describes their geometric quotient. A bundled
metric/CAT(0) structure and the graph/split realization in five-leaf BHV
space are not constructed in Lean. The manuscript supplies the realization
using the common split and its three compatible resolutions, together
with cited common-split product geometry and convexity. Translating the
horizontal coordinates by H>0 places all input trees and their mean locus
in the nonnegative common-edge sector; the mean’s horizontal coordinate
lies in [0,R]. These stated paper/background bridges are not formal axioms
or hidden hypotheses of the coordinate results.

The exact rational checker again passes 3,645 geodesic checks, 330 strict
selection checks, 2,750 trajectory steps and 685 mean-locus checks, alongside
all 15 target-signature/shared-definition checks. Static checks validate
original source hashes, admission exclusion, exact pins and the official
v0.4 metadata schema. The standalone deterministic archive compares every
payload byte, SHA-256 and CRC. Packaging does not submit externally;
no registry acceptance or human peer review is represented.
