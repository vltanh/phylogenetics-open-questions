# Review record

Updated 2026-11-30.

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

The build passed under Lean `v4.37.0-rc1` at Mathlib commit `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. Runtime axiom audits covered 28 library theorems and all 15 Solution targets, using only `propext`, `Quot.sound`, and `Classical.choice`. Local Comparator accepted the 15 targets using the default Lean kernel with NanoDa disabled. The bundled configuration enables NanoDa.

## Remaining work

Algorithm 3 asks to repeat the update until the sequence of iterates converges. The published discussion leaves convergence unproved. This package establishes convergence to a wrong limit for the stated family. General convergence of the iterations, sufficient conditions for correct global projection, and a replacement algorithm with guarantees remain open. The present family establishes that the published local update and perimeter initialization alone cannot provide such a guarantee.
