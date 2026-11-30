# Verification

**Status: Claimed draft mathematical algorithm; Lean source-reviewed, uncompiled.**

## Mathematical review

The coordinating agent independently checked first-merger absorption, exchangeability of three co-located singleton lineages, the maximal-vertex schedule, paired reticulation routes and table sharing. Incomparable earlier coalescences use complementary pairs and give the same unrooted quartet. All lineages capable of reaching a vertex arrive before it is processed. No past reticulation-choice vector is needed in the joint state.

## Executed checks

`python3 checks/verify.py` passes:

- 20 exact Kingman edge laws through four incoming lineages.
- 411 exact comparisons with a complete rooted-genealogy oracle, including ordinary and correlated inheritance, boundary probabilities, repeated initial locations, 2-cycles and a valid binary level-2 network.
- 336 canonical versus labelled cache comparisons.
- Five standard species-tree quartet formulas.
- An eight-taxon sharing example: 70 queries, 226 shared states and 220 continuation terms, versus 626 separately memoized states.

The independent oracle retains all coalescent histories, evaluates the exact edge transition law, and routes merged gene lineages jointly. It does not use early absorption or triple-state uniformity.

`python3 checks/schedule_audit.py` checks five quartets of a binary level-2 network with an outgroup over 228 different valid topological schedules: 1,140 exact agreements. One non-symmetric vector is `(373/1225, 39/245, 657/1225)`.

`python3 lean/scripts/check_sources.py` checks canonical definitions, literal target headers, 19 targets, module headers, dependency pin and static absence of admissions/custom axioms in the library and Solution.

The PDF is built with LaTeX and all six pages are rendered for visual inspection. Final artifact/archive integrity checks are recorded by the coordinating packaging step.

## Formal scope

The Lean source contains concrete graph-indexed transitions, not an assumed successful solver. It proves local stochasticity, location descent/closure, finite-depth stabilization, unique recurrence solution, V⁴ state count and 4V⁴ continuation work. It includes finite first-pair persistence and complementary-pair identities.

The standard NMSC process interpretation, exchangeability of future stochastic operations, graph-root suppression, incomparable-population commutation and array/memoization cost interpretation are paper arguments. The Python program is not extracted or refinement-verified. The paper identifies this boundary explicitly.

**Not executed:** Lean elaboration/compilation, kernel replay, runtime axiom inspection, Comparator, NanoDa, Palomar submission. A static source audit cannot certify that the Lean code elaborates. The Challenge intentionally contains 19 `sorry` declarations; the library and Solution contain none.
