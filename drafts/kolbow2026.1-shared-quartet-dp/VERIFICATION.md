# Verification

**Status: Claimed mathematical algorithm.** The pinned Lean build, actual axiom audits and both independent Comparator kernels pass.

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

The pinned full build and actual axiom extraction pass for all 19 original targets. Comparator independently exports the Solution and accepts it with both Lean and NanoDa kernels. `lean/scripts/FullAudit.lean` checks all 286 declarations from the imported project and Solution, excluding the intentional Challenge, and finds only `propext`, `Quot.sound` and `Classical.choice`.

All 34 library theorem headers match the archived original PR. Definition bodies are identical after erasing four required `noncomputable` annotations. Proof repairs normalize `Fin` indices, use function extensionality and update the strong-induction case name. The original source checker incorrectly read a directly supplied proof term through the next theorem; it now extracts headers at `:=`. The independent `solved_stochastic` Challenge entry retains its own intended hole and contains no accidental duplicate `state_count`. No target was weakened. The Challenge intentionally contains 19 holes; the library and Solution contain no admissions or custom axioms.

The full genealogy, schedule and example checks were rerun. The official v0.4 metadata schema and corrected source checks pass. `checks/verification.json` records the executed checks. Specialist human review and external Palomar submission remain pending.

The refreshed six-page PDF was rebuilt, rendered and visually inspected page by page. Its TeX log contains no overfull boxes or undefined references. The archive builder checks every stored file byte and refreshes both source and delivery checksums; historical intake coordinates are kept separate from the repaired snapshot.
