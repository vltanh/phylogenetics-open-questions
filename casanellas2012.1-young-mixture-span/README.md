# Phylogenetic mixture spans for Young subgroups

Question: **casanellas2012.1** — extend the equality between equivariant phylogenetic mixture spaces and fixed tensor spaces beyond the standard models.

For every finite nonempty state set partitioned into color blocks, every nonempty finite taxon set, and every characteristic-zero field, this draft proves

\[
\mathcal D_{\prod_a S_{B_a}}=L_{\prod_a S_{B_a}}.
\]

The result includes the four-state **3+1 action** (`S3` fixing one state) and **2+2 action** (independent swaps of the two pairs). It gives explicit proper tree realizations, a colored-partition decomposition algorithm, exact dimension, and a complete coordinate characterization. It extends the prior one-block Jukes–Cantor partition argument; that special case is not claimed as new.

## Stronger positive-parameter result

Every nonnegative stochastic equivariant model on a proper tree with `n` leaves and `e` edges is an exact signed combination of `e+2 ≤ 2n` strictly positive stochastic models on the **same labeled tree**. The construction smooths both the root and every edge toward uniform parameters and evaluates one polynomial at explicit interior nodes.

Consequently, strictly positive Young-equivariant models span the full real invariant space, and their **signed affine hull** equals its total-mass-one slice. This concerns linear and affine spans, following the original source’s mixture definition. It is not a convex-mixture statement.

## Deliverables

- `docs/paper.tex`, `docs/paper.pdf`: manuscript with complete proofs and source attribution.
- `lean/YoungMixtures/`: eight substantive modules, including the actual recursive Markov model, orbit classification, normalized tree construction, positive interpolation and affine theorem.
- `lean/palomar/YoungMixtures/`: independent Challenge, matching Solution, Comparator configuration and v0.4 metadata for 20 targets.
- `checks/verify.py`, `checks/results.json`: independent exact rational verification of graph-based hidden-state sums, orbit enumeration, triangular inversion and interpolation.
- `RESEARCH.md`: prior-work and duplicate audit, scope, and parked alternatives.
- `submission.zip`, `MANIFEST.sha256`, `submission.sha256`: deterministic submission archive and hashes.

The layout follows `fischer2025-perfect.3-fixing-taxon-extremum`.

## Verification status

**Complete source-reviewed proof drafts; uncompiled.** There are no project axioms, `sorry` or `admit` in the substantive sources or Solution. The 20 intentional `sorry` placeholders occur only in Challenge. No Lean elaboration, kernel verification, transitive axiom audit, Comparator run or NanoDa run has been performed. The draft is AI-assisted and has not had independent human review.

Exact rational checks passed for 24 cases: 407 actual boundary tree models; 46,680 spectrum coordinates; 46,680 inversion coordinates; 1,070 word orbits; 650 strictly positive parameter models; and 3,920 interpolation coordinates. The independent model matrix has the predicted rank in every case. These checks do not replace the general proofs.

## Reproduce the executed checks

From this directory:

```sh
python checks/verify.py
python lean/scripts/sync_palomar.py --check
python checks/static_check.py
python checks/package.py
```

The static check uses `PyYAML` and `jsonschema`. The mathematical check uses only the Python standard library. Regenerate the PDF with two passes of `pdflatex -output-directory=docs docs/paper.tex`; inspect the resulting pages before replacing the packaged PDF.

## Prepared Lean/Palomar workflow — not executed

The project pins Lean `v4.37.0-rc1` and Mathlib commit `31ce06eaadf4a200c0e1407c5f10953cf606b8f8` in the lockfile. Preserve that lockfile. In a future authorized compilation environment, obtain its pinned dependencies, run `lake build` from `lean/`, inspect `scripts/Audit.lean`, then run Comparator with `palomar/YoungMixtures/comparator.json` and NanoDa. No claim of a passing result is made in advance.

Challenge copies `Defs.lean` byte-for-byte under the original namespace and imports only Mathlib. Solution imports the substantive development. Compile the two modules in separate environments; **do not import Challenge and Solution together**. Both use generated identical signatures with explicit type and instance binders, preventing assumptions used only by a proof from silently disappearing from the Challenge statement.

The prepared Comparator permits only the usual foundational axioms `propext`, `Quot.sound`, and `Classical.choice`. This is a permitted-axiom configuration, not an executed transitive audit.

## Paper-to-proof map

| Claim | Main declarations |
|---|---|
| Colored patterns are exactly Young orbits | `pattern_eq_iff_young_orbit`, `invariant_iff_pattern_constant` |
| Explicit triangular inversion and orbit basis | `flag_atom_expansion`, `atom_from_flag`, `invariant_atom_expansion`, `atoms_linearIndependent` |
| Actual normalized proper-tree flag models | `flagModel_spectrum`, `flag_realized`, `flag_realized_nonnegative` |
| Algebraic equality, dimension, linear equations | `young_mixtureSpan_eq_fixedSpace`, `young_mixture_dimension`, `mixtureSpan_membership` |
| Missing four-state actions | `threeOne_mixtureSpan`, `twoTwo_mixtureSpan` |
| Uniform positivity and finite interpolation | `Model.smooth_positive`, `Model.positive_interpolation`, `positive_model_representation` |
| Proper-tree size bound | `Tree.proper_edge_bound`, `Model.positive_interpolation_size` |
| Literal normalization | `Tree.conditional_total`, `Tree.distribution_total` |
| Positive span and signed affine characterization | `young_positiveSpan_eq_fixedSpace`, `young_positive_dimension`, `young_positive_affine` |

All declarations are in namespace `YoungMixtures`. The formalization models the same finite trees and hidden-state sums as the paper; no assumption asserts the desired span or a substitute model-realization theorem.

Prepared 2026-11-29 with GPT-6 Astra Pro in OpenAI ChatGPT/Codex. A second agent independently reviewed the mathematics, source APIs and paper alignment.
