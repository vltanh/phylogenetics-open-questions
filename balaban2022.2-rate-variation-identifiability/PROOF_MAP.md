# Exact paper–Lean correspondence

All canonical declarations live in `RateVariation`. Independent posed declarations and Solution wrappers live in `RateVariationChallenge`; the Comparator checks all 43 names below.

The model definitions are copied literally into a Challenge importing only Mathlib. The Solution imports `RateVariation.Main` and explicitly applies each canonical theorem with all of its arguments. Run `python3 lean/scripts/sync_targets.py` to check definitions, signatures, wrappers and the absence of development proof placeholders. This is a source check, not elaboration or kernel verification.

| Numbered paper claim | Canonical Lean targets |
| --- | --- |
| Proposition 1 | `recover_summarize`, `summarize_recover`, `joint_symmetric`, `joint_row_sums` |
| Lemma 2 | `tk4_block_trace`, `tk4_block_difference`, `tk4_mean_distance`, `tk4_stationary_mean`, `inverseOdd_difference`, `inverseOdd_trace` |
| Theorem 3 | `gammaInverse_forward`, `gammaForward_inverse`, `gammaForward_bounds`, `gammaForward_strictAnti`, `gammaInverse_eq_decay`, `decay_forward`, `known_shape_distance`, `forward_inverse_exponential` |
| Lemma 4 | `entropySecant_equal_center`, `entropySecant_one_mono`, `entropySecant_strict` |
| Lemma 5 | `exp_sub_one_pos`, `expRatio_hasDerivAt`, `expRatio_derivative_neg`, `expRatio_strictAntiOn`, `admissible_iff_ratio_sum`, `admissible_downward` |
| Theorem 6 | `complementaryRate_nonneg_iff`, `shapeRatio_hasDerivAt`, `shapeRatio_derivative_pos`, `shapeRatio_strict`, `fitsShape_unique`, `spectral_fits`, `spectral_log_domain`, `finite_shape_unique`, `spectral_shape_unique` |
| Proposition 7 | `jc_joint_reconstruction`, `jc_summary`, `jc_same_observation`, `balanced_exact_witness` |
| Proposition 8 | `boundary_same_observation`, `boundary_fits_all`, `boundary_distance_witness` |

## Scope and hypotheses

- Proposition 1 is exact population linear algebra. Nonnegative reconstructed probabilities are checked separately by the implementation.
- Lemma 2 formalizes the stated entries, interpolation and weighted-rate identities. The orthogonal CTMC basis change and spectral theorem are background, not a new formalized matrix-library result.
- Theorem 3 formalizes the exponential/logarithmic Gamma observation functions and their inverse, rather than deriving the Gamma-density Laplace integral. Known-law correction is credited to prior literature.
- Theorem 6 assumes explicit positive decays, their ordering and the common-rate algebraic constraint in `SpectralTK4.valid`. This is a necessary superset of the physical TK4 domain, not an assumed monotonicity or identifiability predicate. Strict monotonicity is proved by the secant and connected-domain lemmas. Unknown-shape uniqueness uses `2*omega-1 != 0` and does not assume the even eigenvalue is distinct from both odd eigenvalues.
- Proposition 7 formalizes the JC joint matrix and all four summaries, the complete Gamma family observation identity, and the unequal-distance rational witness.
- Proposition 8 formalizes the reducible family's single nonzero decay, mean distance, universal scalar fitting equation and unequal-distance witness. The surrounding physical two-state interpretation is declared background and is not promoted to a full CTMC refinement theorem.
- Python floating-point arithmetic, parsing, bisection, residual thresholds, the 4×4 numerical oracle, finite-genome sampling and upstream NSB Jaccard corrections are outside the Lean boundary.

The paper contains eight numbered mathematical results. Every numbered result is covered by the listed statements; auxiliary derivative lemmas strengthen their mechanized proof. No statement substitutes a hypothesis asserting the desired monotonicity, uniqueness, correctness or positivity conclusion.

## Review status

The mathematical arguments and pinned Mathlib API names were reviewed by the research agent, root reviewer and an independent research agent. The exact development is **uncompiled**. The source checker reports no `sorry`, `admit`, custom `axiom`, unsafe escape or native decision shortcut in the proof development. Intentional Challenge placeholders are excluded from that count. No runtime axiom dependencies have been inspected; the Comparator's permitted list is a policy, not an observed audit result.
