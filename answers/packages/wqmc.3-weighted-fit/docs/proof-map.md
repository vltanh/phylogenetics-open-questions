# Exact paper–Lean correspondence

All names below have prefix `WeightedFit.` in the library. The public Palomar targets have prefix `WeightedFitChallenge.`. The pinned build and local axiom checks pass for all fifteen formal targets.

| Paper statement | Lean counterpart | Same argument and domain |
|---|---|---|
| Avni–Cohen–Snir, Eq. (1) on additive quartets | `avni_weight_of_additive` (`Basic.lean`) | The two largest four-point sums coincide and the exponential is one |
| Lemma 1: perfect fit iff identical positive weighted profiles | `weightedFit_one_iff` (`Score.lean`) | Finite nonempty support, positive weights, sum of nonnegative score defects |
| Theorem 1: maximal positive interval | `fibre_positive_iff` (`Fibre.lean`) | All nine affine edge coordinates, both directions |
| Theorem 1: complete constant profile | `fibre_profile` | All fifteen actual quartets; no sampled-q hypothesis |
| Theorem 1: nonproportionality | `fibre_homothetic_iff` | Constant edge x fixes the scale; edge y fixes the parameter |
| Theorem 1: fit one on the whole positive family | `fibre_fit_one` | The actual score formula and a positive denominator |
| Lemma 2: unequal-cherry caterpillar rigidity | `cat_rigid_unequal`, `cat_rigid_left_unequal` | Normalize the cherry difference, then the same eight quartet equations and reversal |
| Lemma 2: unequal-cherry balanced rigidity | `bal_rigid_unequal`, `balSwapA_same`, `balSwapB_same` | Same difference normalization, displayed equations, and explicit cherry permutations |
| Lemma 3: matched six-caterpillar rigidity | `cat_rigid_matched` (`Matched.lean`) | Transfers all four relations to the candidate; normalizes x; uses the same three reduced equations and final quartet |
| Theorem 2: all positive balanced-six profiles | `balanced_weights_iff` (`Main.lean`) | The unequal case and `balanced_reduced_kernel`: positive odd-cycle coefficients in the equal-cherry case |
| Theorem 2: actual score characterization | `balanced_fit_one_iff` | Weight rigidity plus Lemma 1 |
| Theorem 3: all positive seven-caterpillar profiles | `seven_weights_iff` (`Main.lean`) | All 35 quartet tables, three exact deletion maps, exhaustive `seven_chart_choice`, three explicit suppressed-edge inversions |
| Theorem 3: actual score characterization | `seven_fit_one_iff` | Weight rigidity plus Lemma 1 |
| Proposition 1: internal-edge attachment recovery | `internal_attachment_recover` (`Attachment.lean`) | Takes raw normalized weight equalities, all positive length parameters, and the fixed old edge sum; derives the displayed difference system and uniqueness |
| Proposition 1: pendant-edge attachment recovery | `pendant_attachment_recover` | Takes raw normalized weight equality, two fixed sums, and nonzero denominators; derives the same two difference equations |

## Definitions are literal

`Six = Fin 9 → ℝ` encodes the nine edges of each specified six-leaf topology; `Seven = Fin 11 → ℝ` encodes the eleven edges of the specified seven-caterpillar. These are complete coordinates for the literal graph models described in Section 2, not an abstract supplied-chart representation.

`catI`, `catP`, `balI`, `balP`, `catSevenI`, and `catSevenP` enumerate the actual quartet internal lengths and pendant sums. `checks/verify.py` independently derives all 130 table rows from ordinary graph edge cuts. `checks/verify_geometry.py` independently derives the seven-leaf lengths from graph distances and checks all 90 deletion equalities and their support maps. The theorem proofs then use those same tables directly.

The standard equivalence between these coordinates and every labeled tree of the specified shape is definitional in the manuscript. A theorem about arbitrary `SimpleGraph` trees, all graph isomorphisms, or arbitrary taxon counts is not claimed.

## Submission boundary

The independent Challenge imports only Mathlib and copies every definition needed by its fifteen target statements. The Solution imports `WeightedFit.Main` and never imports the Challenge. `sync_challenge_defs.py --check` checks exact generated definitions and statement headers. The project axiom audit checks the library and Solution declarations.

The Section 7 reconstruction paragraph is an interpretation of the proved homogeneous equations. There is no numbered complexity theorem, performance guarantee for noisy input, or independently verified reconstruction implementation.
