# Quartet enumeration and single-four-set sensitivity

SIESTA records every optimal clade decomposition and counts the resulting trees. With all clades allowed, its construction applied to the ASTRAL quartet score gives all global maximum-consistency trees. On compatible inputs these are the trees that display the input set on its label union. An enumeration algorithm with polynomial delay through termination on compatible inputs would imply P = NP by the uniqueness result of Bonet, Linz and St. John, Corollary 6, p. 283. The [manuscript](docs/paper.pdf) gives the source references and the [TeX](docs/paper.tex) gives the proofs.

For each resolution of a queried four-set, the inside and outside recurrences compute the best quartet score and multiplicity among trees displaying the resolution. The conditional values give the new global optimum and multiplicity after any signed perturbation of the three weights on that four-set. This includes classes that contain no original global maximizer. The unrestricted preprocessing is exponential in the taxon count.

## Executable checks

Run `python3 checks/verify.py`. The checker generates unrooted binary trees independently by leaf insertion, tests quartet display by edge splits, and compares exact topology sets, scores, multiplicities and signed perturbations. Its profiles cover empty, compatible, tied and signed inputs on four to seven taxa. The subset dynamic program is in `checks/quartets.py`. Equivalent orderings of the two pairs or their labels denote the same quartet. Perturbations supplied under equivalent keys add together.

## Lean scope

| Declaration in `QuartetSensitivityChallenge` | Statement |
|---|---|
| `translated_optimum` | Adding a constant to all scores preserves the maximizing multiplicity and translates the optimum. |
| `optimum_of_three_translations` | Given a list permutation expressing the three classes and a constant shift on each class, combining the shifted class optima gives the new optimum and multiplicity. |
| `optimum_of_two_marks` | Given a list permutation expressing exactly two copies of every tree, taking the optimum over the marked list with doubled scores doubles the best score and its multiplicity. |

The list-permutation hypotheses express the partition and duplication used by Corollary 4 and Theorem 3. Canonical tree generation, exact enumeration, the geometric two-mark lemma, the inside and outside recurrences and the full perturbation formula are manuscript results. Their Lean statement targets are in `QuartetSensitivity.OpenGoals`. The time and space bounds are stated in the manuscript.

Run `lake build` and `lake env lean scripts/Audit.lean` inside `lean/` for the library and Solution. The separate Challenge declares the expected statements with placeholders. The standalone archive contains the pinned Lake project at its root, the paper, executable checks, Challenge, Solution and Comparator configuration. Run `sha256sum -c submission.sha256` to check its digest.
