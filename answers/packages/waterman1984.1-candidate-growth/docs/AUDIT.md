# Paper and literature audit

Reviewed 2026-12-01 against the literal `waterman1984.1` question and the manuscript.
All 22 original targets are complete. Definitions and independent target statements
retain the original PR #31 model and quantifiers.

| Paper claim | Formal proof and argument checked |
| --- | --- |
| Theorem 1: actual prefix optimum | `alignment_lower_bound` inducts over every actual block-gap trace; `identical_feasible` matches the common prefix and one remaining gap. |
| Theorem 2: horizontal minimum | `horizontal_minimum` treats both sides of the diagonal, bounds every origin and gives an attaining origin. |
| Theorem 3: historical membership and count | `new_candidate_iff`, `candidate_set_exact`, `candidate_count`; equality cases remain in the general characterization and strict unit-subadditivity excludes them in the exact range. |
| Theorem 4: strict admissions and domination | `strict_newborn`, `newer_dominates`; strict increase in the distance term plus monotonicity in the gap term. |
| Theorem 5: retrospective scan identity | `raw_scan_formula`, `raw_scan_cubic_bounds`; the same shifted double sum and square-sum induction as the paper, on rows and columns 1 through n. |
| Theorem 6: fixed unbounded strict witness | `example_gap_difference`, `example_gap_subadditive_defect`, `example_gap_curvature` establish the stated rational identities before the gap law, strictness, unbounded lower bound and exact counts. |
| Theorem 7: constant-pairing extension | `uniform_alignment_lower_bound` subtracts the paper's potential on every actual trace; `uniform_feasible` attains the bound; `uniform_horizontal_shift` transfers minima, sets and strict inequalities. |

No alternate proof route was introduced during this review. The source hypotheses
are explicit: the general formulas require a nondecreasing subadditive gap law;
the exact range uses strict unit-subadditivity; the explicit witness is fixed for
all lengths. Constant available pairing costs lie in [0,2] for the stated
homopolymer interpretation. Auxiliary algebraic targets may hold on a wider domain.

The scan count is retrospective enumeration of historical candidates. It is not a
complete implementation runtime, and the permanent-domination theorem shows why
this family is easy to prune. No algorithmic pruning, random-input expectation or
empirical-performance premise is needed to answer the literal historical question.

The fresh pinned build, all 22 target audits, all 182 project-declaration audits and
actual Lean/NanoDa Comparator replays pass. Only `propext`, `Classical.choice` and
`Quot.sound` occur. The exact-rational checker independently evaluates the original
DP before checking formulas: 1,524 identical-input/scoring cases and 66 constant
mismatching-homopolymer cases pass. These finite checks corroborate the model;
the unrestricted proofs are the Lean results.

## Literature and status

[Waterman (1984), p. 336](https://doi.org/10.1016/S0022-5193(84)80037-5)
asks about the historical set and then describes a separate suspension rule.
[Altschul (1987), Chapter III, pp. 44–45](https://hdl.handle.net/1721.1/102708)
already gives identical homopolymers and the two linear historical candidate
counts. We read pp. 43–46 and visually checked pp. 43–45. The construction and
pre-diagonal admissions match the original question and are verified here from
actual alignment costs. The thesis's monotonicity wording alone does not justify
its exact post-diagonal count for every affine equality case; the explicit strict
gap law here removes that degeneracy and suffices for the worst-case answer.
The thesis's average-case discussion is not used. Its suspended-case claim on
p. 46 is distinct and tentative. [Miller–Myers (1988), p. 98](https://doi.org/10.1016/S0092-8240(88)80016-8)
later reports empirical cubic behavior and gives improved algorithms.

The historical worst-case question is therefore **Solved / Literature**. Our
general characterization, fixed strict witness, exact scan identity and
constant-pairing extension are **Claimed**, with verified artifacts. We claim no
priority certification for those extensions. An average-case theorem would need
a specified input law; the separate suspension question has its own package.
PR #31 contains additional partial questions and remains open.
