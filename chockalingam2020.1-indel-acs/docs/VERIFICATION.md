# Verification record

Date: November 29, 2026.

## Mathematical and source review

The developing agent, parent agent and an independent agent reviewed the literal edit model, transcript restrictions, attained extension maxima, two-sided budget decomposition, source-interval envelope, endpoint sweep and universal sharp example. The independent review specifically checked insertions at source cut positions, free target lengths, and the lower bound against arbitrary feasible interval families. No mathematical defect was found in that review.

All five numbered manuscript results map to 20 registered Lean targets. The synchronization script copies the actual definitions and theorem headers, and checks the independent Challenge and Solution against those copies. The Challenge imports only Mathlib and has 20 deliberate proof placeholders. The library and Solution have no proof admissions or new axioms. Source inspection is not elaboration or kernel verification.

The official v0.4 metadata schema validates. The final five-page PDF compiled without overfull boxes or unresolved references; all pages were rendered and visually inspected. The CLI was exercised on a pair containing an insertion.

## Executable evidence

`python3 checks/verify.py` compares the implementation against independent Wagner–Fischer edit-distance matrices and naive exact-match searches. The recorded successful run covers:

| Check | Count |
|---|---:|
| Pairs of binary strings of lengths 0 through 4 | 961 |
| Reachable diagonal-frontier states | 14,384 |
| Legal exact anchors, including empty anchors | 22,815 |
| Anchor/budget profile comparisons, budgets 0 through 3 | 91,260 |
| Individual source-profile entries | 317,080 |
| Default-heuristic profile comparisons | 3,844 |
| Tight families, budgets 0 through 12 | 13 |
| Longer asymmetric/empty-boundary cases | 5 |

The verifier also checks same-anchor mismatch dominance, the unrestricted edit optimum as an upper bound, exact equality at budget zero and the necessity of every interval in the tight construction. The frontier comparison covers every reachable diagonal, not only the final maximum.

`checks/benchmark_results.json` records six deterministic synthetic-indel cases with source lengths 256, 1,024 and 4,096 and budgets 2 and 5, using identical anchors for edit and mismatch extensions. The random seed is `20261130 + source_length`. The date-like seed is an arbitrary reproducibility constant. Reported times are one local run, not universal performance guarantees; longer edit scores are not evidence of improved tree accuracy.

## Formal scope

The theorem concerns the source-subinterval closure of a specified finite family of exact anchors. Subinterval restriction can discard the original anchor, and target substrings may be empty. The semantic extension reaches are finite maxima over literal edit witnesses; their attainment and domination properties are proved in the library.

The suffix-array construction, classical furthest-reaching recurrence and Python refinement are outside Lean scope. `frontier_state_count` proves the sum of possible diagonal-state counts, not the recurrence's correctness. The complexity discussion uses those classical algorithmic ingredients as credited background. No numbered paper theorem assumes an extension optimality oracle or a correct interval cover.

Lean compilation, kernel axiom auditing, Comparator and NanoDa were not run. Their exact commands are supplied in the README. Elaboration or tactic issues may remain. No human peer review, Palomar submission, acceptance or exhaustive novelty certification is claimed.
