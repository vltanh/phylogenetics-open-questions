# Verification record

Date: 29 November 2026. **Source-reviewed, uncompiled proof draft.**

## Mathematical and source review

The research agent checked all branches of moment realization and interval attainment. The coordinating agent independently reviewed the source question, novelty boundary, main sharp theorem, actual-law risk bridge, universal information argument, stability statement, and product model. Review identified and resolved the need for a third ray, the positive-variance origin case, explicit weight normalization, valid estimated score vectors, and varying page types in products.

The final construction preserves two-coordinate moment sparsity and proves a three-atom support-cardinality bound. Every numbered paper statement is linked in `STATEMENT_MAP.md`. Classical folded-coordinate formulas and BHV product geometry are attributed to their sources. The general finite-second-moment integration bridge is a documented formalization checkpoint, not a hidden assumption in the finite-law theorem.

Pinned Mathlib source was consulted for `lt_of_le_of_ne`, `sq_eq_zero_iff`, `Finset.one_lt_card`, `Finset.card_erase_of_mem`, `Finset.single_le_sum`, finite-sum distribution, `Fintype.sum_option`, and the measure-monotonicity proof route. These API inspections are source evidence only. An uncompiled draft may still contain elaboration or tactic failures.

## Exact independent checks

Run `python checks/verify.py`. The generated `checks/results.json` records:

| Check | Count |
| --- | ---: |
| Summary families | 91 |
| Attained points, including both endpoints | 364 |
| Direct finite-law certificates | 1,276 |
| Arbitrary-support bound cases | 24 |
| Two-page exact-pooling cases | 12 |
| Positive-variance origin boundary cases | 2 |
| Same-summary/log-covariance counterexample | 1 |
| Score-stability pairs | 36 |
| BHV split-system certificates | 6 |

Arithmetic is exact SymPy rational/algebraic arithmetic. The checker evaluates atom weights, squared distances, risks, reported means/variances, and pooled means independently of the interval routine. It checks the three-atom bound on every constructed extremizer. Split certificates use one, two, three, five, ten, and twenty independent triples plus an outgroup; choices within a triple conflict and choices in different triples remain compatible with the shared backbone. These checks are not a proof by enumeration.

`checks/pooling.py` implements the accumulation formula with O(studies + pages) real-arithmetic operations. SymPy supplies exact arithmetic for the examples; no bit-complexity guarantee or practical arbitrary-BHV geodesic routine is asserted.

## Formal package checks

Run `python lean/scripts/check_sources.py` to verify:

- Official `formalization.yaml` v0.4 schema validity.
- Exact canonical-definition copying and 27 exact theorem signatures.
- Full Solution source replay in an independent namespace.
- Challenge imports only Mathlib; Solution does not import Challenge or implementation modules.
- No proof holes, custom axioms, `unsafe`, or `native_decide` in implementation or Solution.
- Comparator target names match the exported signatures.

The source checker is deliberately static. **Lean compilation, kernel verification, the executable axiom audit, Comparator, and NanoDa have not run.** The configured permitted standard Lean axioms are `propext`, `Quot.sound`, and `Classical.choice`; no compiled dependency audit is claimed.

## Manuscript and archive

The LaTeX manuscript is built twice for references and visually reviewed as a seven-page PDF. Its displayed statements, support bound, scope paragraphs, and table correspond to the source draft. The final archive builder excludes compilation logs, caches, and generated temporary files. It creates a deterministic ZIP, checks every SHA-256 entry, and verifies byte identity between archived and current source files. Nothing has been submitted to Palomar.
