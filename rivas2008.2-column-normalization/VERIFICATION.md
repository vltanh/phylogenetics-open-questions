# Verification record

Recorded 29 November 2026, user-local date.

## Executed

- Read the original paper's equations (12), (25)–(29), discussion and Appendices 1–3; audited later primary criticism and related work.
- Independent mathematical review of the true erasure fibre, geometric sums, pure-insertion branching defect, and exact one-homology event.
- Source/API review against Mathlib commit `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. Relevant APIs include `List.equivSigmaTuple`, `List.filterMap_eq_cons_iff`, `List.reduceOption_eq_nil_iff`, `List.eq_replicate_of_mem`, `Fintype.sum_pow`, `Fintype.sum_prod_type`, `Function.Bijective.sum_comp`, `HasSum.sigma_of_hasSum`, `summable_sigma_of_nonneg`, `summable_prod_of_nonneg`, and the geometric-series theorems.
- Exact independent Python enumerations reported in `checks/results.json`: 23,065 histories, 3,414 erasure fibres, 7,401 tree parameter cases, 184 actual column models and 17,692 column patterns.
- Explicit arbitrary-alphabet mask marginalization and every-length pushforward: 34,192 labelled history words across four models; all exact checks passed.
- Challenge/Solution regeneration and exact signature/definition comparison. No definition holes; only the intended Challenge theorem holes.
- v0.4 metadata schema validation and deterministic archive integrity checks.
- PDF generation and visual layout review.

An independent review corrected an initial numerical factor-of-two error before packaging. The final exact event probabilities are `4/49` and `1/14`; the six-history mass is `83/1024`. The checker derives them from the generative coin law. The structural formulas and proofs were unchanged.

The coordinating agent and an independent indel-model agent reviewed the full mathematics and source. The latter checked the concrete tree recursion against the original equations (20)–(29), the actual erasure fibre and infinite-sum APIs, and the final `LetterMarginal` bridge. No further concrete source defect was found. These are source reviews, not compiler results.

## Not executed

- No Lean compilation or elaboration.
- No Lean kernel or NanoDa verification.
- No compiled axiom report.
- No official Comparator run.
- No external Palomar submission or original-author contact.

The proof source contains no custom axioms, `sorry`, `admit`, `unsafe`, or `native_decide` outside the intentional Challenge holes. This is a source assertion, not a compiled axiom audit. `lean/scripts/Audit.lean` is prepared for later use.

## Reproduction

From the question directory, run `python3 checks/verify.py`, `python3 lean/scripts/package_sources.py`, `python3 checks/check_sources.py`, then `python3 checks/package.py`. These commands never invoke Lean. The latter uses the exact versions in `checks/requirements.txt`.

To rebuild the PDF, run `pdflatex -interaction=nonstopmode -halt-on-error paper.tex` twice from `docs/`, directing temporary output to a task-specific temporary directory if desired. Lean and Comparator checks are future gates, and no unverified Comparator command is prescribed.
