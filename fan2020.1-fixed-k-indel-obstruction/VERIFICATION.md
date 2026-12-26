# Verification record

- Mathematical claim: complete draft argument for all fixed global word lengths under TKF91, including the near-critical stationary-root experiment in Fan–Legried–Roch (2020).
- Continuation milestone: complete all-size binomial bound and actual normalized finite/countable shifted-binomial mixture overlap. Exact paper correspondence: Lemma 3 and Appendix A.1–A.3.
- Formal scope: **89 standalone targets**, with the remaining TKF91 bridges listed in COVERAGE.md.
- Lean compilation, elaboration, kernel checking, actual axiom reporting, Comparator and NanoDa: **not run**.
- Admissions scan: none in library/Solution; 89 intentional Challenge holes.
- Original exact construction checks: PASS, `python checks/verify.py`.
- New exact recurrence/pushforward checks and separately labelled floating-point checks: PASS, `python checks/binomial_bridge.py`.
- Source correspondence: PASS, `python checks/check_sources.py`; statements and every copied definition match. Both independent Palomar files import only Mathlib. Comparator `definition_names` is empty because there are no definition holes.
- Pinned source review: Mathlib commit `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`; checked central-binomial recurrence, square-root/order APIs, nonnegative product API, finite support normalization, HasSum/summability, product summability and sum-interchange directions. The old finite product calls were updated to `Finset.prod_le_prod₀` at this pin.
- Independent reviews: coordinating agent checked the full central estimate; two other agents checked countable observation-law normalization and the pinned infinite-sum API directions.
- Metadata: official v0.4 schema validation, recorded by packaging.
- Manuscript: nine-page LaTeX PDF regenerated with no overfull, underfull, reference or hyperlink warnings. All-page contact sheet and full-size changed proof/appendix pages were visually reviewed with no clipping or layout defects.
- Publication novelty: targeted primary-source search only, not exhaustive certification.
- External submission: none.
