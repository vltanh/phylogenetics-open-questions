# Verification record

## Completed

- Original source read, including the exact filtering rule on PDF p.9 and the open calibration question on p.10.
- Literal four-state hidden-node summation independently reproduces the formulas for P, F, both false quartets, all twelve pendant candidates and their four minima.
- General proof reviewed, including the boundary `s=t/3`, tie convention, saturation necessity and rate-zero derivative necessity.
- Coordinating-agent symbolic reconstruction confirms every stated main polynomial identity.
- Exact Python checks: 36 literal site laws (including boundary kernels), 930 rational separation cases, 7 literal mixtures, 81 perturbation corners, and the unequal-pendant counterexample.
- 36 Challenge/Solution target headers synchronized exactly, including the extension below.
- No admissions or custom axioms in the proof library or Solution; deliberate Challenge holes are separate.
- Dependencies pinned; selected analytic APIs checked against the pinned Mathlib source.
- Official v0.4 metadata schema validation passed.

The coordinating agent rendered the complete eight-page manuscript and visually inspected every page. No overflowing text or unresolved references remain. Archive hashes and the content manifest are supplied separately.

## Not performed

Lean elaboration/compilation, kernel checking, runtime axiom inspection, Comparator, NanoDa, external Palomar submission, original-author endorsement, and human expert review have not run. These are **reviewed uncompiled proof drafts**, not kernel-verified proofs.

Finite checks catch arithmetic/modeling errors but do not replace the general proofs. The package makes a partial claim for the source question, with exact scope in the manuscript and metadata.

## Independent package audit

`python checks/static_review.py` checks unique target inventories, library/Challenge/Solution statement equality, correct proof-wrapper references, the pure-definition import boundary, admission-free proof sources, dependency pins, metadata schema, local links, the manuscript PDF and included license. These source/package checks do not run Lean.

## Paired-cherry extension — 29 November 2026

Overall question status remains **Partial**. The closed subclass is every positive-length JC quartet with pendant lengths `(a,a,b,b)`, with no bound on the ratio `a/b`.

- Literal JC checks:16 laws, including cross-candidate minima, same-cherry minima, and exact ties; all twelve candidate formulas and four minima match the direct site-law computation.
- Exact finite mixtures:3 cases, including 2 where the actual post-mixture normalizer differs from the weighted mean of component normalizers.
- Exact separation grid:100 rational points.
- Integer certificate:299 positive coefficients, degree 26, with strict term 48v^25(1−u); the generator reproduces the entire proof source.
- The analytic classification uses saturation, exact derivatives and a right-slope limit for candidate minima.
- Palomar targets expanded to 36, covering all 9 numbered manuscript statements. Source synchronization and independent static/schema checks are rerun for this extension.

The coordinating agent reviewed the literal candidate formulas, both algebraic comparison identities, the positive coefficient certificate, the minimum right-slope limit, and the post-mixture minimum bounds. The analytic APIs and recursive polynomial normalization were inspected against the pinned Mathlib source. The refreshed PDF contains this extension. The extension remains uncompiled and has no kernel or external verification.
