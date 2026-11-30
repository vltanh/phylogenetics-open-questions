# Verification record

## Completed

- Original source read, including the exact filtering rule on PDF p.9 and the open calibration question on p.10.
- Literal four-state hidden-node summation independently reproduces the formulas for P, F, both false quartets, all twelve pendant candidates and their four minima.
- General proof reviewed, including the boundary `s=t/3`, tie convention, saturation necessity and rate-zero derivative necessity.
- Coordinating-agent symbolic reconstruction confirms every stated main polynomial identity.
- Exact Python checks: 36 literal site laws (including boundary kernels), 930 rational separation cases, 7 literal mixtures, 81 perturbation corners, and the unequal-pendant counterexample.
- 20 Challenge/Solution target headers synchronized exactly.
- No admissions or custom axioms in the proof library or Solution; deliberate Challenge holes are separate.
- Dependencies pinned; selected analytic APIs checked against the pinned Mathlib source.
- Official v0.4 metadata schema validation passed.

The coordinating agent rendered the complete five-page manuscript and visually inspected every page. No overflowing text or unresolved references remain. Archive hashes and the content manifest are supplied separately.

## Not performed

Lean elaboration/compilation, kernel checking, runtime axiom inspection, Comparator, NanoDa, external Palomar submission, original-author endorsement, and human expert review have not run. These are **reviewed uncompiled proof drafts**, not kernel-verified proofs.

Finite checks catch arithmetic/modeling errors but do not replace the general proofs. The package makes a partial claim for the source question, with exact scope in the manuscript and metadata.

## Independent package audit

`python checks/static_review.py` checks unique target inventories, library/Challenge/Solution statement equality, correct proof-wrapper references, the pure-definition import boundary, admission-free proof sources, dependency pins, metadata schema, local links, the manuscript PDF and included license. These source/package checks do not run Lean.
