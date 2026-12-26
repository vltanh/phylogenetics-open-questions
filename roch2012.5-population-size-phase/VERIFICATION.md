# Verification record

## Mathematical review

The proof author and a separate parent agent reviewed the conditional genealogy law, its moment-generating function, the three finite certificates, the strict equality case, and the rational finite-length reversal witness. The parent agent independently checked the main inequalities and source-to-manuscript correspondence. No independent human review is claimed.

The numbered manuscript results correspond exactly to the 11 named theorem targets in the Challenge and Solution files; the correspondence appears in both the manuscript and README. The phase proofs use the actual scalar MGF and infimum, not hypotheses asserting an optimizer, asymptotic estimate, or desired ranking. The continuous-time MSC probability space, elementary integration, standard Cramér theorem, and software refinement remain explicit paper-level foundations.

## Checks performed

- Three symbolic identities: normalization at zero, the correct contrast mean, and recovery of Roch's equal-population formula.
- 84 exact-interval MGF/derivative pairs checked against 110-digit independent evaluations, including the removable point.
- 24 direct numerical integrations of the conditional genealogy law checked against the closed formula.
- 18 exact-rational minimum enclosures checked against an independent high-precision minimizer.
- 17 numerical phase-certificate settings and four exact rational boundary-polynomial inequalities.
- 11 exact rational or interval checks of the finite-length reversal witness.
- Static synchronization of all 11 Challenge/Solution theorem headers with their proof-library targets.
- Zero admissions or new axioms in the proof library and Solution; precisely 11 intentional Challenge holes.
- Official Palomar v0.4 JSON-schema validation of the YAML metadata.
- Six-page PDF built with two successful pdfLaTeX passes; no warnings, missing references, overflow, or clipping. All six rendered pages visually reviewed by the parent agent.
- Deterministic submission archive, source manifest, and archive digest generated and independently validated.

Numerical output is recorded in `checks/results.json`. Reproduction commands and dependency names are in README. The exact-rational evaluator reports insufficient precision instead of assigning an uncertified sign.

## Deliberately not claimed

The Lean files are complete **source-reviewed proof drafts**, not elaborated or kernel-verified proofs. No Lean compilation, runtime `#print axioms` result, Comparator run, NanoDa check, Palomar submission, or acceptance is claimed. The user requested no compilation. These are subsequent checking gates; the pinned project, metadata, Challenge/Solution split and audit commands are supplied for them.

Catalogue status is **Partial** because the larger-taxon extension remains open. The scoped three-taxon population-size theorem is **Claimed** pending external verification.
