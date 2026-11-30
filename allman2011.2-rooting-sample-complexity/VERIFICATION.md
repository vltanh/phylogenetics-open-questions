# Verification record

## Status

The paper and Lean files are source-reviewed research drafts. No Lean executable, kernel, axiom audit, Comparator or NanoDa was run. No external Palomar submission was made. This distinction is also stated in the paper, README and registry metadata.

Proof sources contain no `sorry`, `admit`, custom `axiom`, or `native_decide` outside the independent Challenge's 23 intentional statement holes. Source absence of admissions does not establish that Lean elaborates the draft.

## Mathematical and source review

The writing agent checked the full fifteen-cell indexing, the involution exchanging species `d,e`, normalization and cell positivity, the uniform signal constants, the randomized-testing proof on complete samples, the minimax symmetry argument, and the branch/logarithm conversions. A separate parent agent independently reviewed the mathematical argument and core Lean source. It checked the relevant Mathlib Cauchy–Schwarz and square-root API signatures and identified a repeated-rewrite issue in `exact_affinity`; the proof now uses `simp only` to remove every common-cell square-root product. The likelihood tie branch was also made explicit. Both positive-branch bounds and the elementary logarithmic threshold proofs are included.

The independent Challenge imports only Mathlib and repeats the definitions from `Defs.lean`. The Solution imports the substantive development and restates each target's exact type. `sync_interfaces.py --check` compares these texts to the canonical sources and checks all 23 targets. Comparator, when eventually run, is the stronger statement/dependency verification.

The source-level proof boundary matches the paper: the categorical law is formalized and analyzed; ADR's general correspondence between that law and the continuous-time multispecies coalescent is a cited external mathematical input. No opaque axiom for that correspondence is added to Lean.

## Independent executable verification

`python3 checks/verify.py` completed successfully. Its output is recorded in `checks/results.json`.

| Check | Extent | Method |
| --- | ---: | --- |
| Coalescent law and exchanged rooting | 54 models | Enumerate Kingman pair-merging histories using exact rational pure-death transition probabilities at 27 positive transformed branch triples, for both candidates. Compare all fifteen cells with the displayed formula. |
| Cell and signal inequalities | 64 parameter triples | Exact rational checks over a grid including `1/100`, `1/3`, `9/10`, `1` in each of `X,Y,r`. |
| Complete ordered observations | 3,616 samples | Enumerate every sample of lengths zero to three at the stated positive test point. Compare the full likelihood, two-count likelihood, Bayes risk, both conditional errors and dynamic-program risk. |
| Affinity and finite-sample bounds | All check points and specified sample sizes | 80-digit Decimal square roots; compare exact affinity identity, uniform constants and risk bounds. This numerical check supplements the symbolic proof draft. |
| Paper's sample-bound table | Four branch lengths | Recompute necessary and sufficient integer certificates from exact-law affinity at high precision. |

The coalescent enumerator was written independently of the displayed law and does not call the author's QR-STAR implementation. The numerical checks are finite evidence; they are not universal proofs of the theorem or the MSC law.

## Document and package verification

The six-page PDF was built from the supplied LaTeX source and every page was rendered and visually inspected. Equations, tables, theorem correspondence and references were legible with no clipping or overflow.

The metadata uses the official `formalization.yaml` v0.4 schema. `checks/package.py` verifies target alignment, generates a deterministic archive, checks archive contents against every SHA-256 entry, and checks the archive checksum. The official JSON-schema validation is a separate metadata check. None of these steps invokes Lean.

## Remaining verification steps

Compile the pinned Lean project, run `scripts/Audit.lean`, run Comparator with NanoDa and only the standard permitted axioms, resolve any elaboration or API issues, and obtain a human mathematical and novelty review. The prepared commands are in the README. The archive is ready to hand to that workflow; it is not a registry-verified result.
