# Verification record — 30 November 2026

## Executed

- `python3 checks/verify.py`: 90 seeded random matrices, 1,413 prefix interval cases, 3,827 full-word completion checks, 17,284 box-corner inequalities, exact sorted top-K, best-first streaming, and tuple-budget prefixes.
- Inputs include zero entries, multiple ghosts, epsilon thresholds `0`, `1/32`, `1/8`, `1/2`, all-identical branch profiles, tied rank values, and 9-branch grouped envelopes.
- Synthetic four-branch, 4-letter, full positive probability instance, `k=7`, 16,384 eligible words: top 12 required evaluating 22 terminal words (16,362 others not visited as terminal leaves). This does **not** assert a C++ runtime speedup.
- `python3 lean/scripts_sync.py --check`: independent Challenge signatures/definitions and Solution proof source synchronize with the canonical draft; 15 targets; no development admissions/custom axioms (static check only).
- LaTeX built into a four-page PDF, no overfull-box or unresolved-reference reports, pages rendered and visually inspected.
- Archive build checks every member's SHA-256 digest against its manifest; zip integrity checked.

## Not executed

Lean elaboration/compilation, kernel proof checking, runtime axiom audit, Comparator, NanoDa, source-level refinement proof of the Python algorithm, full logarithmic MI convexity in Lean, IPK integration, real-data runtime and placement-accuracy experiments, independent human review or author endorsement. These are not silently presented as done.

## Mathematical boundary

The proof of the entire algorithm appears in the paper. The Lean draft proves probability-product interval soundness and **conditional** certified pruning, with the MI envelope's analytic validity an explicit field required of the certificate. The exact vertex/grouped formula, log comparator, heap and tie-handling are not yet kernel-formalized. Research result Claimed; formal proof Partial.
