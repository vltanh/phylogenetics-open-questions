# Verification record

Draft date: November 29, 2026. No Lean compilation was performed.

## Mathematical and code checks

The exact recognizer was tested against an independent enumerator of all switchings and all taxon circles. The independent enumerator does not call the four-token oracle to generate the expected quartet sets or the expected circle sets.

| Check | Recorded total |
|---|---:|
| Fixed-seed binary rooted networks | 336 |
| Quartet oracle answers compared with all switchings | 14,112 |
| Literal tree rotation cases compared with quartet XOR equations | 353,808 |
| Compatible orders checked in full set comparisons | 801 |
| Odd-parity obstruction certificates | 140 |
| Explicit non-outer-labeled planar family members | 48 |

The family range is 3 ≤ m ≤ 8 and 1 ≤ L ≤ 8. The checks validate binary degrees, graph counts, connectivity after deleting every core vertex, existence of a common circle, exact uniqueness, and the named circle. They do not establish the infinite family proof by enumeration; that proof is in Proposition 6.1.

The root agent independently reran `checks/verify.py` with the recorded seed and obtained the same totals. The quartet dynamic program was also separately compared with switching enumeration in an earlier development run (840 networks and 35,280 quartet tests); that exploratory run is not needed for the packaged check.

## Source-interface checks

```sh
python3 lean/scripts/generate_palomar.py --check
python3 checks/audit_sources.py
```

The audit verifies generated Challenge/Solution synchronization, 22 target headers, independent Challenge imports, absence of proof escapes in library/Solution sources, local import existence, Comparator target correspondence and official v0.4 metadata validation. The Challenge's 22 `sorry` holes are intentional; they are not in the proof library or Solution.

The allowed standard axioms in the Comparator are `propext`, `Quot.sound` and `Classical.choice`. These are a configured boundary, **not** the output of an executed axiom audit. `lean/scripts/Audit.lean` is prepared for an eventual compiled audit.

## PDF

The 9-page manuscript was compiled from LaTeX and all rendered pages were visually inspected. There were no LaTeX errors, unresolved references or overfull boxes, and no clipping, overlap or table overflow was observed. This is document compilation only; Lean is not invoked. Build intermediates are kept outside the question directory. `docs/paper.pdf` is the submission manuscript.

## What remains unverified

Lean elaboration and kernel checking, Comparator/NanoDa execution, Palomar submission and independent human review remain pending. The graph oracle and graph-to-tree/mixture bridges have complete handwritten arguments, executable finite checks and multi-agent source review; they are not encoded in the current Lean library. See `COVERAGE.md`.
