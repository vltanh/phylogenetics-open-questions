# Observed verification

The pinned Lean build passed. All 22 Solution targets passed the axiom audit. The notes below describe the checks at initial draft preparation.
Checked on November 29, 2026 (America/Chicago). These are the checks actually
performed during draft preparation, rather than downstream acceptance claims.

| Check | Observed result |
| --- | --- |
| `python checks/verify.py` | Pass: 21,817 exhaustive word/k cases; 200 seeded record-pair cases; record merging; wrapped FASTA/FASTQ; non-ACGT resets; four malformed-input rejections; k=101; five memory/SQLite comparisons including k=10000; strand counterexample. |
| `python lean/scripts/check_sources.py` | Pass: 22 independent Challenge target signatures match the library and Solution; Challenge definitions match exactly; Solution replays the library proofs exactly; no proof-development holes or added axioms in the library/Solution. |
| Official `formalization.yaml` v0.4 JSON Schema | Pass using Python `jsonschema.validate` and the included schema snapshot. |
| Example CLI with `--disk`, k=3 | Exact Jaccards AC=2/5, AG=5/8, AT=3/5, CG=1/3. |
| Paper typesetting and rendering | PDF built successfully; all five pages rendered and visually inspected. No overfull boxes or unresolved references in the final LaTeX log. |

The independent oracle uses literal strings and replacements; it does not
reuse the radix update implementation. The k=10000 check exercises the
hexadecimal disk serialization beyond Python's default decimal-conversion
limit. These finite checks support the implementation and do not replace
the mathematical argument for arbitrary inputs.

The proof draft was reviewed against the pinned Mathlib source, including
the finite-image cardinality/intersection, list-map injectivity and finite
function cardinality APIs. The root agent independently reviewed the proof
source and the executable. This is AI-agent review, not human peer review.

**Not run:** Lean elaboration or kernel verification, runtime axiom
inspection, Comparator, NanoDa, upstream NSB installation, biological
evaluation, and timing/memory benchmarking. The Challenge intentionally
contains proof placeholders; the Solution and library do not. Actual
axiom dependencies remain to be inspected using `lean/scripts/Audit.lean`.
