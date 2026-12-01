# Verification record

The recorded checks were completed on 29 November 2026 (America/Chicago).

- `results.json` records exact-rational sparse/dense differential checks,
  independent brute-force optimality checks, generated HMM-ensemble cases,
  finite binary64 replays, and a sparse single-chain operation count.
- `selector_results.txt` records a separately implemented selector audit against
  literal dense traceback for every prefix of 20,493 small matrices.
- `package_results.json` records byte-identical shared definitions, identical
  statements for all 12 Challenge/Solution/library targets, absence of proof
  admissions in the proof library and Solution, pinned dependencies, and v0.4
  metadata-schema validation. The Challenge has its 12 intentional target holes.
- The parent independently checked the source scoring factors, exact tie rule,
  proof scope, and proposed integration interface. A separate cross-question
  agent read all four Lean modules and the Python/Rust source, finding a
  noncomputability declaration issue that was corrected in both definition
  copies. Neither review is a Lean elaboration or kernel check.
- The six-page paper PDF was rendered and all six pages inspected. No clipped
  content, broken equations, missing references, or TeX overfull/underfull
  warnings remained.

Lean, Comparator, NanoDa, and Rust compilation were not run. No Palomar
submission or full WITCH-NG pipeline benchmark was performed. The recorded
binary64 agreement is finite evidence, not a floating-point equivalence theorem.
