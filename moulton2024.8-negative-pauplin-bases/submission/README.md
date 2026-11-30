# Palomar submission draft

Question: `moulton2024.8`; catalogue result status: **Partial**.

The archive `source.tar.gz` contains this one-question directory, the manuscript PDF and source, the pinned Lean project, matching independent Challenge/Solution, comparator configuration, v0.4 metadata, exact-rational checks, selection audit and reproducible packaging script. Its internal `SHA256SUMS` lists every source file. `source.tar.gz.sha256` checks the archive itself.

Project path: `moulton2024.8-negative-pauplin-bases/lean`. Challenge module: `NegativePauplin.Challenge`. Solution module: `NegativePauplin.Solution`. Comparator configuration: `palomar/NegativePauplin/comparator.json`. The 53 targets cover every numbered mathematical result plus the literal matrix, unordered-pair, distinct-split and source coefficient bridges, including the complete singleton-and-pair positivity criterion. The Challenge includes a verbatim theorem-free copy of canonical definitions; it imports no solution module.

Lean and Mathlib are pinned to `v4.37.0-rc1` with immutable package revisions in `lake-manifest.json`. Comparator permits only the standard axioms `propext`, `Quot.sound`, `Classical.choice` and requests NanoDa. `scripts/Audit.lean` enforces that restriction on the full library and Solution. The Challenge deliberately contains proof holes; canonical proofs and Solution contain none.

**Verification boundary:** exact-rational computations, metadata-schema validation, literal signature/definition-copy checks, archive checks and mathematical source review are complete. Lean elaboration, kernel checking, axiom audit execution, Comparator, NanoDa and external Palomar submission have not run. The package is ready for downstream validation; acceptance is not claimed.

From the question directory, run `python3 submission/build.py` to regenerate the archive and `python3 submission/build.py --check` to verify byte-for-byte reproducibility. Regeneration includes changes to all tracked-format source artifacts but excludes caches, TeX intermediates, generated checksums and the archive itself.
