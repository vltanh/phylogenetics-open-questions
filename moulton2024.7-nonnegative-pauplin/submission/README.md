# Palomar submission draft

Question: `moulton2024.7`; result status: **Claimed**.

The reproducible `source.tar.gz` contains the entire one-question directory, excluding caches, TeX intermediate files the archive itself and its external checksum file. Its top-level `SHA256SUMS` lists every source artifact. The project path inside the archive is `moulton2024.7-nonnegative-pauplin/lean`.

The independent `Pauplin.Challenge` and `Pauplin.Solution` modules carry 32 literally matched targets and 17 copied theorem-free definitions. `comparator.json` allows only `propext`, `Quot.sound` and `Classical.choice` and requests NanoDa checking. `scripts/Audit.lean` is an enforcing axiom-dependency audit.

Metadata uses the v0.4 formalization schema. Lean and Mathlib are pinned to `v4.37.0-rc1`. The library and Solution contain no intentional holes; Challenge holes are deliberate. The metadata's per-target status is `draft-proof-uncompiled`.

**Unexecuted:** Lean elaboration, kernel checking, axiom-audit execution, Comparator, NanoDa and external Palomar submission. Source review and exact executable checks are complete. The archive is prepared for downstream validation, not certified as accepted.
