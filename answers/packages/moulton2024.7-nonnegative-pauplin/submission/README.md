# Palomar submission draft

Question: `moulton2024.7`; result status: **Claimed**.

The reproducible `source.tar.gz` contains the entire one-question directory, excluding caches, TeX intermediate files the archive itself and its external checksum file. Its top-level `SHA256SUMS` lists every source artifact. The project path inside the archive is `moulton2024.7-nonnegative-pauplin/lean`.

The independent `Pauplin.Challenge` and `Pauplin.Solution` modules carry 32 literally matched targets and 17 copied theorem-free definitions. `comparator.json` allows only `propext`, `Quot.sound` and `Classical.choice` and both its Lean and NanoDa kernels accept the solution. `scripts/Audit.lean` is an enforcing axiom-dependency audit.

Metadata uses the v0.4 formalization schema. Lean and Mathlib are pinned to `v4.37.0-rc1`. The library and Solution contain no intentional holes; Challenge holes are deliberate. The metadata's per-target status is `kernel-checked`. The 17 copied definitions are fixed context; the config correctly leaves the definition-synthesis target list empty.

The pinned build, all 32 original target audits, both Comparator kernels and the enforcing complete audit of 284 declarations pass. The independent exact rational suite and official v0.4 schema also pass. Specialist human review and external Palomar submission remain pending.

Reproduce the build and kernel checks from `lean/` with `lake build`, `lake env lean scripts/Audit.lean` and `lake env lake comparator --config=palomar/Pauplin/comparator.json`. Rebuild and verify the archive from the question root with `python3 checks/build_bundle.py` and `python3 checks/build_bundle.py --check`.
