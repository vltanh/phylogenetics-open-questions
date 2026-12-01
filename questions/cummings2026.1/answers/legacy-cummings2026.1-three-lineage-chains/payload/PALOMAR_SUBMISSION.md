# Palomar submission draft

The locally checked package is prepared for external review.

- Repository: `https://github.com/vltanh/phylogenetics-open-questions`
- Question directory: `cummings2026.1-three-lineage-chains`
- Project path in a repository checkout: `drafts/cummings2026.1-three-lineage-chains/lean`
- Project path in the isolated package snapshot: `lean`
- Metadata: `lean/formalization.yaml`
- Challenge module: `TwoCycleChains.Challenge`
- Solution module: `TwoCycleChains.Solution`
- Comparator configuration: `lean/palomar/TwoCycleChains/comparator.json`
- Exact dependency pins: `lean/lean-toolchain`, `lean/lakefile.toml`

The Challenge imports only Mathlib and reproduces the source definitions. Every theorem signature matches the Solution literally. The intentional Challenge admissions are the only proof admissions; no extra axioms are introduced. The audit rejects nonstandard theorem dependencies.

The pinned build and local axiom audit passed for all 43 Solution targets. Comparator and NanoDa verification are pending. The `submission/` directory contains the refreshed source archive, checksums, and original revision details.
