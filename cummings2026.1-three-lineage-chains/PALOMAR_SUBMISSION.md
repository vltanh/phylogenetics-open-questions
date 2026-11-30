# Palomar submission draft

Status: **Prepared, not submitted.** Lean source is reviewed and uncompiled.

- Repository: `https://github.com/vltanh/phylogenetics-open-questions`
- Question directory: `cummings2026.1-three-lineage-chains`
- Project path in a repository checkout: `cummings2026.1-three-lineage-chains/lean`
- Project path in the isolated package snapshot: `lean`
- Metadata: `lean/formalization.yaml`
- Challenge module: `TwoCycleChains.Challenge`
- Solution module: `TwoCycleChains.Solution`
- Comparator configuration: `lean/palomar/TwoCycleChains/comparator.json`
- Exact dependency pins: `lean/lean-toolchain`, `lean/lakefile.toml`

The Challenge imports only Mathlib and reproduces the source definitions. Every theorem signature matches the Solution literally. The intentional Challenge admissions are the only proof admissions; no extra axioms are introduced. The prospective audit rejects nonstandard theorem dependencies.

Before an external submission, run the compilation and executable axiom audit on the pinned environment. Palomar’s protected workflow performs Comparator and NanoDa verification. None of those gates is reported as completed here. The review PR includes a `submission/` delivery wrapper with the immutable isolated source revision, archive, and SHA-256 manifests. The wrapper is excluded from the sealed source snapshot.
