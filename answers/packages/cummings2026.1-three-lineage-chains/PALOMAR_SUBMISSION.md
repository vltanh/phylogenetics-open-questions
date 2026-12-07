# Palomar package coordinates

- Repository: `https://github.com/vltanh/phylogenetics-open-questions`
- Question directory: `cummings2026.1-three-lineage-chains`
- Project path in a repository checkout: `answers/packages/cummings2026.1-three-lineage-chains/lean`
- Project path in the isolated package snapshot: `lean`
- Metadata: `lean/formalization.yaml`
- Challenge module: `TwoCycleChains.Challenge`
- Solution module: `TwoCycleChains.Solution`
- Comparator configuration: `lean/palomar/TwoCycleChains/comparator.json`
- Exact dependency pins: `lean/lean-toolchain`, `lean/lakefile.toml`

The Challenge imports only Mathlib and reproduces the source definitions. Every theorem signature matches the Solution literally. The intentional Challenge admissions are the only proof admissions; no extra axioms are introduced. The audit rejects nonstandard theorem dependencies.

The [verification record](VERIFICATION.md) states the checked scope. The [`submission/` directory](submission/) contains the source archive, checksums, and provenance.
