# Palomar submission package

The directory follows `fischer2025-perfect.3-fixing-taxon-extremum`: manuscript in `docs/`, pinned Lean project in `lean/`, and standalone targets in `lean/palomar/FastMulRFS/`.

- Project path: `fastmulrfs.1-adversarial-margin/lean`.
- Challenge module: `FastMulRFS.Challenge`.
- Solution module: `FastMulRFS.Solution`.
- Configuration: `palomar/FastMulRFS/comparator.json`.
- Registry metadata: `palomar/FastMulRFS/formalization.yaml` (official v0.4 schema validated).
- Targets: 82, listed in `checks/targets.json`.
- Pinned Lean/Mathlib: `v4.37.0-rc1`, exact dependency commits in `lake-manifest.json`.
- Permitted axioms: the standard `propext`, `Quot.sound`, and `Classical.choice`; no custom axiom is introduced.
- NanoDa: enabled in the normal Comparator configuration.

`submission.zip` is a deterministic archive containing the complete project, manuscript, metadata, audits and checks, with `SHA256SUMS` inside. `submission.zip.sha256` records its digest. Run `python3 checks/package.py` after any source modification to regenerate both.

The rate targets credit classical birth–death endpoint identities and independent branching, then prove the finite-tree recursion, compression bridge, probability bounds and ascertainment transfer. The continuous-time process itself is not reconstructed in Lean.

The counterexample targets likewise expose the exact classical pushforward identities in `SingletonYHKContract`, then prove literal split-marginal cancellation, six-tip counts, the defect inequality, strict rate bounds, and estimator inconsistency. The actual birth–death realization is the separately stated paper-level specialization. Catalogue status is **Partial**; the no-absolute-threshold result is **Claimed**. The Challenge imports only pure definitions through `FastMulRFS.CounterexampleDefs`; no research theorem is imported.

The full original build and all 82 targets, exhaustive 1,107-declaration standard-axiom audit and actual con-ron/NanoDa/Lean checks passed. Reproduce with the portable both-kernel configuration in the README. This archive is prepared for review; no external submission, registry acceptance, human review or original-author endorsement is claimed. Overall question scope remains **Partial**.
