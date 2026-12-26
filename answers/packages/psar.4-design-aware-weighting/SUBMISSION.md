# Palomar submission handoff

**Partial result.** The finite expectation and impossibility theorems concern an explicit design and target law. Integration with the PSAR sampler and biological validation remain open.

- Lean project: `lean/`
- Toolchain: Lean `v4.37.0-rc1`
- Mathlib revision: `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`
- Challenge module: `PsarWeights.Challenge`
- Solution module: `PsarWeights.Solution`
- Metadata: `lean/palomar/PsarWeights/formalization.yaml`
- Comparator config: `lean/palomar/PsarWeights/comparator.json`
- Axiom-audit source: `lean/scripts/Audit.lean`
- Submission archive: `submission.zip`
- Payload hashes: `submission.manifest.json`

Challenge and Solution import only Mathlib. The Solution replays the proofs in the Challenge namespace. `lean/scripts/sync_palomar.py` generates the declarations from the proof library.

## Local verification

The pinned Lake build passes. The transitive axiom audit of the library and Solution found no dependencies outside `propext`, `Classical.choice` and `Quot.sound`. Local Comparator accepts the Solution against the independent Challenge with Lean, NanoDa and verified Con-Ron.

Run `lake build` and `lake comparator --config=palomar/PsarWeights/comparator.json` from `lean/` with Comparator installed.

Run `python checks/package.py` from the question directory to rebuild the deterministic archive. The generated manifest lists SHA-256 hashes of every archived payload member. The archive and manifest are derived artifacts and are excluded from their own payload list.
