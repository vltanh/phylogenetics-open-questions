# Palomar submission package

The archive follows `fischer2025-perfect.3-fixing-taxon-extremum` and contains one question directory with paper, Lean project, independent challenge, complete solution, comparator, formalization metadata, source audit, executable checks and file hashes.

- Question: `vaniersel2008.7`
- Result status: **Claimed**
- Project: `lean/`
- Challenge module: `MPPHTwoApprox.Challenge`
- Solution module: `MPPHTwoApprox.Solution`
- Comparator: `lean/palomar/MPPHTwoApprox/comparator.json`
- Metadata: `lean/palomar/MPPHTwoApprox/formalization.yaml`
- Toolchain: `leanprover/lean4:v4.37.0-rc1`
- Mathlib: `v4.37.0-rc1`, pinned by the included manifest
- Ten numbered-result targets; only standard `propext`, `Quot.sound`, `Classical.choice` permitted

## Reproduce the local checks and archive

```bash
python checks/verify.py
python checks/package.py
```

`submission-manifest.json` gives SHA-256 for every included source/artifact. `submission.sha256` gives the archive hash. The packaging script verifies that archive members equal their source bytes and validates metadata against the included official v0.4 schema.

The pinned Lean build passed, and all ten Solution targets passed the audit for standard axioms. `Challenge.lean` intentionally has ten problem stubs; the separate solution and proof modules have complete scripts. `lean/scripts/Audit.lean` supplies later axiom-report commands. Compilation, Palomar comparison and Nanoda remain evaluation steps for the recipient. No external submission has been made by preparing this archive.

The formal scope is recorded exactly in the paper, theorem map and metadata. Program correctness as executable code, asymptotic runtime, the external linear-time oracle/APX-hardness, the `k≤1` observation and the parameterized tight family are not additional formal targets.
