# Palomar verification handoff

**Partial answer to `frohn2026.1`.** The package covers the local population classification, calibrated certificates, pairwise obstruction and positive full-CFN-law ambiguity family. External submission is separate from local verification.

- Lean project: `frohn2026.1-four-cycle-calibration/lean`
- Challenge: `palomar/FourCycleCalibration/Challenge.lean`
- Solution: `palomar/FourCycleCalibration/Solution.lean`
- Comparator: `palomar/FourCycleCalibration/comparator.json`
- Metadata: `palomar/FourCycleCalibration/formalization.yaml`
- The comparator configuration lists the paper targets. The generator tracks the supporting lemmas separately.
- Lean: `leanprover/lean4:v4.37.0-rc1`
- Mathlib: `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`

The Challenge imports `FullCollisionDefs`. Its dependency chain runs through `TriangleDefs`, `ParityDefs`, `DNADefs` and `Defs` and contains only definitions. The Solution imports `Main` and applies the matching library theorems. The source checks compare target names, statement signatures and metadata coverage.

## Local checks

```sh
python checks/verify.py
python checks/verify_dna.py
python checks/verify_collision.py
python checks/verify_parity.py
python checks/verify_full_collision.py
python lean/scripts/sync_targets.py --check
python checks/static_review.py
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/FourCycleCalibration/comparator.json
```

The pinned Lake build passes. The transitive axiom audit of the library and Solution found no dependencies outside `propext`, `Classical.choice` and `Quot.sound`. Local Comparator accepts the Solution against the independent Challenge with Lean, NanoDa and verified Con-Ron. Only the Challenge contains target placeholders.

The statistical target is explicitly conditional on six or seven Hoeffding tail bounds. Generic graph transport and the external concentration theorem are not formalized. The local CFN laws, pairwise collision, fourth-moment identities, deterministic certificates, DNA kernel/distance identities, exact star criterion, full-CFN collision family, finite alignment likelihood equality and finite common-law risk lower bound are explicit. Graph profile identification uses the transparent displayed-tree reductions documented in the paper; a general graph model is not formalized.

The archive `submission.zip` includes the manuscript, PDF, source files and `manifest.json`. The archive hash appears in `submission.sha256`. Run `python checks/package.py` to reproduce the archive.
