# Palomar submission package

**Status: prepared draft; not submitted. Research status: Partial. Lean status: source-reviewed and uncompiled.**

The layout follows `fischer2025-perfect.3-fixing-taxon-extremum`: a paper in `docs/`, a pinned Lean project, and independent Challenge/Solution plus Comparator metadata under `lean/palomar/BetaRooting/`.

## Files to submit

`submission.zip` contains the paper, source, implementation and check scripts, audit record, pinned Lean/mathlib dependency files, Apache-2.0 license, v0.4 metadata, schema snapshot, and all 30 independent Challenge/Solution targets. `submission-manifest.json` records every included file's byte length and SHA-256; `submission.sha256` records the archive checksum.

- Challenge module: `BetaRooting.Challenge`
- Solution module: `BetaRooting.Solution`
- Comparator config: `lean/palomar/BetaRooting/comparator.json`
- Metadata: `lean/palomar/BetaRooting/formalization.yaml`
- Axiom audit: `lean/palomar/BetaRooting/Audit.lean`
- Toolchain: Lean `v4.37.0-rc1`
- Mathlib: commit `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`

The Challenge imports only Mathlib, repeats the exact literal definitions and supplies 30 intended proof holes. The independent Solution also imports only Mathlib, repeats those definitions and copies all implementation proofs into the same namespace. It neither imports the Challenge nor invokes an admitted theorem. This avoids any nominal-type mismatch between independently declared inductive trees.

## Regenerate and validate

```sh
python checks/sync_palomar.py
python checks/sync_palomar.py --check
python checks/validate_metadata.py
python checks/package.py
python checks/package.py --check
```

These commands perform no Lean compilation. The archive uses deterministic ordering, permissions and timestamps. Rebuilding the paper can change its PDF metadata; package the final checked PDF once its source is finalized.

## Checks for a later submission environment

After dependency provisioning and explicit choice to compile, run `lake build` from `lean/`, then `lake env lean palomar/BetaRooting/Audit.lean`, and the submission service's Comparator/NanoDa command with the supplied JSON. Those commands have not been run in this task. No claim of kernel acceptance or external Palomar acceptance is made.

The metadata is validated against the bundled official schema snapshot, rather than relying on an unpinned network fetch. The source locator points to the dedicated repository branch `research/random-steel2012-1-rooting-20261129`; the PR preserves one question directory only.
