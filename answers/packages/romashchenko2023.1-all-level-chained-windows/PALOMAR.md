# Palomar handoff

The local build, axiom audit and sandboxed default-kernel Comparator
accepted all 54 targets. The package is ready for downstream submission checks.
No external submission or acceptance has occurred.

- Repository: `https://github.com/vltanh/phylogenetics-open-questions`
- Project path: `romashchenko2023.1-all-level-chained-windows/lean`
- Challenge: `palomar/ChainedWindows/Challenge.lean`
- Solution: `palomar/ChainedWindows/Solution.lean`
- Comparator: `palomar/ChainedWindows/comparator.json`
- Metadata: `palomar/ChainedWindows/formalization.yaml` (official v0.4 schema)
- Lean/Mathlib: `v4.37.0-rc1`; exact dependencies in `lake-manifest.json`.

The PR records the immutable original commit. The Challenge imports only
Mathlib and states the same definitions and theorem signatures as the
Solution. The Challenge contains intentional proof placeholders.
The Comparator permits only `propext`, `Classical.choice`, and `Quot.sound`.

## Reproduction

Run the executable checks from the README, then build the Lean targets and
print the canonical axiom dependencies.

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
```

Pass `palomar/ChainedWindows/comparator.json` to the Comparator in a
supported environment with bubblewrap and NanoDa. The local sandboxed check used
separate `leanexport` exports with the same target names and permitted axioms and
set `enable_nanoda` to `false` in a temporary config.

Build the complete handoff archive from the package root:

```sh
python3 checks/build_submission.py
```

`MANIFEST.json` lists all included source files and their SHA-256 digests.
`submission.sha256` authenticates `submission.zip`; the archive uses a fixed
timestamp and includes the paper, proofs, executable, checks, sources and metadata.
The builder checks archive bytes against current files. Its output is deterministic
for fixed input files. Temporary TeX products and local dependency caches are excluded.
