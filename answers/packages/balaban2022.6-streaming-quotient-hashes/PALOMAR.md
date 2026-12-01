# Palomar handoff

The pinned Lean build passed. All 22 Solution targets passed the axiom audit. The notes below describe the checks at initial draft preparation.
Prepared for downstream verification and submission. No external submission
or acceptance has occurred. The Lean proof is a source-reviewed, uncompiled
draft; compilation, kernel axiom inspection, Comparator and NanoDa remain pending.

- Repository: `https://github.com/vltanh/phylogenetics-open-questions`
- Project path: `balaban2022.6-streaming-quotient-hashes/lean`
- Challenge: `palomar/QuotientHash/Challenge.lean`
- Solution: `palomar/QuotientHash/Solution.lean`
- Comparator: `palomar/QuotientHash/comparator.json`
- Metadata: `palomar/QuotientHash/formalization.yaml` (official v0.4 schema)
- Lean/Mathlib: `v4.37.0-rc1`; exact dependencies in `lake-manifest.json`.

The PR records the immutable reviewed commit. The Challenge imports only
Mathlib and states its own definitions; it does not import the solution.
Intentional Challenge proof placeholders are separate from the reviewed proofs.
The Comparator permits only `propext`, `Classical.choice`, and `Quot.sound`.

## Reproduction

Run the executable checks described in the README. The subsequent kernel checks are:

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/QuotientHash/comparator.json
```

Comparator and NanoDa require their normal supported environment, including
bubblewrap where required. These commands are provided for the recipient;
they were not run during this no-compilation draft preparation.

Build the complete handoff archive from the package root:

```sh
python3 checks/build_submission.py
```

`MANIFEST.json` lists all included source files and their SHA-256 digests.
`submission.sha256` authenticates `submission.zip`; the archive uses a fixed
timestamp and includes the paper, proofs, executable, checks, sources and metadata.
The builder checks archive bytes against current files. Its output is deterministic
for fixed input files. Temporary TeX products and local dependency caches are excluded.
