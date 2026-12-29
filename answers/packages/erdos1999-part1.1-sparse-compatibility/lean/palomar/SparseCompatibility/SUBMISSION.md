# Source submission package

- Project root: `erdos1999-part1.1-sparse-compatibility/lean`.
- Lean toolchain: `leanprover/lean4:v4.37.0-rc1`.
- Mathlib: `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`.
- Challenge: `SparseCompatibility.Challenge`.
- Solution: `SparseCompatibility.Solution`.
- Comparator: `palomar/SparseCompatibility/comparator.json`.
- Theorem list: four entries in the comparator JSON, matching the paper's
  finite certificate and probability statements.

`Challenge.lean` is independent and imports only Mathlib. Definitions and
theorem signatures are mechanically compared by
`python scripts/check_alignment.py`. Solution imports the proof library and
does not import Challenge.

The archive at the question-directory root includes the complete Lean project,
paper source, alignment statement, and literature audit. No source file from
another research directory is needed. Mathlib is obtained through the pinned
Lake manifest.

This is a prepared **source submission**, not a completed external submission.
Lean compilation and comparator execution have not been performed. The proof
files are mathematically reviewed drafts. Their elaboration and kernel status
remain unverified. Do not describe this package as kernel-verified until the
commands below succeed.

```sh
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/SparseCompatibility/comparator.json
```

The original research question remains **Partial**. The CFN pattern bound,
standard tree representation, and inherited lower bound are cited mathematical
background, not assertions inserted as Lean axioms.
