# Palomar source package

Question: `huber2013.2`. **Partial result; source-reviewed, uncompiled.**

This archive is ready for review/submission. No external Palomar submission or
proof elaboration is claimed. The original all-order/all-lasso problem remains
open beyond the results in the included paper.

The archive root is the Lean project root. It contains the pinned dependency
manifest and toolchain, `TripleGain/`, `palomar/TripleGain/`, `scripts/`, and copies
of the paper, audit records and exact computational checks. The paper states the
exact formal boundary in Section 7. The library/Solution has no proof holes or new
axioms; the independent Challenge has eight intentional holes.

After an explicit future choice to compile, the usual verification commands are:

```sh
lake exe cache get
lake build
lake env lean scripts/Audit.lean
python scripts/sync_challenge_defs.py --check
lake env lake comparator --config=palomar/TripleGain/comparator.json
```

These commands have **not** been run. Comparator needs its usual isolated runner
dependencies, including bubblewrap. The dependency versions follow the reference
layout, Lean/Mathlib `v4.37.0-rc1`.

The archive has deterministic timestamps and a per-file SHA256 manifest.
`submission/SHA256SUMS` outside the archive records its digest. Rebuild with
`python submission/build_package.py` from the question directory.
