# Prepared Palomar package

The directory follows `fischer2025-perfect.3-fixing-taxon-extremum`: manuscript in `docs/`, substantive Lean project in `lean/`, and independent Palomar modules under `lean/palomar/TreeChildDCHardness/`.

The package contains:

- `Challenge.lean`: imports only the theorem-free `Defs` module and leaves the selected theorem bodies as deliberate challenges.
- `Solution.lean`: imports the substantive proof library and proves matching declarations; it does not import Challenge.
- `comparator.json`: module names, theorem names, permitted standard axioms, and Nanoda request.
- `formalization.yaml`: v0.4 project, sources, assistance disclosure, statement alignment, review, and completed pinned verification status.
- Pinned Lean toolchain and full Lake manifest, plus `lean/scripts/Audit.lean`.
- Manuscript, source audit, exact checks, file manifest, and reproducible archive builder.

`submission.zip` contains this directory's files under one top-level directory, excluding the archive itself, generated LaTeX auxiliaries, Python caches, and build caches. `MANIFEST.sha256` checks every included file other than itself. ZIP member times and permissions are fixed for reproducibility.

## Checks to reproduce

```sh
python3 checks/verify.py
python3 checks/check_sources.py
python3 checks/package.py --check
```

To regenerate after changes, run `python3 checks/package.py`. The source checker can regenerate wrappers with `python3 lean/scripts/sync_palomar.py` before checking them.

To reproduce formal verification, enter `lean/`, run `lake build`, `lake env lean scripts/Audit.lean`, then `lake env lake comparator --config=palomar/TreeChildDCHardness/comparator.json`. Challenge and Solution are independent environments. The build passes, all 930 declarations satisfy the enforcing axiom audit, and all 26 Comparator targets pass with both NanoDa and Lean default kernels.

This is a prepared research submission package, not an uploaded or accepted Palomar submission. `VERIFICATION.md` records the completed local kernel and Comparator checks. The research claims use the original authors' multi-copy convention; the singly labeled variant remains open here.
