# Prepared Palomar package

The directory follows `fischer2025-perfect.3-fixing-taxon-extremum`: manuscript in `docs/`, substantive Lean project in `lean/`, and independent Palomar modules under `lean/palomar/TreeChildDCHardness/`.

The package contains:

- `Challenge.lean`: imports Mathlib only, repeats the concrete definitions verbatim, and leaves only the selected theorem bodies as deliberate challenges.
- `Solution.lean`: imports the substantive proof library and proves matching declarations; it does not import Challenge.
- `comparator.json`: module names, theorem names, permitted standard axioms, and Nanoda request.
- `formalization.yaml`: v0.4 project, sources, assistance disclosure, statement alignment, review, and uncompiled status.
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

When a Lean installation is available and compilation is desired, enter `lean/`, run `lake build`, run `lake env lean scripts/Audit.lean`, then run leanprover/comparator using `palomar/TreeChildDCHardness/comparator.json`. Challenge and Solution are independent environments; do not import them together. Compilation and Comparator execution were not requested for this draft and have not been performed.

This is a prepared research submission package, not an uploaded or accepted Palomar submission. Any subsequent formal result must report the actual kernel/comparator outcome. The research claims use the original authors' multi-copy convention; the singly labeled variant remains open here.
