# Palomar submission handoff (prepared, not submitted)

The package is a **five-goal partial formalization** of a claimed mathematical result. The five finite certificate theorems cover only 24 labeled gall patterns, 10 attachment signatures, target inclusion and five missing-signature checks. Network realizability/isomorphism and minimum defining-triplet theorem are **not** Lean-certified.

## Package

- Pinned toolchain: `leanprover/lean4:v4.37.0-rc1`; Mathlib pinned in `lean/lake-manifest.json`.
- The canonical proof library is under `lean/GambetteSaturation/`.
- Independent targets: `lean/palomar/GambetteSaturation/Challenge.lean` and `Solution.lean`.
- Comparator config: `lean/palomar/GambetteSaturation/comparator.json`.
- `formalization.yaml` v0.4 is located alongside comparator config, plus root `LICENSE`.
- A verified source-level package is archived at `palomar-submission.zip`; its SHA-256 is in `palomar-submission.sha256`.

From the project root, run:

```
python3 checks/verify.py
python3 checks/validate_package.py
python3 checks/build_package.py --check
cd lean
lake exe cache get
lake build
lake comparator --config palomar/GambetteSaturation/comparator.json
```

The final three Lean commands are **instructions only, never executed** during this work. Comparator/NanoDa must succeed in a trusted environment before the result can be described as machine-checked; the graph statements would still need separate formalization. No Palomar submission has been made.

Repository audit and literature in `research/AUDIT.md`; theorem-to-declaration map in `docs/PAPER_LEAN_MAP.md`.
