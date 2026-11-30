# Palomar submission preparation

- Project directory: `berger1991.1-bipartition-refinement/lean`.
- Challenge: `palomar/RefinementTrap/Challenge.lean`.
- Solution: `palomar/RefinementTrap/Solution.lean`.
- Comparator configuration: `palomar/RefinementTrap/comparator.json`.
- Metadata: `palomar/RefinementTrap/formalization.yaml` (v0.4).
- Manuscript: `../docs/paper.pdf` and `../docs/paper.tex`.
- Toolchain: `leanprover/lean4:v4.37.0-rc1`.
- Mathlib commit: `31ce06eaadf4a200c0e1407c5f10953cf606b8f8` (locked transitively in the manifest).

There are 26 targets. The Challenge imports only Mathlib and repeats the exact literal alignment/profile definitions. The Solution independently repeats those definitions and proves byte-matching theorem headers using the library. Challenge placeholders are intentional; the library and Solution have no admitted source proofs or custom axioms.

## Required downstream validation

This is a source-reviewed, **uncompiled** proof draft. Run the following in the pinned project before representing it as kernel-verified or accepted:

```sh
lake exe cache get
lake build
lake env lean scripts/Audit.lean
python3 scripts/sync_interfaces.py --check
lake env lake comparator --config=palomar/RefinementTrap/comparator.json
```

The Comparator executable and its normal sandbox must be supplied by the Palomar verification environment. No sandbox bypass or external submission is part of this package. Review source fidelity, manuscript claims and literature priority before submission.

## Reproducible archive

From the question directory run:

```sh
python3 checks/package.py
sha256sum -c submission.sha256
```

The archive contains the complete question directory, with fixed ZIP timestamps, a file manifest, the paper, proof project, checks and metadata. It omits build caches, LaTeX intermediates, itself, and its own checksum. The manifest gives SHA-256 and size for every content member. The directory root is preserved in the archive.
