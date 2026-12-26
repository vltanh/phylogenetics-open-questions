# Palomar submission draft

**Catalogue status: Partial. Lean status: source-reviewed, uncompiled.**

The bundle follows `fischer2025-perfect.3-fixing-taxon-extremum`: a pinned Lean
project, independent Challenge, matching Solution, Comparator configuration,
v0.4 metadata, paper, proof audit entrypoint, and reproducible checks.

## Entry points

| Item | Path |
| --- | --- |
| Project directory in the extracted archive | `lean` |
| Project directory in this repository | `maple.3-sparse-insertion-likelihood/lean` |
| Independent Challenge | `lean/palomar/SparseInsertion/Challenge.lean` |
| Solution | `lean/palomar/SparseInsertion/Solution.lean` |
| Comparator configuration | `lean/palomar/SparseInsertion/comparator.json` |
| Registry metadata | `lean/palomar/SparseInsertion/formalization.yaml` |
| Statement inventory | `lean/palomar/SparseInsertion/targets.json` |
| Future axiom audit | `lean/scripts/Audit.lean` |

The Challenge copies the definitions module verbatim and imports no proof
library. Its eleven intentional `sorry` placeholders are the theorem targets.
The implementation and Solution contain no admissions or custom axioms.
The Solution statements are copied exactly from the same source headers.

## Reproduce

From this directory:

```sh
python3 checks/verify.py
python3 checks/verify_sources.py
latexmk -pdf -interaction=nonstopmode -halt-on-error -cd docs/paper.tex
python3 checks/build_submission.py
```

Compilation and kernel checks are prepared for a later review, not performed
in this task:

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/SparseInsertion/comparator.json
```

Comparator requires its usual runtime and isolation dependencies, including
bubblewrap; the pinned Mathlib project follows the reference layout. Only
`propext`, `Quot.sound`, and `Classical.choice` are permitted. The audit output
must be inspected after compilation; no executed axiom report is claimed here.

## Bundle integrity and review boundary

`submission.zip` contains the complete directory except transient build files
and the archive/checksum outputs themselves. `MANIFEST.json` records every
payload file's SHA-256. `SHA256SUMS` records the archive's SHA-256.

All numbered manuscript statements have matching draft Lean targets. The
probabilistic background, CTMC integration, LCA/binary-lifting implementation,
and its asymptotic analysis are explicitly outside Lean; the Python indexed
algorithm was compared with independent exact oracles. This is a prepared
submission draft, not a claimed Palomar submission, acceptance, or compiled
formalization.
