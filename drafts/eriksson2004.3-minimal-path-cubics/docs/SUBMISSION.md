# Prepared Palomar submission

The package follows the repository's `fischer2025-perfect.3-fixing-taxon-extremum` layout and is prepared for review.

## Entry points

| Item | Path from the question directory |
|---|---|
| Paper | `docs/paper.pdf` |
| Project | `lean/` |
| Independent statements | `lean/palomar/PathCubics/Challenge.lean` |
| Solutions | `lean/palomar/PathCubics/Solution.lean` |
| Comparator configuration | `lean/palomar/PathCubics/comparator.json` |
| Metadata | `lean/palomar/PathCubics/formalization.yaml` |
| Axiom audit | `lean/scripts/Audit.lean` |
| Source synchronization | `lean/scripts/sync_challenge_defs.py` |
| Submission inventory | `submission-manifest.json` |

The Challenge imports only Mathlib and repeats the definitions independently. Each selected statement has an intentional proof placeholder. The Solution imports the substantive development and repeats the same definitions, without importing the Challenge. Every proof is a direct application of its matching library theorem. The synchronization script compares complete definition blocks and target headers, and rejects proof holes or new axioms in the substantive development or Solution.

## Pins and status

Lean: `leanprover/lean4:v4.37.0-rc1`. Mathlib: `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. The lockfile records transitive dependencies. Formalization metadata uses schema v0.4. Comparator permits only the expected standard axioms `propext`, `Quot.sound`, and `Classical.choice`, and enables NanoDa.

The pinned Lake build and axiom audit passed all 33 targets. The default Comparator accepted the independent Solution under both the Lean default kernel and NanoDa.

The full-kernel target has the explicit argument `hHT : HaraTakemuraSpanning K L`. The supplied metadata identifies the precise source theorem. The unconditional full-word presentation equality is a separate target. The complete minimal-binomial-basis interpretation uses a cited general fibre criterion outside the formal development; it is not hidden in the target definition or claimed as an unconditional formal result.

## Non-Lean checks

```sh
python checks/verify.py
python lean/scripts/sync_challenge_defs.py --check
```

To rebuild the PDF with an available TeX installation, run `pdflatex` twice in `docs/` and inspect the rendered pages. The repository includes only the `.tex` and final `.pdf`, not TeX build intermediates.

## Reproduce formal verification

Run these commands from the `lean/` project.

```sh
lake exe cache get
lake build
lake env lean scripts/Audit.lean
python3 scripts/sync_challenge_defs.py --check
lake env lake comparator --config=palomar/PathCubics/comparator.json
```

The complete archive is `submission/palomar-submission.zip` relative to the question directory.
