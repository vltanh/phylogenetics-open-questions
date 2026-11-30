# Prepared Palomar submission

The package follows the repository's `fischer2025-perfect.3-fixing-taxon-extremum` layout. It is prepared for review and submission; no submission has been made.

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

The user's requested deliverable is an uncompiled, source-reviewed Lean draft. Accordingly **none** of the following has been run: Lean elaboration, kernel checking, axiom inspection, Comparator, NanoDa, or Palomar submission. A future submitter should run those gates in the pinned environment and resolve any elaboration issues before representing the submission as mechanically verified.

The full-kernel target has the explicit argument `hHT : HaraTakemuraSpanning K L`. The supplied metadata identifies the precise source theorem. The unconditional full-word presentation equality is a separate target. The complete minimal-binomial-basis interpretation uses a cited general fibre criterion outside the formal development; it is not hidden in the target definition or claimed as an unconditional formal result.

## Non-Lean checks

```sh
python checks/verify.py
python lean/scripts/sync_challenge_defs.py --check
```

To rebuild the PDF with an available TeX installation, run `pdflatex` twice in `docs/` and inspect the rendered pages. The repository includes only the `.tex` and final `.pdf`, not TeX build intermediates.

## Branch and pending verifier commands

Branch: `research/algebraic-path-cubics`. Project path: `eriksson2004.3-minimal-path-cubics/lean`. Run these commands from that project after reviewing the source draft:

```sh
lake exe cache get
lake build
lake env lean scripts/Audit.lean
python3 scripts/sync_challenge_defs.py --check
lake env lake comparator --config=palomar/PathCubics/comparator.json
```

These commands have not been executed. The complete archive is `submission/palomar-submission.zip` relative to the question directory.
