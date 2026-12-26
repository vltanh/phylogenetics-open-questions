# Palomar submission package

The archive `submission/palomar-submission.zip` preserves this question directory, including the paper, exact checks and the Lean project. Use its `lean/` directory as the Lean project root. The layout follows `fischer2025-perfect.3-fixing-taxon-extremum`.

## Included verification interface

| Item | Location |
| --- | --- |
| Independent reference statements | `lean/palomar/MSSPareto/Challenge.lean` |
| Proof library | `lean/MSSPareto/` |
| Solution wrappers | `lean/palomar/MSSPareto/Solution.lean` |
| Eight comparator targets | `lean/palomar/MSSPareto/comparator.json` |
| v0.4 project metadata | `lean/palomar/MSSPareto/formalization.yaml` |
| Dependency audit | `lean/scripts/Audit.lean` |
| Definition/signature audit | `lean/scripts/check_alignment.py` |
| Pinned dependency commits | `lean/lake-manifest.json` |
| Archive integrity list | `submission/SHA256SUMS` |

The Challenge imports only Mathlib. It reproduces canonical definitions under their original names and declares the eight reference statements in `MSSParetoChallenge`. The Solution imports the proof library and gives exactly the same statements with complete proof bodies. This follows the reference directory's independent-environment pattern. The Challenge must not be imported by the Solution or axiom-audit script.

The pinned Lake build, axiom audit, and default Comparator pass for all eight targets. Comparator used both Lean’s default kernel and NanoDa. The proof library uses `propext`, `Quot.sound`, and `Classical.choice`. The eight reference placeholders are in the independent Challenge. [Verification report](docs/verification.md)

Regenerate the archive with `python checks/build_submission.py`. It is deterministic: sorted paths, fixed ZIP timestamps, and SHA-256 for every payload file. `python checks/check_package.py` validates metadata, manifest digests, archive contents and the absence of generated build products.

No external account action, Palomar upload or publication was performed by this package-building step.
