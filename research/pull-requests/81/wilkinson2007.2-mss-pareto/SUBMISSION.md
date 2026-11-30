# Palomar submission package

The archive `submission/palomar-submission.zip` preserves this question directory, including the paper, exact checks and the Lean project. Use its `lean/` directory as the Lean project root. The layout follows `fischer2025-perfect.3-fixing-taxon-extremum`.

## Included verification interface

| Item | Location |
| --- | --- |
| Independent reference statements | `lean/palomar/MSSPareto/Challenge.lean` |
| Complete draft proofs | `lean/MSSPareto/` |
| Solution wrappers | `lean/palomar/MSSPareto/Solution.lean` |
| Eight comparator targets | `lean/palomar/MSSPareto/comparator.json` |
| v0.4 project metadata | `lean/palomar/MSSPareto/formalization.yaml` |
| Future dependency audit | `lean/scripts/Audit.lean` |
| Definition/signature audit | `lean/scripts/check_alignment.py` |
| Pinned dependency commits | `lean/lake-manifest.json` |
| Archive integrity list | `submission/SHA256SUMS` |

The Challenge imports only Mathlib. It reproduces canonical definitions under their original names and declares the eight reference statements in `MSSParetoChallenge`. The Solution imports the proof library and gives exactly the same statements with complete proof bodies. This follows the reference directory's independent-environment pattern. The Challenge must not be imported by the Solution or axiom-audit script.

The package is prepared for submission review, not represented as an already accepted or kernel-verified submission. Lean compilation was intentionally not performed; neither Comparator nor NanoDa has run. After unpacking, run the documented build and audit commands, then use the comparator configuration with the Palomar service or its current verification tooling. The exact command for that external service is not guessed here.

The metadata records source review and uncompiled status. `sorry_count: 0` refers to the complete proof development, excluding the eight deliberate reference placeholders. The standard-axiom list is the permitted dependency budget, not the output of a completed axiom audit. No custom axioms are declared.

Regenerate the archive with `python checks/build_submission.py`. It is deterministic: sorted paths, fixed ZIP timestamps, and SHA-256 for every payload file. `python checks/check_package.py` validates metadata, manifest digests, archive contents and the absence of generated build products.

No external account action, Palomar upload or publication was performed by this package-building step.
