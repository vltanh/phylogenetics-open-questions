# Verification receipt

## Executed checks

| Check | Outcome |
|---|---|
| Exact independent arithmetic suite | Passed; see `checks/verification.json` |
| Complete generator models | 153, including unit models and overlapping nonlocal circulations |
| State balance checks | 12,807 |
| Literal-generator profile entries | 64,035, at five exact rational profiles including zero |
| Generator-power entries | 166,491, comparing thirteen Taylor coefficients from the full state |
| Independently enumerated permutation-history totals | 903 |
| Scalar two-profile converse cases | 8,211, including unbalanced values |
| Three-site parameters | 33 |
| Smaller-ancestor factorization gaps | 132 |
| Independent Challenge definitions and target signatures | 18 definitions and 22 targets synchronized exactly |
| Metadata | Validated against the official v0.4 JSON schema |
| PDF | Built with `latexmk`; all five rendered pages visually inspected; no unresolved references or overfull boxes |
| Archive | Deterministic paths, SHA-256 manifest, byte-for-byte extraction comparison |

The generator tests accumulate contributions by source state; history checks enumerate deletion permutations independently of the Lean recurrence. All arithmetic is rational. No floating-point tolerance or Monte Carlo evidence is used. Finite checks support the proof and catch mistakes; they do not prove the general theorem.

## Source review

The writing agent reviewed every displayed proof and its corresponding Lean source. A separate coordinating agent checked the mathematical argument, the original article's R6 local-history factors, the fixed-ancestor boundary, and paper–Lean coverage. Both agents visually inspected all five rendered pages; the coordinating agent separately confirmed the final scope wording. The review removed a positive-time-only converse sentence whose precise form was not in the interface and narrowed the minimality wording to the balanced family. Standard APIs were inspected in Mathlib commit `31ce06eaadf4a200c0e1407c5f10953cf606b8f8` without building the project.

The substantive modules and Solution contain no `sorry`, `admit`, custom `axiom`, or native-decide proof shortcut. Challenge has exactly 22 intentional theorem holes. The source scan cannot establish the elaborated dependency graph. `lean/scripts/Audit.lean` is provided to inspect dependencies after a future build and reject anything beyond Lean's standard `propext`, `Classical.choice`, and `Quot.sound`.

## Not executed

Lean compilation, kernel verification, Comparator, NanoDa, and external Palomar submission/acceptance were not run. Human peer review has not occurred. Claims of compilation-free verification refer only to the mathematical/source review and independent exact checks above. Elaboration errors remain possible in the draft.

`checks/package-audit.json` records the reproducible static checks. The official schema is included with its source URL and SHA-256 in `checks/schema-source.json` so validation does not depend on a mutable remote document.
