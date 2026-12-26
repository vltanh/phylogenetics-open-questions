# Palomar submission package

The layout follows `fischer2025-perfect.3-fixing-taxon-extremum`.

| Field | Prepared value |
|---|---|
| Repository | `https://github.com/vltanh/phylogenetics-open-questions` |
| Project path | `grasso2004.2-faithful-branch-profiles/lean` |
| Challenge module | `BranchProfiles.Challenge` |
| Solution module | `BranchProfiles.Solution` |
| Metadata | `palomar/BranchProfiles/formalization.yaml` |
| Comparator configuration | `palomar/BranchProfiles/comparator.json` |
| Namespace | `BranchProfilesChallenge` |
| Theorem targets | 54 |
| Lean | `leanprover/lean4:v4.37.0-rc1` |
| Mathlib revision | `31ce06eaadf4a200c0e1407c5f10953cf606b8f8` |
| License | Apache-2.0 |

Use the immutable commit of the published question PR when submitting. This
package has not been submitted to or accepted by Palomar. It is prepared for
intake, with source review complete and compilation deliberately deferred.

The Challenge includes all concrete definitions, imports only Mathlib, and
contains deliberate theorem holes. The Solution independently replays the same
definitions and all proof terms; it does not import the Challenge or local
proof modules. `sync_submission.py --check` enforces identical statement
signatures and definition text. Both modules use the same namespace for
Comparator's separate compilation. The configuration enables NanoDa and permits
only `propext`, `Quot.sound` and `Classical.choice`.

Metadata uses current v0.4 fields, human-only authorship, explicit AI production,
source provenance and scoped claims. A copy of the repository LICENSE is
included for standalone distribution. The entire dependency manifest is pinned.

## Later verification commands — prepared, not executed

From the `lean/` project:

```sh
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/BranchProfiles/comparator.json
```

Comparator must be available in the chosen execution environment, as in the
reference project. These are future verification steps; their presence here
does not report successful execution. Any elaboration issue found then must be
fixed and the generated pair/archive refreshed before a verified status is used.

## Archive

Run `python3 checks/package.py` from the question directory. It creates a
deterministic `submission.zip`, `submission.sha256`, and a SHA-256 manifest
of all payload files. The archive excludes itself, the checksum, ignored caches,
Lean build artifacts and TeX build logs. It includes the PDF, all source,
metadata, tests, source/review notes and the license. No binary proof artifacts
are included because no compilation occurred.
