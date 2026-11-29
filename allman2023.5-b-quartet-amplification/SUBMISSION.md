# Palomar submission bundle

Project path: `allman2023.5-b-quartet-amplification/lean`

Configuration: `palomar/BlobAmplification/comparator.json`

Metadata: `palomar/BlobAmplification/formalization.yaml`

Eight independent targets cover the uniform output bound, complete-collapse
lower bound, exact caterpillar minimum, attainment, support locality, active
taxon bound, sparse scan bound, and uniform one-false-seed collapse on
two-polytomy truth. The Challenge imports Mathlib only and
contains a verbatim copy of the shared definitions. The Solution imports the
proof library and restates the same theorem headers.

## Current state

- Mathematical argument and draft source reviewed.
- Exact finite computational checks passed; results are in `checks/results.json`.
- Static definition/header/admission audit supplied and run.
- Lean build and axiom audit: pending; not requested in this run.
- Comparator and NanoDa: pending; not requested in this run.
- Immutable PR commit can be used as source after publication.
- No external Palomar registration has been made.

The bundle is prepared for verification/submission. It is not a claim of
accepted formal verification. Record the actual reports before changing that
status. Do not substitute the Python checks for kernel or Comparator checks.
