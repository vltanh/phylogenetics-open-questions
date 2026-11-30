# Review record and Palomar handoff

Prepared 29 November 2026. This package follows the repository's
`fischer2025-perfect.3-fixing-taxon-extremum` layout.

## Submission fields

| Field | Value |
|---|---|
| Repository | `vltanh/phylogenetics-open-questions` |
| Branch | `research/bayes-huggins2011-local-rf` |
| Project path from repository root | `huggins2011.4-local-rf-bayes/lean` |
| Challenge module | `LocalRF.Challenge` |
| Solution module | `LocalRF.Solution` |
| Comparator config from project path | `palomar/LocalRF/comparator.json` |
| Registry metadata from project path | `palomar/LocalRF/formalization.yaml` |
| Exported theorem targets | 15 |
| Lean toolchain | `leanprover/lean4:v4.37.0-rc1` |
| Mathlib revision | `31ce06eaadf4a200c0e1407c5f10953cf606b8f8` |

The pinned `lake-manifest.json` also fixes transitive dependency revisions.
The Challenge has independent copied definitions and intentional theorem holes;
the Solution uses the proof library and has the identical statements.

## Completed review

Coordinating review and an independent posterior-amalgamation agent found no mathematical blocker. Complete compatible tie families, strict-radius locality, and risk-regime scope were checked.

Executed independent computational checks: 214 posterior/cap cases, 277 optimal trees, 93 cap regimes; a separate solver-independent audit of 720 posterior/cap cases.

The source-interface checker confirms matching standalone definitions and theorem
signatures, the complete Comparator target list, and no admissions or custom axioms
in the proof library or Solution. Registry metadata validates against the official
formalization.yaml v0.4 schema. The manuscript PDF was built with LaTeX, rendered,
and visually inspected.

**Lean has not been compiled.** Source review and finite computations do not establish
kernel acceptance. Lean elaboration, kernel checking, the axiom audit, Comparator,
NanoDa, and Palomar submission remain unrun. No author endorsement or human
line-by-line review is claimed. The manuscript and README identify the proved
scope, representation conventions, cited background and remaining questions.

## Reproduce the available checks

From this question directory:

```sh
python checks/verify.py
python checks/independent_tree_audit.py
python lean/scripts/sync_submission.py --check
python checks/package_submission.py --check
```

Future formal validation, when a Lean environment is available:

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/LocalRF/comparator.json
```

These commands are supplied for the validation stage; they were not run here.

## Portable archive

`submission/huggins2011.4-local-rf-bayes-palomar.tar.gz` contains this directory's complete
source deliverables, manuscript PDF, exact dependency pins and license. Build caches,
LaTeX intermediate files, and the archive itself are excluded. Dependencies are
referenced by pins and are not vendored. This is a portable handoff of the project;
Palomar's repository-based submission uses the project path above.

`submission/SHA256SUMS` verifies the archive; `submission/CONTENTS.sha256`
verifies the extracted sources. The archive can be reproduced without network access:

```sh
python checks/package_submission.py
```

After extraction, run `sha256sum -c submission/CONTENTS.sha256` from the
question directory. To check the compressed file, run `sha256sum -c SHA256SUMS`
from `submission/`.
