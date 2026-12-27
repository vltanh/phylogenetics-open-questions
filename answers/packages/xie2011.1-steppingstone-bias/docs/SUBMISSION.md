# Review record and Palomar handoff

Prepared 29 November 2026. This package follows the repository's
`fischer2025-perfect.3-fixing-taxon-extremum` layout.

## Submission fields

| Field | Value |
|---|---|
| Repository | `vltanh/phylogenetics-open-questions` |
| Branch | `research/bayes-xie2011-steppingstone-bias` |
| Project path from repository root | `drafts/xie2011.1-steppingstone-bias/lean` |
| Challenge module | `Steppingstone.Challenge` |
| Solution module | `Steppingstone.Solution` |
| Comparator config from project path | `palomar/Steppingstone/comparator.json` |
| Registry metadata from project path | `palomar/Steppingstone/formalization.yaml` |
| Exported theorem targets | 16 |
| Lean toolchain | `leanprover/lean4:v4.37.0-rc1` |
| Mathlib revision | `31ce06eaadf4a200c0e1407c5f10953cf606b8f8` |

The pinned `lake-manifest.json` also fixes transitive dependency revisions.
The Challenge has independent copied definitions and intentional theorem holes;
the Solution uses the proof library and has the identical statements.

## Completed review

Coordinating review and an independent truncated-RF agent found no mathematical blocker. The prior-tail identity, normalized positive-temperature tilt, finite-budget lower bound, actual CFN root sum and inverse were checked against the pinned Mathlib APIs. The general theorem states the total extended nonnegative cost directly; its bias interpretation and the varying atomic-prior scope are explicit.

Executed independent computational checks: 198 exact CFN root sums, 15 exact discrete tail identities, 2,364 sample log bounds, 125 finite ladders and 110 inverse quartet realizations.

The source-interface checker confirms matching standalone definitions and theorem
signatures, the complete Comparator target list, and no admissions or custom axioms
in the proof library or Solution. Registry metadata validates against the official
formalization.yaml v0.4 schema. The manuscript PDF was built with LaTeX, rendered,
and visually inspected.

All 16 original targets passed the pinned Lean build and default-kernel Comparator.
The kernel axiom audit checked the 16 library declarations and the corresponding
Solution declarations. Their axioms are `propext`, `Classical.choice`, and
`Quot.sound`. NanoDa was unavailable locally.

## Reproduce the available checks

From this question directory:

```sh
python checks/verify.py
python lean/scripts/sync_challenge_defs.py --check
python checks/package_submission.py --check
```

Reproduce the formal checks:

```sh
cd lean
lake exe cache get
LEAN_NUM_THREADS=1 lake build
LEAN_NUM_THREADS=1 lake env lean -j1 scripts/Audit.lean
LEAN_NUM_THREADS=1 lake comparator --config=palomar/Steppingstone/comparator.json
```

The distributed configuration requests NanoDa verification. The local default-kernel
run used a temporary copy:

```sh
config=$(mktemp --suffix=.json)
jq '.enable_nanoda=false' palomar/Steppingstone/comparator.json > "$config"
LEAN_NUM_THREADS=1 lake comparator --config="$config"
rm "$config"
```

## Portable archive

`submission/xie2011.1-steppingstone-bias-palomar.tar.gz` contains this directory's complete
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
