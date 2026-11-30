# Palomar submission preparation

- Project: `lean/`.
- Independent input: `lean/palomar/AnchorConsistency/Challenge.lean`.
- Proof solution: `lean/palomar/AnchorConsistency/Solution.lean`.
- Comparator: `lean/palomar/AnchorConsistency/comparator.json`.
- Metadata: `lean/palomar/AnchorConsistency/formalization.yaml`, schema v0.4.
- Manuscript: `docs/paper.pdf` and `docs/paper.tex`.
- Lean: `leanprover/lean4:v4.37.0-rc1`.
- Mathlib commit: `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`, with dependency lockfile.

The independent Challenge imports only Mathlib and reproduces 33 mathematical
definitions/structures. Its 34 named theorem placeholders correspond exactly to
the complete Solution wrappers and six numbered paper results. The source-sync
script checks equality of definitions and signatures without running Lean.
There are no admitted source proofs or new axioms in development or Solution.

This is a source-reviewed **uncompiled draft**. A prepared archive does not mean
it has been externally submitted, accepted, elaborated, kernel checked, or run
through Comparator/NanoDa. The standard permitted axiom names are the intended
allowlist, not the result of an executed dependency audit.

## Reproduce local checks

The prototype, exact verifier and archive builder require only Python3's standard
library. Static YAML/schema validation additionally uses the versions in
`checks/requirements.txt`.

```sh
python3 checks/anchor_consistency.py checks/example.json
python3 checks/verify.py
python3 checks/audit.py
python3 checks/package.py --check
sha256sum -c submission.sha256
```

`checks/verification.json` contains the finite exact-arithmetic report.
`docs/PROOF_REVIEW.md` records the mathematical and API review.
`docs/paper-lean-map.json` gives the exact named correspondence.
The prototype accepts explicit anchors, or reproducible seeded draws; its
mathematical confidence radius assumes ideal independent uniform draws. An
explicit anchor list receives no random-sampling claim.

## Downstream kernel verification

In a verification environment with the pinned toolchain, run from `lean/`:

```sh
lake exe cache get
lake build
lake env lean scripts/Audit.lean
python3 scripts/sync_challenge.py --check
```

Run the supplied comparator configuration in the ordinary Palomar verification
environment. This archive does not bundle or bypass that environment. Record
successful future elaboration, kernel and comparator outcomes before describing
these drafts as kernel verified.

## Reproducible archive

`python3 checks/package.py` rebuilds `submission.zip`, its SHA-256 file and its
content manifest. The archive uses fixed timestamps and one top-level question
directory. The paper, proof project, exact checks, submission interfaces, source
and review notes, metadata and license are included. Build caches, LaTeX
intermediates and the archive itself are excluded. `--check` reconstructs the ZIP
in memory and compares every byte, manifest entry and checksum.
