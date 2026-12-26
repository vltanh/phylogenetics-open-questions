# Palomar preparation

This directory follows the reference layout `fischer2025-perfect.3-fixing-taxon-extremum`. It is prepared for a Palomar verification submission. It has **not** been submitted, registered, or mechanically verified by Lean, Comparator, or NanoDa.

## Repository coordinates

| Field | Value |
| --- | --- |
| Repository | `vltanh/phylogenetics-open-questions` |
| Snapshot branch | `submission/placement-lsh-dependence-20261129` |
| Commit | The immutable 40-character submission-snapshot SHA recorded in the PR; this differs from the research PR head. |
| Project path | `lshplace.2-dependence-correction/lean` |
| Comparator path, repository-relative | `lshplace.2-dependence-correction/lean/palomar/LSHDependence/comparator.json` |
| Metadata | `lshplace.2-dependence-correction/lean/palomar/LSHDependence/formalization.yaml` |
| Challenge | `LSHDependence.Challenge` |
| Solution | `LSHDependence.Solution` |
| Compared theorem count | 21 |
| Question status | Partial |

An actual submission must pin the full 40-character isolated-snapshot commit SHA recorded in the PR. A branch name is not a substitute. The selected project uses its committed manifest and exact Lean/Mathlib pin.

## Included evidence

The independent Challenge imports only Mathlib, contains ordinary documented mathematical definitions, and has 21 deliberate proof placeholders. The Solution repeats each theorem header and supplies its library proof. All 24 shared mathematical definitions are concrete and checked literally by the source audit, so `definition_names` is empty as required for this interface style. The configuration compares the 21 theorems, permits only Lean's standard axioms, and enables NanoDa. The enforcing axiom audit, literal source correspondence check, paper, source manuscript, prior-art audit, claim map, provenance metadata, prototype, finite checks, and licence are included.

The official `formalization.yaml` v0.4 schema is the metadata target. The metadata describes the accompanying manuscript as a formalized source, credits the adapted distance-averaging construction, and records AI provenance, Partial scope, and uncompiled verification status. Original source authors have not been contacted and no endorsement is implied.

## Before an external submission

Run the pending mechanical checks documented in [VERIFICATION.md](VERIFICATION.md), inspect their actual reports, and use a new immutable commit if a repair is needed. Obtain an exact submission source SHA from Git after committing. Consult the current Palomar submission endpoint documentation before sending a request. No external submission request or registration consent is part of this package's creation.

The paper's concrete research audience is algorithmic phylogenetics: researchers who design distance-based placement algorithms, ancestral reconstruction procedures, and finite-sample placement support. The obstruction addresses the exact published local score; the replacement gives a finite-tree classification with an implementable correlation-interval certificate. The draft does not market a generic log inequality as a complete solution of the original research program.

## Isolated submission snapshot and reproducible archive

The research PR changes only this question directory. At the audited base commit
`0960bcc7ac47dc7e28b8be676aaefecac5665507`, 209 unrelated Lean files lack the
module header required by Palomar's current repository-wide scan. A project-path
selection alone does not exclude them. They are not modified by this work.

The submission snapshot branch above contains only the repository-root `LICENSE`
and this complete question directory, copied byte-for-byte from the reviewed PR
commit. Its commit message identifies that source commit; the PR records both
immutable SHAs. Use the snapshot SHA for Palomar. The snapshot has no independent
mathematical changes and is not a branch to merge into `main`.

`submission.tar.gz` contains the same source payload (apart from the archive itself
and its external checksum) in repository-relative paths, together with a SHA-256
manifest. Rebuild and check it from this directory with:

```sh
python3 checks/build_submission.py
python3 checks/build_submission.py --check
```

The archive is deterministic and excludes build caches. It is also suitable for
creating a clean source-only checkout. Neither an isolated snapshot nor a checksum
establishes proof correctness; all unrun machine-verification gates remain pending.
