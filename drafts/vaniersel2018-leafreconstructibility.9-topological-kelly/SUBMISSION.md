# Palomar submission package

**Result: Claimed. Formal status: source-reviewed Lean draft, uncompiled.**

The submission project root is `lean/`. The question directory follows
`fischer2025-perfect.3-fixing-taxon-extremum`: manuscript in `docs/`,
independent finite checks in `checks/`, and Challenge/Solution files in
`lean/palomar/TopologicalKelly/`.

## Download and extract

Download [submission.zip](submission.zip) and its
[archive checksum](submission.zip.sha256). The archive contains this question
directory, including the paper, checks, metadata, and the project in `lean/`.
[SHA256SUMS](SHA256SUMS) lists every payload file except the manifest itself;
the archive checksum also covers that manifest.

```sh
sha256sum -c submission.zip.sha256
python3 -m zipfile -e submission.zip extracted
cd extracted/vaniersel2018-leafreconstructibility.9-topological-kelly
sha256sum -c SHA256SUMS
cd lean
```

From the original or extracted question directory,
`python3 checks/build_submission.py` regenerates the archive and both manifests.
`python3 checks/build_submission.py --check` verifies existing archive artifacts
without writing. The standard-library builder uses fixed timestamps,
permissions, and uncompressed ZIP entries; it checks exact payload bytes,
SHA-256 hashes, and CRCs. Packaging does not execute the pending formal checks.

## Submission inputs

| Input | Relative to `lean/` |
| --- | --- |
| Challenge | `palomar/TopologicalKelly/Challenge.lean` |
| Solution | `palomar/TopologicalKelly/Solution.lean` |
| Comparator configuration | `palomar/TopologicalKelly/comparator.json` |
| Metadata | `palomar/TopologicalKelly/formalization.yaml` |
| Dependency lock | `lake-manifest.json` |
| Toolchain | `lean-toolchain` |
| Axiom audit commands | `scripts/Audit.lean` |

The pinned toolchain is Lean `v4.37.0-rc1`, and Mathlib is pinned to
`31ce06eaadf4a200c0e1407c5f10953cf606b8f8`, matching the reference project.
Transitive dependencies are recorded in the manifest.

The Challenge imports only Mathlib and contains an independent copy of the
primitive definitions. Its thirteen target statements are copied exactly
from the proof library. Its deliberate `sorry` placeholders are not proof
development. The Solution imports the completed source draft and applies
the corresponding declarations. Comparator is configured for those thirteen
targets and the standard permitted axioms `propext`, `Quot.sound`, and
`Classical.choice`.

## Checks performed

From the question directory:

```sh
python3 checks/verify.py
cd lean
python3 scripts/check_package.py
```

The independent graph enumeration passed on 355 hosts, checking 132,707
explicit support-transport pairs and 33,595 host pattern entries. The source
check verifies exact Challenge definitions and statements, scans all library
and Solution files for proof holes or added axioms, checks the deliberate
Challenge hole count, and checks the dependency pins. It does not invoke
Lean or claim elaboration.

Two agents reviewed the mathematical graph-to-count bridge and the Lean
source. Their review and its limits are recorded in
[`docs/source-review.md`](docs/source-review.md). No human review, executed
Lean axiom audit, kernel verification, Comparator success, or Palomar
acceptance is claimed.

## Remaining validation and submission

The following commands are supplied for the next validation stage; they
were not executed for this draft:

```sh
cd lean
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/TopologicalKelly/comparator.json
```

After elaboration, any API or tactic repairs must preserve the mathematical
statements. Regenerate the independent package with
`python3 scripts/sync_package.py`, rerun its source check, and then repeat
the kernel and Comparator checks. Record actual audit results before
changing the formal status. Submit the project root and metadata through
the Palomar submission interface; no external submission was made.

## Exact scope

The target is an explicit Kelly analogue for indexed, leaf-supported
topological subgraphs, including cyclic and disconnected patterns. The
primitive theorem constructs deletion coordinates from degree-one host
labels. Separate source theorems prove support-count invariance under
suppression, the full incidence identity, and the reconstruction formula.
The numerical comparison theorem assumes equal computed card counts.
Interpreting graph-isomorphic decks and grouping labelled types into an
unlabelled type are elementary prose consequences, expressly identified as
such in the manuscript. No claim is made that an entire network is
reconstructible.
