# Palomar preparation

**Result: Partial. Lean: source-reviewed, uncompiled draft.** This package has
not been submitted to Palomar. The following execution gates remain pending:
Lean elaboration/build, kernel checking, enforcing axiom audit, Comparator, and
independent kernel replay. Preparation is not registry acceptance.

## Submission coordinates

| Field | Value |
| --- | --- |
| Repository | `vltanh/phylogenetics-open-questions` |
| Snapshot branch | `submission/placement-adcl-swaps-20261129` |
| Commit | The immutable 40-character submission-snapshot SHA recorded in the PR; this differs from the research PR head. |
| Project | `matsen2013-closest-leaf.2-tree-swap-scores/lean` |
| Comparator | `matsen2013-closest-leaf.2-tree-swap-scores/lean/palomar/TreeSwap/comparator.json` |
| Metadata | `matsen2013-closest-leaf.2-tree-swap-scores/lean/palomar/TreeSwap/formalization.yaml` |
| Licence | Repository-root `LICENSE`, Apache-2.0 |

The Challenge imports only Mathlib and copies the statement definitions. Eleven
targets describe the exact formal scope. The Solution imports the proof library;
its declarations must have exactly the Challenge types. Dependency pins match
the Fischer reference project: Lean `v4.37.0-rc1`, Mathlib commit
`31ce06eaadf4a200c0e1407c5f10953cf606b8f8`, and its committed dependency closure.

## Reproduce source and numerical checks

From this question directory:

```sh
python3 checks/verify.py
python3 checks/source_audit.py
python3 lean/scripts/sync_challenge_defs.py --check
python3 checks/build_submission.py --check
```

Build the manuscript from `docs/` with `latexmk -pdf paper.tex`. After any source
or manuscript change, rebuild the archive with `python3 checks/build_submission.py`.
The archive includes the full question directory and the root licence, with
repository-relative paths. Its manifest lists every source payload checksum;
the separate archive checksum covers the compressed bytes. It intentionally
contains no build cache or dependency binaries.

## Pending machine-verification gates

From `lean/`, in an environment with the pinned toolchain:

```sh
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/TreeSwap/comparator.json
```

Resolve any elaboration or verification failure before describing the draft as
machine-verified. Palomar's own verifier supplies its pinned comparator and
independent kernel tools; local comparator tooling may need to be installed.
The comparator permits only `propext`, `Classical.choice`, and `Quot.sound`.

The ordinary-tree certificate construction, asymptotic operation count, and
Python implementation are expressly outside the formal scope. This distinction
must remain visible in any submission abstract and review.

Requirements checked against the official
[submission guide](https://palomar-registry.org/how-to-submit) and
[Palomar policy](https://github.com/PalomarRegistry/PalomarPolicy/blob/main/CONTRIBUTING.md)
on November 29, 2026. A responsible human maintainer chooses whether to submit;
no authorization declaration or external registry action has been made here.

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
