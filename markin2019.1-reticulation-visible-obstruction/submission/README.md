# Palomar source package

Status: **Partial; source-reviewed Lean draft, uncompiled**. The package does not
claim kernel verification, Comparator acceptance, Palomar submission, or registration.

## Public snapshot

The pull request links an immutable, standalone submission commit in the same
GitHub repository. That commit contains this question's files and the repository
licence at its root. Use these paths for that standalone commit:

| Field | Value |
| --- | --- |
| Repository | `vltanh/phylogenetics-open-questions` |
| Commit | Full 40-character standalone snapshot SHA linked in the pull request |
| Project path | `lean` |
| Comparator configuration | `lean/palomar/VisibleObstruction/comparator.json` |
| Formalization metadata | `lean/palomar/VisibleObstruction/formalization.yaml` |

The research PR itself adds only `markin2019.1-reticulation-visible-obstruction/`.
The standalone snapshot avoids changing unrelated research directories: at the
audited baseline, 209 older Lean files in the full repository lacked the module
headers required by the current [Palomar source policy](https://palomar-registry.org/how-to-submit).
The root Apache-2.0 licence is copied unchanged from the research repository.

## Reproduce and inspect

From this directory:

```bash
python3 -B checks/build_submission.py
python3 -B checks/build_submission.py --check
sha256sum --check submission/SHA256SUMS
```

`source.tar.gz` contains all deliverable sources, the paper PDF, pinned Lean
configuration, and this guide, with paths relative to this directory. It excludes
its own generated archive and checksums, caches, and compilation output.
The archive is deterministic; its separate SHA-256 file and per-file manifest
are regenerated from the current bytes. The builder verifies every member
against the source, without running Lean.

For later kernel verification, follow the project README's Lean and Comparator
commands. No local build or registry submission has been performed. Human
review of the mathematical claims and authorship metadata remains appropriate
before registration.
