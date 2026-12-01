# Palomar preparation package

**Partial result; source-reviewed, uncompiled Lean draft.** This package has not
been submitted or registered. Lean elaboration, kernel checking, the enforcing
axiom audit, Comparator and independent kernel replay remain pending.

## Submission coordinates

| Field | Value |
| --- | --- |
| Repository | `vltanh/phylogenetics-open-questions` |
| Snapshot branch | `submission/placement-joint-support-20261129` |
| Commit | The immutable 40-character submission-snapshot SHA recorded in the PR; this differs from the research PR head. |
| Project | `hasan2022.1-joint-support/lean` |
| Comparator | `hasan2022.1-joint-support/lean/palomar/JointSupport/comparator.json` |
| Metadata | `hasan2022.1-joint-support/lean/palomar/JointSupport/formalization.yaml` |
| Licence | Repository-root `LICENSE`, Apache-2.0 |

The layout follows `fischer2025-perfect.3-fixing-taxon-extremum`. The independent
Challenge imports only Mathlib and copies the actual finite-source definitions.
Its 26 intentional target placeholders are supplied by corresponding Solution
proofs through the library. All definitions are concrete; `definition_names` is
empty. Pins are Lean `v4.37.0-rc1` and Mathlib
`31ce06eaadf4a200c0e1407c5f10953cf606b8f8`, with a committed dependency manifest.

## Reproduce source and numerical checks

From this question directory:

```sh
python3 checks/verify.py
python3 checks/source_audit.py
python3 checks/build_submission.py --check
```

After intentionally changing the library interfaces, regenerate their literal
copies and metadata with `python3 checks/package.py --interfaces`, review the
changes, and rerun the source audit. Preserve any later independent review notes.
Build the manuscript twice from `docs/` with `pdflatex paper.tex`; render and inspect
its pages. Rebuild the archive after any source or manuscript change.

## Pending machine-verification gates

From `lean/`, with the pinned environment:

```sh
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/JointSupport/comparator.json
```

The comparator permits only `propext`, `Classical.choice`, and `Quot.sound`;
actual transitive dependencies have not been measured. Palomar supplies its
pinned verification tools; local comparator tooling may require installation.
Resolve any failure before describing the draft as machine-verified.

The theorem is the finite-source extension and factor identity. The application
to an arbitrary finite tree is a hand induction, not a typed tree-fold theorem.
Gaussian/CLT interpretation, runtime, index padding/relabeling and the Python
implementation are explicitly outside formal scope. Corrected distances use a
first-order approximation; model fitting and support calibration remain open.

## Isolated submission snapshot and reproducible archive

The research PR changes only this question directory. At audited base commit
`0960bcc7ac47dc7e28b8be676aaefecac5665507`, 209 unrelated Lean files lack the
module header required by Palomar's current repository-wide scan. Selecting a
project path alone does not exclude them. They are not modified by this work.

The snapshot branch above contains only the repository-root `LICENSE` and this
complete question directory, copied byte-for-byte from the reviewed research
commit. Its commit message identifies that source commit; the PR records both
immutable SHAs. Use the snapshot SHA for Palomar. The snapshot has no independent
mathematical changes and is not a branch to merge into `main`.

`submission.tar.gz` contains the same source payload apart from the archive itself
and its external checksum, in repository-relative paths, plus a SHA-256 manifest.
It excludes caches and LaTeX intermediate files. Build and check it with:

```sh
python3 checks/build_submission.py
python3 checks/build_submission.py --check
```

The legacy `python3 checks/package.py --archive` command delegates to the same
builder. The manifest is `submission-manifest.sha256`; the compressed archive
checksum is `submission.tar.gz.sha256`.

Metadata validates against the official v0.4 schema and the current Palomar
source-provenance contract. The manuscript is a formalized source, classical
Bulmer covariance is independently re-proved, and background work is credited.
No original-author endorsement or human review is claimed. Before any external
request, consult the current [Palomar policy](https://github.com/PalomarRegistry/PalomarPolicy/blob/main/CONTRIBUTING.md)
and submission instructions. No external submission or registration was performed.
