# Palomar submission checklist

**Mathematical status: Claimed. Formal status: source-reviewed, uncompiled draft.**

## Download and extract

Download [submission.zip](submission.zip) and its
[archive checksum](submission.zip.sha256). The archive contains this question
directory, including the paper, checks, metadata, and the project in `lean/`.
[SHA256SUMS](SHA256SUMS) lists every payload file except the manifest itself;
the archive checksum also covers that manifest.

```sh
sha256sum -c submission.zip.sha256
python3 -m zipfile -e submission.zip extracted
cd extracted/dossouolory2019-inducibility.8-four-leaf-branching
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

Project path:
`dossouolory2019-inducibility.8-four-leaf-branching/lean`

Metadata:
`palomar/FourLeaf/formalization.yaml`

Comparator configuration:
`palomar/FourLeaf/comparator.json`

The package has sixteen exact targets, including all three inducibility theorems,
two finite bounds, primitive allocation identity, local quartics and equality
constraints, additive deficit, exact complete-tree counts, and ordinary limits.
The Challenge is independent of the proof library; the Solution has the same
statements and definitions by source synchronization.

Before any external submission, execute the following gates in `lean/`:

1. `python3 scripts/sync_targets.py --check`
2. `lake exe cache get` and `lake build`
3. `lake env lean scripts/Audit.lean`
4. `lake env lake comparator --config=palomar/FourLeaf/comparator.json`
5. Validate `formalization.yaml` against the official v0.4 schema.

Review the reported axioms against the permitted set `propext`, `Quot.sound`,
`Classical.choice`. Challenge holes are intentional; library and Solution holes
are not permitted. If elaboration needs repairs, rerun the source synchronization
and compare the manuscript's theorem map before submission.

No build, kernel audit, Comparator, NanoDa run, external submission, registry
acceptance, or independent peer review is asserted by this draft package.
