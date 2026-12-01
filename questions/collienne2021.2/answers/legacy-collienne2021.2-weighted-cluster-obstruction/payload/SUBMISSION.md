# Palomar submission handoff

**Question status: Partial. Formal status: source-reviewed, uncompiled draft.**

The manuscript is `docs/paper.pdf`; its source is `docs/paper.tex`.
The standalone Lean project is `lean/`, with 16 independent Challenge/Solution
targets, comparator configuration, pinned dependencies and v0.4 metadata.

See [the detailed submission instructions](lean/palomar/WeightedCluster/SUBMISSION.md)
for the remaining formal execution gates. No Lean compilation, kernel verification,
Comparator/NanoDa run or external Palomar submission has been performed.

The reproducible handoff archive is `submission/palomar-package.zip`.
`submission/SHA256SUMS` records the SHA-256 of every archived source file;
`submission/palomar-package.zip.sha256` records the archive digest.
Run `python3 checks/package.py` from this directory to regenerate the archive.
