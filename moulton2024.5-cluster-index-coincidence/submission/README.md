# Palomar submission package

- **Question:** `moulton2024.5`
- **Status:** Partial
- **Formal status:** source-reviewed Lean proof draft, uncompiled
- **External submission:** not made

The package follows the independent Challenge/Solution structure of
`fischer2025-perfect.3-fixing-taxon-extremum`. It is prepared for downstream
verification and submission; it is not a record of Palomar acceptance.

## Contents

- `source.tar.gz`: the complete question directory, including the paper PDF and
  source, proof library, independent statements, matching Solution, exact
  recognizer, verification scripts, audits, and manifest.
- `MANIFEST.json`: a sorted list of source-file paths, lengths, and SHA-256
  digests. The archive includes this manifest. Its own entry is excluded to avoid
  a self-referential digest.
- `SHA256SUMS`: digests of the manifest and archive. The archive and this checksum
  file are not recursively included in the archive.

All paths in the archive begin with
`moulton2024.5-cluster-index-coincidence/`. Tar and gzip timestamps and tar owner
fields are normalized. The archive omits build products, caches, and TeX
auxiliary files; it includes the reviewed PDF. Regenerate with
`python checks/package.py` from the question directory.

## Reproduce the completed source checks

Python 3 is sufficient for the rational recognizer and exhaustive checks. The
source/interface and schema audit additionally requires PyYAML and jsonschema.

```sh
python checks/verify.py
python checks/recognize.py checks/cancellation.json
python checks/source_audit.py
python checks/package.py
```

The checked result counts and explicit verification boundaries are recorded in
`VERIFICATION.md`. `checks/sync_interfaces.py` regenerates Challenge, Solution,
and comparator configuration from the canonical definitions and target list;
run it only when editing the source, then rerun the source audit and packager.

## Downstream Lean and Palomar checks

The following steps are **prepared but unexecuted**. In the extracted `lean`
directory, install the pinned toolchain and restore the pinned dependencies,
then run:

```sh
lake build
lake env lean scripts/Audit.lean
```

The default build includes the proof library and the two independent Palomar
modules. Deliberate Challenge placeholders are expected; they must not be used
as evidence for Solution. The enforcing audit examines the real proof library
and Solution and permits only `propext`, `Classical.choice`, and `Quot.sound`.

Supply these files to the Palomar Comparator workflow supported by the target
installation:

| Role | Path relative to `lean/` |
| --- | --- |
| Independent statements | `palomar/ClusterCoincidence/Challenge.lean` |
| Matching proof module | `palomar/ClusterCoincidence/Solution.lean` |
| Comparator configuration | `palomar/ClusterCoincidence/comparator.json` |
| Submission metadata | `palomar/ClusterCoincidence/formalization.yaml` |

The configuration names all **52 theorem targets** and **35 copied definitions**
and enables NanoDa. Challenge imports only Mathlib and contains a literal copy
of the mathematical definitions. Solution imports the proof library and does
not import Challenge. The modules deliberately declare corresponding names in
separate environments; do not create a third file importing both together.
Run Comparator and NanoDa before treating the package as formally verified.

Metadata conforms to formalization.yaml v0.4 and records AI assistance,
agent review, source alignment, the uncompiled status, and credited prior
binary-tree and finite Markov-chain results. Submission should preserve the
Partial label: the rank-three fixed-weight subproblem is characterized, while
higher-rank systems outside the one-source class and further index pairs remain open.
