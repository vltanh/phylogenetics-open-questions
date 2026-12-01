# Palomar package handoff

This directory is prepared for submission validation. It has not been submitted externally.

## Paths

- Project path: `maiolo2018.1-certified-length-search/lean`
- Challenge module: `PIPLength.Challenge`
- Solution module: `PIPLength.Solution`
- Comparator configuration: `lean/palomar/PIPLength/comparator.json`
- Metadata: `lean/palomar/PIPLength/formalization.yaml`
- Independent statement list: `lean/scripts/targets.json`
- Paper: `docs/paper.pdf`, with source `docs/paper.tex`

The Challenge imports the theorem-free `PIPLength.Defs` and `PIPLength.AggregationDefs` modules through the latter. The Solution imports the proof library and proves identical target statements. Only the intentional Challenge holes use `sorry`.

## Reproduce executed checks

From this directory:

```sh
python3 checks/verify.py
python3 checks/independent_pruning.py
python3 lean/scripts/sync_package.py --check
python3 lean/scripts/check_sources.py
python3 checks/build_submission.py --check
```

The optional numerical diagnostic requires `mpmath`. Static schema validation requires `PyYAML` and `jsonschema`; the solver and exact combinatorial checker use the Python standard library.

## Reproduce the formal validation

The maintainer can run, from `lean/`:

```sh
lake build
lake env lean scripts/Audit.lean
PATH="$(lean --print-prefix)/bin:$PATH" lake env lake comparator --config=palomar/PIPLength/comparator.json
```

Lean and Mathlib are pinned to `v4.37.0-rc1`; the manifest pins Mathlib to `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. Comparator is configured to permit only `propext`, `Classical.choice`, and `Quot.sound`, with NanoDa enabled. The pinned build, both Comparator kernels and the 593-declaration dependency audit passed locally.

Human statement and novelty review remain outstanding. The metadata records agent review and AI authorship transparently. It does not claim author endorsement from the original PIP researchers.

## Rebuild deliverables

```sh
python3 lean/scripts/sync_package.py
python3 lean/scripts/write_metadata.py
tectonic --keep-logs -o docs docs/paper.tex
python3 checks/build_submission.py
```

Inspect the rebuilt PDF before use. The archive includes a path-preserving copy of this question directory, its `SHA256SUMS`, and all source deliverables. The archive checksum is stored in `submission.sha256`; the archive excludes itself, that outer checksum, caches, and LaTeX intermediates. A Git revision is supplied by the publishing PR rather than invented in this handoff.
