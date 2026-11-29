# Palomar submission handoff

## Submission identity

- Question: `huber2018.1`, **Quarnet inference rules for level-1 networks** (2018), DOI `10.1007/s11538-018-0450-2`.
- Result: optimal dense undirected level-one qnet recognition in `O(n^4)` time; complete finite coordinate inverse; deterministic and randomized query lower bounds.
- Repository branch: `research/tob-dense-qnets-20261129`.
- Directory: `huber2018.1-dense-qnet-recognition`.
- Proposed manuscript: `docs/paper.pdf` and `docs/paper.tex`.
- Metadata: `lean/palomar/DenseQnet/formalization.yaml`, schema v0.4.
- Comparator configuration: `lean/palomar/DenseQnet/comparator.json`.
- Main formal targets: `reconstruction_serialization`, `recognition_complete`, `recognition_sound`, `randomized_distinct_query_lower_bound`.

Use the PR's immutable head commit when registering this package. The package
contains the full substantive development, not a wrapper around another repository.

## Exact review status

Every new numbered mathematical result in the paper has matching source proof
statements. The model is the explicit finite decorated hierarchy; actual medians,
ports, endpoint scans, ranks and candidate serialization are defined in Lean.
The raw graph interpretation uses Huber et al.'s published Theorem 2 proof,
Claims 1–3 and four-median case analysis, manuscript pp. 8–12. That background
is cited in the manuscript and metadata rather than inserted as an axiom.
The complexity argument and Python runtime are not formally program-verified.

The five source modules and independent Solution have no admitted proofs or
custom axioms. The Challenge is independent, imports only Mathlib, and has the
same definitions and statement headers with deliberate proof holes. The Solution
also imports only Mathlib and contains complete copied proof bodies. Their source
synchronization is reproducibly checked.

Source review and executable checks are complete. Lean compilation, kernel
replay, `#print axioms`, Comparator and NanoDa execution have **not** been run,
following the requested no-compilation workflow. The axiom audit and comparator
files are prepared, not evidence that those tools passed. No Palomar registration
or acceptance has occurred.

## Reproduction and later kernel checks

From this directory:

```bash
python checks/check_package.py
python checks/verify.py --all-five-taxon-tables
python checks/recognize.py checks/example.json
```

The pinned Lean version is `leanprover/lean4:v4.37.0-rc1`. Mathlib and all
transitive dependencies have immutable revisions in `lean/lake-manifest.json`.
If a later reviewer elects to execute the deferred formal checks:

```bash
cd lean
lake build
lake env lean scripts/Audit.lean
```

Then run the standard Palomar Comparator/NanoDa workflow on
`palomar/DenseQnet/comparator.json`. Only the standard permitted dependencies
`propext`, `Quot.sound`, and `Classical.choice` are allowed. The exact runtime
axiom dependency lists must be taken from that later audit.

The directory includes its Apache-2.0 license, prior-art selection record, exact
example, exhaustive check counts, and an offline copy of the official metadata
schema for reproducible validation.
