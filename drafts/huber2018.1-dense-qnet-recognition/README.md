# Optimal dense undirected qnet recognition

Question [`huber2018.1`](https://doi.org/10.1007/s11538-018-0450-2), posed in 2018:
can the `O(n^5)` bound for recognizing a minimally dense set of undirected,
binary level-1 quarnets be improved?

## Result

The [paper](docs/paper.pdf) gives a complete **`O(n^4)` recognition and
reconstruction algorithm**, with triangles retained. It accepts exactly the
compatible dense tables and constructs the unique network. The matching
query lower bound is `C(n,4)` for deterministic algorithms when `n >= 5`, and
`(1-2 delta) C(n,4)` expected queries for randomized error at most `delta < 1/2`.

The actual solver is [`checks/recognize.py`](checks/recognize.py). It recovers the
tree of blobs from anchored cluster tests, adds triangle flags and circular
orders, and compares every input quarnet with a constant-time median/port
description of the candidate's restriction. It outputs the literal cactus edge
list or a rejection explanation for tables on at least four taxa. The
recognition problem on two or three taxa has an empty table and is always
compatible. The RAM algorithm makes a linear number of operations in the
number of records, using `O(n^2)` auxiliary space beyond the stored table.
The Python implementation uses dictionaries for indexed lookup.

This addresses recognition, not closure on arbitrary incomplete input, noisy
maximum compatibility, or semi-directed orientation inference. The method
credits earlier anchored quartet reconstruction and classical cluster/order
ideas; no exhaustive worldwide novelty assessment is claimed.

## Proof status and exact formal coverage

All new numbered mathematical results in the paper have matching Lean source
statements. The finite objects are explicit decorated hierarchies: the proofs
recover clusters from separating triples, recover actual port-label endpoint and
rank permutations, classify genuine four-median arrays, assemble the candidate,
and prove equality of every emitted qnet after reconstruction. The recognition
completeness theorem uses this concrete inverse composition. The query proofs
cover adaptive deterministic traces and finite weighted randomized decision trees.

The correspondence between those coordinates and literal graph restrictions is
**published background**, from Huber et al., proof of Theorem 2, Claims 1–3 and
the four-type median analysis (author manuscript pp. 8–12). It is explicitly
cited in the paper and metadata. Raw graph paths, extraction of the coordinate
observations from raw input, the RAM cost model, and the Python program itself
are not kernel-formalized. The new coordinate assembly is proved, rather than
assumed as a reconstruction oracle. See [SUBMISSION.md](SUBMISSION.md) for the
precise handoff and [RESEARCH.md](RESEARCH.md) for the selection/review record.

The pinned Lean build, enforcing audit, and sandboxed Comparator with Lean's
default kernel accepted all 21 paired theorem statements. The axiom audit
covered 668 library and Solution declarations and reported only the permitted
standard axioms. NanoDa was disabled in the local Comparator run.

## Reproduce

The solver and exhaustive graph checks use only Python's standard library.
The package audit additionally uses the versions in `checks/requirements.txt`.

```bash
python checks/recognize.py checks/example.json
python checks/verify.py
python checks/verify.py --all-five-taxon-tables
python checks/check_package.py
```

The graph checker independently enumerates all simple paths and performs the
source's suppression operations, without using the production median codec.
Validation completed:

- All **3,657** binary cactus networks on 4–6 taxa and **52,725** literal quartet
  restrictions; every source network was correctly reconstructed.
- All **759,375** dense five-taxon tables, compared with the exhaustive list
  of **192** compatible graph profiles.
- **5,070** mutated tables compared with the complete compatible-profile
  catalogues on 4–6 taxa. Some mutations are compatible and are correctly accepted.

The corresponding numbers of distinct profiles are 15, 192, and 3,450, matching
the literal network census. Small-instance checking supports the mathematical argument;
it is not an exhaustive verification for arbitrary taxon counts.

To reproduce the pinned build and audit:

```bash
cd lean
lake build
lake env lean scripts/Audit.lean
```

Use `lean/palomar/DenseQnet/comparator.json` with the standard Palomar comparator
environment. Its Challenge imports only Mathlib and contains copied independent
definitions. Its intended theorem holes are confined to that Challenge. The
Solution carries the same definitions, statements, and proofs as the library.
The v0.4 metadata records the verified scope.

## Selection and prior-art stop

The initial level-two multi-blob circularity candidate was stopped after finding
a [September 2026 public all-level NANUQ claim](https://github.com/Sodelin/Work-on-Samuel-Alexander-Research-/tree/cba23504ec7c63936ab60e5c3beb65d296c2e9c5/research/nanuq-all-level-2026-09-29).
That unreviewed package states that it already covers the selected circularity
question and the level-three extension. The paper records the exact source and
its formalization boundary. This package instead prioritizes the older 2018
recognition question. The relevant literature was searched on 2026-11-29.

AI disclosure: OpenAI Codex agents developed the argument, code and manuscript
under the maintainer's direction and performed internal mathematical/source
review. The development follows the repository's fixing-taxon-extremum layout.
