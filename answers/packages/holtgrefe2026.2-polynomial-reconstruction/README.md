# Optimal query order for semi-directed network reconstruction

For binary semi-directed networks of level at most two, exact quarnets
give worst-case adaptive query complexity $\Theta(n\log n)$. The same
order holds at level at most three with exact quinnets. The deterministic
algorithm runs in polynomial time. Its input consists of the leaf labels
and an exact restriction oracle under the conventions of Holtgrefe,
Huber, van Iersel and Moulton. The information bound already applies
to binary trees.

The [manuscript](docs/paper.pdf) and [TeX](docs/paper.tex) give the
argument for catalogue question `holtgrefe2026.2`. The [proof map](docs/FORMALIZATION.md)
explains what Lean checks. [Source notes](docs/RESEARCH.md) identify
the graph theorems used in the argument.

## Reconstruction

The algorithm maintains the full mixed graph on a growing prefix of
leaves. It locates an incoming leaf by searching the tree of blobs and
the orders of the leaves along generator sides. A rank test detects a
change of generator. When several blobs merge, the algorithm reconstructs
their replacement from one representative per boundary direction.
The total number of ports involved in these rebuilds is linear because
the level bounds how often each unit of degree can move to higher rank.

```sh
python3 -B reconstruct.py examples/two-blobs.json
python3 -B checks/verify.py
python3 -B checks/generators.py
python3 -B checks/exposure.py
python3 -B checks/sync_palomar.py --check
```

The example's `source` mixed graph supplies a synthetic oracle. Its
`blob_tree` is a test fixture. The command reads labels and exact
restrictions from the oracle and computes the tree during reconstruction.
For stored answers supply `level`, `taxa` and `oracle_records` instead.
Each record gives a `leaves` dictionary and `edges` stored as
`[endpoint, endpoint, directed]`, with the tail first on a directed edge.
Include an answer for each queried subset. The output gives the
recovered network, the number of distinct oracle requests and the
number of candidate comparison simulations.

The Python programs use only the standard library. The query model
charges calls to the oracle. Generating answers from a full test graph
can take longer than processing them, especially when a path crosses
many blobs. The tests exercise exact inputs and do not assess estimation
from noisy sequence data.

## Verification

From [lean/](lean/) use the pinned toolchain and dependencies.

```sh
lake build
lake env lean scripts/Audit.lean
python3 -B ../checks/comparator.py
```

The [Comparator configuration](lean/palomar/BlobReconstruction/comparator.json)
pairs [Challenge](lean/palomar/BlobReconstruction/Challenge.lean)
with [Solution](lean/palomar/BlobReconstruction/Solution.lean).
The audit checks library and Solution declarations against the standard
axioms. The finite proofs cover directed path unions on excellent cycles, the rank criterion under explicit cycle
exposure hypotheses, mixed-edge suppression, adaptive search given
the stated local probes, the cost of a degree and rank trace, and
decision-tree capacity. Graph restriction, survival of terminals during
suppression, the interpretation of the probes, algorithmic running time
and the randomized lower bound are manuscript arguments.

The [standalone source archive](submission/palomar-submission.tar.gz)
and [checksum](submission/SHA256SUMS) accompany the source.

Use `python3 -B checks/package_submission.py` at the package root to compare the archive with the source.
