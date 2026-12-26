# Parallel weighted internode distances without worker-local matrices

Liu and Warnow ask how to parallelize the
[wASTRID matrix calculation](../../../questions/liu2023-weighted.8.json).
The manuscript gives a shared-memory algorithm for the exact
pairwise-deletion mean on nonnegative weighted gene trees, including
per-locus diameter normalization. For trees of size linear in their
leaf counts, the sharded algorithm takes
`O((n² + Σ_g m_g²)/P)` arithmetic time on `1 ≤ P ≤ n` processors and
`O(n² + Σ_g m_g)` words.

- [Manuscript](docs/paper.pdf) and [TeX source](docs/paper.tex)
- [Primary sources and weight conventions](RESEARCH.md)
- [C++20 kernel](checks/row_parallel.hpp), [Floyd–Warshall oracle](checks/verify.cpp),
  [rational weighted replay](checks/check_exact_rows.py) and
  [ordered-index and shard scheduling checks](checks/check_shards.py)
- [Lean proof scope](lean/palomar/RowParallel/formalization.yaml),
  [kernel axiom audit](lean/scripts/Audit.lean) and
  [standalone source archive](submission.zip)

The C++ kernel accepts metricized adjacency lists and processes intact rows.
Its floating-point model requires finite nonnegative edge weights, finite
nonnegative scales and finite intermediate path sums and row accumulations.
A positive diameter divides each contribution directly. The timing table
records synthetic intact-row measurements from the PR prototype. The
manuscript specifies the parallel incidence index and sharded schedule.

The Lean package proves exact reduction of shard statistics conditional on
traversal correctness, the diameter-endpoint deduction from the four-point
inequality, and the bucket-load, shard-count and scheduling inequalities.
The manuscript proves traversal correctness and the parallel algorithm's
time and space bounds. Lean is pinned to `leanprover/lean4:v4.37.0-rc1`
with Mathlib at `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`.

Run the executable checks from the package directory. The last command
runs the timing fixture at the chosen worker count.

```sh
c++ -std=c++20 -O3 -Wall -Wextra -pedantic -pthread checks/verify.cpp -o verify-row
./verify-row
python3 checks/check_shards.py
python3 checks/check_exact_rows.py
./verify-row 1600 100 16 balanced
```
