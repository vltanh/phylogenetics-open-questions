# Parallel weighted internode distances without worker-local matrices

This draft addresses [liu2023-weighted.8](../../../questions/liu2023-weighted.8.json)
from Baqiao Liu and Tandy Warnow’s 2023 paper. It computes the same
pairwise-deletion mean from nonnegative weighted gene trees, including
diameter normalization. For trees of size linear in their leaf count,
the sharded algorithm takes (O((n^2+\sum_g m_g^2)/P)) arithmetic time on
(1\le P\le n) processors and (O(n^2+\sum_g m_g)) words.

- [Manuscript](docs/paper.pdf) and [TeX source](docs/paper.tex).
- [Research notes](RESEARCH.md) on the exact source question, previous implementations and scope.
- [C++20 kernel](checks/row_parallel.hpp), [independent matrix oracle](checks/verify.cpp)
  and [shard scheduling check](checks/check_shards.py).
- [Uncompiled Lean statements](lean/RowParallel/Main.lean) and
  [standalone Palomar source](submission.zip). Lean is pinned to
  `leanprover/lean4:v4.37.0-rc1` with Mathlib at
  `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`.
  All six declarations have unfinished proofs, listed in the
  [metadata](lean/palomar/RowParallel/formalization.yaml).

From this directory, build the finite check using a C++20 compiler.
The last command runs the timing fixture. The timing results in the
paper used GCC 16.2.1 and an AMD Ryzen 9 9955HX3D with threads pinned
to the same 16 physical cores.

```sh
c++ -std=c++20 -O3 -Wall -Wextra -pedantic -pthread checks/verify.cpp -o verify-row
./verify-row
python3 checks/check_shards.py
./verify-row 1600 100 16 balanced
```

The C++ kernel accepts metricized adjacency lists and implements intact
rows. Its floating-point precondition is finite weights, scales and
intermediate results. The paper specifies a parallel incidence index and bounded groups
of loci for heavily loaded rows. The reported timings compare the C++
prototype across its own thread counts using synthetic inputs. A
comparison against the distributed wASTRID executable or full integration
with its input, imputation and FastME stages is outside the benchmark.

Baqiao Liu and Tandy Warnow posed the question. OpenAI Codex developed
the result, manuscript, checks and Lean draft under vltanh’s research
direction.
