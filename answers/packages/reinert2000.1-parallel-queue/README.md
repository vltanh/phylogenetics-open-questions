# A sharded A* queue for OMA's final exact alignment

Research draft for [`reinert2000.1`](../../../questions/reinert2000.1.json).
A C++17/OpenMP implementation runs the exact, unrestricted final alignment
of the complete sequences with OMA's weighted quasi-natural gaps. Each
worker owns a heap and a label table. A rank tie breaker lets the workers
expand whole batches without re-expanding states. The proof gives the same
score, traceback and explored states for every shard partition and for
serial A* with the same tie rules.

- [Draft TeX](docs/paper.tex) and [PDF](docs/paper.pdf).
- [Parallel solver](checks/parallel_oma.cpp), [FASTA adapter](checks/finish_oma.py),
  [independent check](checks/verify.py), [recorded replay](checks/results.json)
  and [benchmark](checks/benchmark.py) with [recorded timings](checks/benchmark.json).
- [Draft Lean](lean/OmaParallel/Main.lean) with ten explicit proof obligations.
  [Standalone Palomar source](palomar-source.zip) pins Lean
  `v4.37.0-rc1` and Mathlib
  `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. Lean and Comparator
  compilation were deferred.

The adapter takes FASTA from a DCA or OMA iteration as the incumbent.
It strips its gaps to recover the original strings and uses its alignment
score as an upper bound. The final search may change every column and
cross every previous cut. Use the same integer score matrix and fixed
pair weights as the earlier OMA pass. For an unweighted run omit
`--weights`. If already using the historical library to select weights,
supply the realized values in FASTA row order. The replacement runs as
an external final pass. The original OMA binary and its LEDA build
remain separate.

From this directory, use a C++17 compiler with OpenMP, Python 3.10+ and
a writable build directory. The recorded run used GCC 16.2.

```sh
build_dir="$HOME/.local/state/agent-scratch/oma-parallel"
mkdir -p "$build_dir"
g++ -std=c++17 -O3 -fopenmp -Wall -Wextra -Werror \
  checks/parallel_oma.cpp -o "$build_dir/parallel_oma"
python3 -B checks/finish_oma.py "$build_dir/parallel_oma" 4 \
  incumbent.fa oma.cost --weights pair-weights.txt > exact.fa
python3 -B checks/verify.py "$build_dir/parallel_oma" "$build_dir/checks"
python3 -B checks/benchmark.py "$build_dir/parallel_oma"
```

The `oma.cost` file starts with the opening surcharge, followed by
symbol-pair cost triples. Gap is `-`. The numeric pair weights are
ordered `(1,2), (1,3), …, (2,3), …`. Raw solver input consists of
the row count, opening surcharge and alphabet, a full square cost
matrix in gap-first alphabet order, all sequences (`-` for an empty
row), and the same ordered weights. It optionally takes a file of
unsigned column masks. The first row corresponds to the least
significant bit. For `--stdin-incumbent` append the masks directly
after the weight list. The two synthetic timing cases expose broad
and width-one frontiers. The timing file separates search time from
preparation time.

The [OMA 0.98 source archive](https://wwww.cebitec.uni-bielefeld.de/bibiserv.cebitec.uni-bielefeld.de/applications/oma/resources/downloads/oma-0.98-src.tar.gz)
has SHA-256 `1e254fd64c9278231cca0e745bd11b4182c37301f98acb5835f7d6e417465fe0`.
The checker accepts it via `--archive` and replays the archived
score table and four sequence/score file pairs. The solver requires
no historical library to build.

Reinert, Stoye and Will posed the question and designed OMA.
The-Anh Vu-Le directed the work. OpenAI Codex developed and tested
the final-pass replacement and drafted the proof and Lean statements.
