# Exact quartet recovery by QFM on small trees

This draft gives a partial answer to `warnow2017.12`. The published
(s-v) QFM algorithm recovers each unrooted binary tree on three to seventeen
taxa from its full quartet set. The result allows all published tie choices, including any
strictly improving tied rollback prefix. A six-taxon caterpillar has a
strict single-transfer trap that QFM escapes through its full pass.

The [paper](docs/paper.pdf) and its [TeX source](docs/paper.tex) give the
pass argument, product multiplicity invariant and exhaustive check. See
[prior work](docs/PRIOR_WORK.md) and [credits](docs/CREDITS.md).

## Replay the finite checks

Run the following from this package with a C++17 compiler and Python 3.10
or later. Use a writable scratch directory for the compiled executable.

```sh
c++ -O3 -std=c++17 -Wall -Wextra -Werror checks/exact.cpp -o /path/to/scratch/qfm-check
/path/to/scratch/qfm-check 5 17
python3 checks/reference.py 12 --start 5
```

The C++ rows give the current leaf count, rooted shapes, shape and mass
assignments, feasible nonedge cuts up to reversing the sides, and
nonedge cuts with no immediate gain. A stalled pass at such a cut causes
the program to print the instance and move sequence and return failure.
The Python code independently evaluates the original quartet score on
each tested cut. The included [output](checks/results17.txt) summarizes the primary check.

## Formalization status

The standalone [Lean package](lean) pins Lean 4 and Mathlib. The three theorem
proofs and the worked example remain draft `sorry` placeholders in
[Main.lean](lean/QfmExact/Main.lean). The main missing work is a Lean replay
of the shape, weight and pass enumeration and the graph-to-split
restriction and gluing proofs. The `palomar/QfmExact/` directory contains
a standalone Challenge, matching Solution source and metadata. Lean
compilation and Comparator replay were deferred.
