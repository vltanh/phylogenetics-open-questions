# Parallel offspring evaluation with ordered acceptance in MSAbyGA

[Paper PDF](docs/paper.pdf) · [TeX source](docs/paper.tex) · [Standalone Palomar archive](submission/source.tar.gz)

The coordinator accepts the first distinct offspring in attempt order. It can score all proposals in a batch concurrently, while reproducing the serial population and exact logical stopping attempt for the same indexed random tape. A batch of size at most $B$ can evaluate at most $B-1$ extra attempts. The scheduler applies to any deterministic attempt routine with a frozen parent pool.

The sample uses one- and two-cut crossover, roulette parent choice and local profile dynamic programming with an integer linear-gap sum-of-pairs score. On the synthetic benchmark, median time was 0.918 seconds for serial evaluation and 0.437 seconds with eight workers. Both runs committed the same ordered population at the same logical stopping attempt. The original executable and its BAliBASE performance remain outside the benchmark.

Run the reference checks with Python 3.10 or later.

```sh
python checks/verify.py
python checks/verify.py --benchmark
```

Provide a JSON array of aligned matrices to run the example search from a starting population. `[["A-B", "-AB"], ["AB-", "-AB"], ["AB", "AB"]]` gives three alignments of the same two rows. All matrices must preserve the same sequence and row order. The output gives the ordered population and the counts of consumed and evaluated attempts for each generation.

```sh
python checks/ordered_ga.py parents.json --workers 4 --batch-size 16 --generations 5
```

Lean verifies the exact first appearances and stopping attempt, batch replay and its tight work bound, trajectory congruence, the finite worker load bound, and preservation of ungapped rows at a shared cut. From the bundled `lean/` directory, run `lake build` and `lake env lean scripts/Audit.lean`. [Credits and proof scope](docs/CREDITS.md) · [Comparator](lean/palomar/OrderedParallelGA/comparator.json) · [Archive checksum](submission/SHA256SUMS)
