# Parallel offspring evaluation with ordered acceptance in MSAbyGA

[Paper PDF](docs/paper.pdf) · [TeX source](docs/paper.tex) · [Standalone Palomar archive](submission/source.tar.gz)

The coordinator accepts the first distinct offspring in attempt order. It can score all proposals in a batch concurrently, while reproducing the serial population and exact logical stopping attempt for the same indexed random tape. A batch of size at most $B$ can evaluate at most $B-1$ extra attempts. The scheduler applies to any deterministic attempt routine with a frozen parent pool.

The included sample uses one- and two-cut crossover, roulette parent choice and local profile dynamic programming. It uses an integer sum-of-pairs scoring matrix for reproducible checks. Its median time on one 96-parent synthetic generation fell from 0.900 seconds with serial evaluation to 0.425 seconds with eight workers, a 2.12× speedup. The speed benchmark covers this implementation and fixture. Testing the historical binary and the BAliBASE results remains open.

Run the reference checks with Python 3.10 or later.

```sh
python checks/verify.py
python checks/verify.py --benchmark
```

Provide a JSON array of aligned matrices to run the example search from a starting population. `[["A-B", "-AB"], ["AB-", "-AB"], ["AB", "AB"]]` gives three alignments of the same two rows. All matrices must preserve the same sequence and row order. The output gives the ordered population and the counts of consumed and evaluated attempts for each generation.

```sh
python checks/ordered_ga.py parents.json --workers 4 --batch-size 16 --generations 5
```

The archive includes the pinned Lean and Mathlib versions. Seven proofs are unfinished, and Lean compilation was deferred. [Credits and proof scope](docs/CREDITS.md)
