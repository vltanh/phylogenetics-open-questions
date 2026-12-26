# A boundary-only local alignment ablation for ProbCons

This draft addresses [probcons.1](../../../questions/probcons.1.json). A free-boundary wrapper gives prefixes and suffixes independent background emissions and retains the same core match, insertion, and transition weights. The forward–backward recurrence exactly recovers the global conditional model when the start and end are fixed. Both variants supply the same posterior interface to the ProbCons 1.12 multiple-alignment pipeline.

The paired experiment covers all 49 BAliBASE 3.0 RV40 families in both the single- and double-insertion-pair models. With one insertion-state pair, mean SP/TC rise from 88.31/49.10 to 91.87/60.69. With two insertion-state pairs, they rise from 89.89/53.16 to 91.59/58.22. Some families score lower in the local mode. The comparison tests one free-boundary rule with fixed parameters. The original 12-family BAliBASE 2.01 Reference 4 collection remains unevaluated in this ablation.

- [TeX](docs/paper.tex) and [PDF](docs/paper.pdf)
- [Per-family scores](benchmark/scores.csv) and [reproduction runner](benchmark/run.py)
- [Exact rational checks and paired summaries](checks/verify.py)
- [Lean status](LEAN.md), [standalone Palomar archive](palomar-source.zip) and [SHA-256](palomar-source.zip.sha256)

Run the quick checks from this package with `python3 checks/verify.py`. Reproduce the experiment with Python 3.12 or later, GCC and G++, and the Expat headers and library. Use a fresh disk-backed scratch directory by supplying its path as the first argument to `python3 benchmark/run.py SCRATCH paired-scores.csv`. The runner fetches the archives from their pinned URLs, checks SHA-256, builds the four arms, checks the fixed-boundary kernel against native ProbCons on small words, and aligns and scores all 49 families. The recorded run used GCC/G++ 16.2.1 and Expat 2.10.0. Benchmark jobs can run concurrently using `--jobs`.

Do, Mahabhashyam, Brudno and Batzoglou posed the question. The-Anh Vu-Le directed the research with OpenAI Codex assistance. A separate Codex agent independently checked the recurrence and experiment design.
