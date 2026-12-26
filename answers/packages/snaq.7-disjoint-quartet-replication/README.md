# Sharp dependence of taxon-disjoint quartet scores

**Status: Partial.** This advances `snaq.7` (Solís-Lemus–Ané, 2016) by determining
the sharp worst-case variance inflation among taxon-disjoint quartet scores.
Choosing the number of hybridizations remains open here.

For any number `m ≥ 2` of pairwise taxon-disjoint quartets, any nondegenerate
tree-quartet law, and any nonconstant score on the three topologies, finite positive
binary MSC species trees can make the scores almost identical. For nonnegative
weights, writing `W = sum w_i` and `S = sum w_i²`, the inflation relative to
independent quartet scores has supremum **W²/S**. No finite positive tree attains
the supremum when at least two weights are positive. With equal weights it is
**m**, and the effective number of quartet observations has infimum **one**.

Four isolation stems of length `T` attain at least `1 − 12 exp(−T)` times the
supremum, uniformly in `m`. In particular, `T = log(12/ε)` achieves a factor at
least `1 − ε`, without increasing the stem length as more taxa are added.

SNaQ's independence condition uses both at most one shared taxon and no
shared internal edges. The [construction](docs/paper.pdf) has disjoint
taxa and shared internal edges. It gives a sharp bound on variance inflation
when taxon overlap is the only information used.

[Solís-Lemus and Ané, Discussion, p. 18](https://doi.org/10.1371/journal.pgen.1005896)

## Formal coverage

The [Lean project](lean/) verifies the finite weighted energy inequality and
strictness, the common-core mixture, four-stem reduction, telescoping
holding-time product, graft pruning, and calibration identities. Comparator
checks the Challenge and replays the Solution with Lean, NanoDa and verified
Con-Ron. The project axiom audit covers the library and Solution.

The manuscript supplies the continuous-time stem estimate, MSC sampling
consistency, core conditioning, full gene-tree support and the supremum
argument over finite positive MSC trees.

## Independent checks

The exact Python checker uses labeled lineage partitions and finite-population
transitions. It checks the holding-time product and the weighted variance
bounds directly. Results are in [checks/results.json](checks/results.json).

```sh
python checks/verify.py
python lean/scripts/sync_targets.py --check
cd docs
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
```

Build and verify the pinned Lean project.

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/QuartetReplication/comparator.json
```

See [research scope](RESEARCH.md), [verification](VERIFICATION.md), and
[standalone package](SUBMISSION.md). License Apache-2.0.
