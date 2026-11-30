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

The [paper](docs/paper.pdf) proves the actual MSC construction and explains why
taxon-disjointness alone cannot calibrate pseudolikelihood contrasts. SNaQ's
published independence statement also requires **no shared internal edges**;
our example has shared internal edges and does not contradict that statement.
Classical Cauchy–Schwarz and coalescent holding-time facts are credited.

## Formal coverage

The [Lean project](lean/) contains complete source proof drafts for every
numbered finite theorem in the paper: weighted energy bounds and strictness,
common-core mixtures, four-stem reduction, the exact Kingman moment product,
disjoint taxon sets, graft pruning, and finite calibration identities.
The [Challenge](lean/palomar/QuartetReplication/Challenge.lean) and
[Solution](lean/palomar/QuartetReplication/Solution.lean) have 34 independent,
literally synchronized targets and copied definitions, importing only Mathlib.

**Lean is source-reviewed and uncompiled. Formal coverage is partial.** The
continuous-time MSC process, integration of exponential holding times, MSC
sampling consistency and strong-Markov interpretation, full-support argument,
and passage to the actual-MSC supremum are explicit paper proofs/background.
They are not Lean theorems about an implemented coalescent process. No kernel,
Comparator, NanoDa, runtime axiom-audit, or Palomar acceptance is claimed.

## Independent checks

`python checks/verify.py` uses only the Python standard library and exact rational
arithmetic. It checks 201 moment products, 52 Kingman transition rows, 432 mixture
score cases, and six full eight-taxon MSC joint laws with 54 score/weight cases.
The actual-MSC calculation runs directly over labelled lineage partitions and
finite-population transitions; it does not assume the mixture representation.
Results are recorded in [checks/results.json](checks/results.json).

```sh
python checks/verify.py
python lean/scripts/sync_targets.py --check
cd docs
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
```

Prospective kernel and submission checks, not run in this work:

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/QuartetReplication/comparator.json
```

See [RESEARCH.md](RESEARCH.md), [VERIFICATION.md](VERIFICATION.md), and
[SUBMISSION.md](SUBMISSION.md). This is an AI-assisted research draft, with no
human expert endorsement. License: Apache-2.0.
