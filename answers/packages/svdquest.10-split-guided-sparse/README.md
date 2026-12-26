# Split-guided sparse quartet queries for SVDquest

[Question](../../../questions/svdquest.10.json) · [Paper](docs/paper.pdf) · [TeX](docs/paper.tex) · [Proof map](docs/REPORT.md) · [Prior work](docs/PRIOR_WORK.md) · [Credits](docs/CREDITS.md)

For $m$ allowed nontrivial splits on $n$ taxa, let $k=m-n+3$. If the target is feasible, a decreasing-size scan recovers it from at most $k$ exact quartet probes in $O(mn)$ selection time. This budget is sharp in $k$. A decision-tree recursion finds the minimum worst-case budget for the supplied constraints using at most $3^k$ nonempty candidate families. On a simulated 1,002-taxon JC69 scaffold with 1,024 sites, local witnesses reduced mean error on disputed cherries from 23.6% to 6.0% at the same budget.

The query optimum assumes exact answers and a supplied split pool containing the target. Score margins handle errors and omissions, and a locus bound allows the probes to share data. The scaffold experiment holds the guide structure fixed. Selecting guides and allocating a limited scoring budget to minimize species-tree error under guide misspecification remain open.

## Choosing supports

Use [the scan](checks/solver.py) on splits oriented away from taxon zero. Under exact feasibility the returned tree uniquely optimizes the sampled unit-weight score. For small excess, `enumerate_trees` and `policy` find the best worst-case depth. With noisy data a conflicting answer can eliminate a true split. The manuscript gives redundancy and confidence rules and describes when to withhold a split.

## Verification

Lean uses oriented nontrivial split systems and proves quartet resolution, adaptive and pair-only recovery, the stack criterion, the pendant-triple construction and randomized lower bound, the decision recurrence, survivor counts, score margins, locus concentration and confidence screening. Runtime accounting, scaffold contraction, JC69 matrix estimates, software and simulation results are interpreted in the paper. The SVD application assumes the population score gap.

The pinned Lake build and axiom audit pass for the library and Solution. Local Comparator accepts the Solution against the independent Challenge with Lean, NanoDa and verified Con-Ron. The library and Solution use only propositional extensionality, classical choice and quotient soundness.

From the package root use Python 3.11 or later, NumPy (tested with 2.5.5), PyYAML and the pinned Lean toolchain.

```sh
python3 checks/verify.py
python3 checks/crosscheck.py
OPENBLAS_NUM_THREADS=1 python3 checks/simulate.py | diff -u checks/experiment.csv -
python3 checks/package.py
(cd lean && lake exe cache get && lake build && lake env lean scripts/Audit.lean)
```

[Exact tests](checks/verify.py) enumerate feasible systems and compare representative queries with all four-sets. The [independent check](checks/crosscheck.py) uses explicit flattenings and exhaustively scores a small scaffold. The [experiment](checks/simulate.py) reports [means and standard errors](checks/experiment.csv) across independent alignments. The design names `guided1` and `guided5` refer to the common anchor and the anchor with additional uniform outsiders. `local1` and `local5` use nearby blocks. `uniform5` samples uniformly over all four-sets. Error is measured among disputed cherries, assigning half loss to ties.

[Lean guide](lean/README.md) · [Comparator](lean/palomar/SparseQuest/comparator.json) · [Lean archive](submission.zip)
