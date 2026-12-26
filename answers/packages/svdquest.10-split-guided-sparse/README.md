# Split-guided sparse quartet queries for SVDquest

[Question](../../../questions/svdquest.10.json) · [Paper](docs/paper.pdf) · [TeX](docs/paper.tex) · [Proof map](docs/REPORT.md) · [Prior work](docs/PRIOR_WORK.md) · [Credits](docs/CREDITS.md)

For $m$ allowed nontrivial splits on $n$ taxa, let $k=m-n+3$. If the target is feasible, a decreasing-size scan recovers it from at most $k$ exact quartet probes in $O(mn)$ selection time. This budget is sharp in $k$. A decision-tree recursion finds the minimum worst-case budget for the supplied constraints using at most $3^k$ nonempty candidate families. On a simulated 1,002-taxon JC69 scaffold with 1,024 sites, local witnesses reduced mean error on disputed cherries from 23.6% to 6.0% at the same budget.

With at most $e$ wrong answers and $z$ erasures, $k(e+1)+e+z$ adaptive probes suffice when $2e+z+1 \le n-3$. On the independent-cherry instances this budget is exact, and a fixed list requires $k(2e+z+1)$ probes. Outside this range even the complete quartet table can be ambiguous.

The guarantees assume a supplied split pool containing the target. A locus bound allows the probes to share data. The scaffold experiment holds the guide structure fixed. Selecting guides and allocating a limited scoring budget to minimize species-tree error under guide misspecification remain open.

## Choosing supports

Use [the scan](checks/solver.py) on splits oriented away from taxon zero. Under exact feasibility the returned tree uniquely optimizes the sampled unit-weight score. For small excess, `enumerate_trees` and `policy` find the best worst-case depth.

For bounded errors use `resilient(n, candidates, ask, errors, erasures)`. Each candidate is a `frozenset` of taxa excluding zero. The callback `ask(q)` receives a four-set and returns a `frozenset` of the two pairs, each itself a `frozenset`, or `None` for an erasure. The procedure discards a split after $e+1$ conflicting labels and returns the surviving tree and a reply table. This rule uses distinct supports and allows the choice of errors to depend on previous probes. When a hard error budget is unavailable the manuscript provides a separate confidence rule for reporting mandatory splits.

## Verification

Lean uses oriented nontrivial split systems. It proves quartet resolution, recovery and decision bounds with exact and adversarial replies, the stack criterion, the pendant-triple construction and randomized lower bound, survivor counts, score margins, locus concentration and confidence screening. Runtime accounting, scaffold contraction, JC69 matrix estimates, software and simulation results are interpreted in the paper. The SVD application assumes the population score gap.

The axiom audit checks every declaration in the library and Solution against propositional extensionality, classical choice and quotient soundness. Comparator checks the Solution against the independent Challenge using local exports, Lean, NanoDa and verified con-ron.

From the package root use Python 3.11 or later, NumPy (tested with 2.5.5), PyYAML and the pinned Lean toolchain.

```sh
python3 checks/verify.py
python3 checks/faults.py
python3 checks/crosscheck.py
OPENBLAS_NUM_THREADS=1 python3 checks/simulate.py | diff -u checks/experiment.csv -
python3 checks/package.py
sha256sum -c MANIFEST.sha256
(cd lean && lake exe cache get && lake build)
python3 checks/comparator.py
```

[Exact tests](checks/verify.py) enumerate feasible systems and compare representative queries with all four-sets. The [adversarial tests](checks/faults.py) branch on legal replies, compare the sharp budgets with independent minimax and fixed-list calculations, and construct ambiguous complete tables. The [independent check](checks/crosscheck.py) uses explicit flattenings and exhaustively scores a small scaffold. The [experiment](checks/simulate.py) reports [means and standard errors](checks/experiment.csv) across independent alignments. The design names `guided1` and `guided5` refer to the common anchor and the anchor with additional uniform outsiders. `local1` and `local5` use nearby blocks. `uniform5` samples uniformly over all four-sets. Error is measured among disputed cherries, assigning half loss to ties.

[Lean guide](lean/README.md) · [Comparator](lean/palomar/SparseQuest/comparator.json) · [Lean archive](submission.zip)
