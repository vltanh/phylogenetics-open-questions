# A smallest certified cutoff for threshold-graph phylogenetic decomposition

This partial answer to [warnow2005.5](../../../questions/warnow2005.5.json) identifies weighted quartet depth $D_*$ as the smallest possible maximum true diameter of a family of leaf subsets whose true restrictions determine a given binary tree. The maximal cliques of the exact threshold graph attain that minimum.

With local error bounded by $\delta$ below half the shortest internal edge, the first complete dyadic closure recovers the topology and estimates the cutoff within $\delta$. On the recovered topology, a linear feasibility search gives a chordal completion with clique diameters at most $D_*+4\delta$ under the wider error guarantee in Theorem 3. Theorem 4 gives a polynomial-time choice of $n-3$ determining quartets with diameter at most $D_*+2\delta$ under the shorter error guarantee alone.

Theorem 5 selects subproblems before tree inference. Given a size limit and an observed diameter limit, choose the largest observed threshold admitting a chordal completion within those limits. Pool only the local quartet calls that satisfy each trial cutoff. This search succeeds exactly when the first complete threshold fits the limits under the local error assumption. The example in Section 4 requires size at least five and observed diameter at least 37. The exact feasibility algorithm takes exponential time. Performance of other base methods and practical gains remain open.

- [Manuscript](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Source comparison](docs/SOURCES.md) and [proof correspondence](docs/FORMALIZATION.md)
- [Finite checks](checks/verify.py)
- [Lean library](lean/ThresholdCutoff/Main.lean), [Challenge](lean/palomar/ThresholdCutoff/Challenge.lean), [Solution](lean/palomar/ThresholdCutoff/Solution.lean), [Comparator](lean/palomar/ThresholdCutoff/comparator.json) and [standalone archive](palomar-threshold-cutoff.tar.gz)

Run the package checks and proof audit from this directory.

```sh
python3 -B checks/package.py
python3 -B checks/verify.py
(cd lean && lake build && lake env lean -DwarningAsError=true scripts/Audit.lean)
python3 -B checks/comparator.py
```

Only the Challenge contains benchmark placeholders. The library and Solution pass the axiom audit. Local Comparator replay used Lean, NanoDa and verified Con-Ron. The paper supplies the nearest-leaf construction, dynamic programs, running-time analysis and numerical examples.

Tandy Warnow posed the question. The-Anh Vu-Le directed this contribution.
