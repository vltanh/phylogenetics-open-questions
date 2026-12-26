# Optimal tree completion under split, lineage, matching and quartet costs

[Question](../../../questions/octal.5.json) · [Paper](docs/paper.pdf) · [TeX](docs/paper.tex) · [Proof map](docs/REPORT.md) · [Prior work](docs/PRIOR_WORK.md) · [Credits](docs/CREDITS.md)

One completion retains every eligible reference split and attains every rooted lineage minimum. Equal redistribution uniquely minimizes the normalized squared branch score on a fixed support. With free lengths, projecting out the forbidden splits gives the nearest BHV boundary point if the reference cannot itself complete the observed tree. Matching distance admits a $\lfloor n/2\rfloor$ approximation. Independent placements give an additive quartet guarantee. Exact searches for both distances use the number of missing leaves and a disagreement budget.

These results cover reference-weighted penalties, normalized length scores, free-length BHV, rooted minimum deep coalescence, and bounded searches for matching and quartet distance. General single-reference hardness for the latter objectives remains open, as do arbitrary prices on introduced splits and geodesic completion subject to fixed observed distances.

## Using the searches

[The solver](checks/search.py) represents each tree by nested pairs of distinct integer labels, with a common observed anchor outside the pair. Use `verify.node` to order children. `minimum(ref, base, objective)` accepts `matching` or `quartet` as the objective string. It returns the exact cost, a minimizing tree and the initial certificate consisting of a lower bound, an attainable cost and the approximation upper bound. The procedure is exponential in the worst case.

## Verification

Lean proves split retention, individual and simultaneous lineage bounds, the weighted optimum, the length formulas, the metric infimum and attainment under explicit coordinate and segment hypotheses, the matching approximation, the restriction bound and the finite quartet inequalities. The paper supplies the BHV geometry, the tree interpretation of placement costs, the batch implementation, running times and finite examples.

The pinned Lake build and axiom audit pass for the library and Solution. Local Comparator accepts the Solution against the independent Challenge with Lean, NanoDa and verified Con-Ron. The library and Solution use only propositional extensionality, classical choice and quotient soundness.

From the package root use Python with PyYAML and the pinned Lean toolchain.

```sh
python3 checks/verify.py
python3 checks/test_search.py
python3 checks/package.py
(cd lean && lake exe cache get && lake build && lake env lean scripts/Audit.lean)
```

[Finite checks](checks/verify.py) compare batched and sequential grafts with lineage bounds and test rational length allocations. [Search tests](checks/test_search.py) compare the assignment algorithm with every bijection, infer quartet labels from path lengths, and verify examples where imposing optimal RF distance precludes the true optimum for the requested distance.

[Lean guide](lean/README.md) · [Comparator](lean/palomar/CompletionCosts/comparator.json) · [Lean archive](submission.zip)
