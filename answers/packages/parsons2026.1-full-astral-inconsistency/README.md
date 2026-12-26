# Inconsistency of the ASTRAL-Pro per-locus objective under DLCoal

The result concerns the ordinary ASTRAL-Pro optimum with true rooting and duplication tags. [Parsons et al., version 2, pp. 9–10](https://www.biorxiv.org/content/10.64898/2026.01.20.700722v2).

The result is negative under the source model's branch-specific population widths. On a resolved ultrametric AB|CD tree with positive duplication and loss rates, the ordinary per-locus objective gives AC|BD a strictly larger expected score. The proof uses the original equivalence rule, which counts each four-species set and anchor LCA once. The pinned ASTER scoring routines confirm the exact class counts on the synthetic rooted histories. The theorem assumes supplied correct roots and tags. It leaves equal-width models and rerooting heuristics separate. [Zhang et al., Definitions 2–6](https://doi.org/10.1093/molbev/msaa139).

- [Manuscript](docs/paper.pdf), [TeX](docs/paper.tex), and [source audit](SOURCE_AUDIT.md).
- [Exact verifier](checks/verify.py) and [test-only native score harness](checks/native_score.cpp).
- [Lean definitions](lean/LocusQuartets/Defs.lean), [Lean proofs](lean/LocusQuartets/Main.lean), and [standalone Lean source](submission/palomar-submission.tar.gz) with [SHA-256](submission/SHA256SUMS).

```sh
python3 checks/verify.py
```

The native replay uses the pinned ASTER headers. Lean verifies the exact six-lineage class totals, the analytic reference bound, the expectation gap under the supplied coupling inequalities and eventual preference under convergence. The DLCoal model supplies the coupling estimates in the manuscript.
