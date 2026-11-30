# Exact duplication–loss SuperGeneTree decision and recovery

The ordinary unit-cost duplication–loss SuperGeneTree decision problem is NP-complete even for compatible rooted-triplet inputs with exactly one gene per species. On the reduction instances, the optimal reconciliation cost determines the chromatic number, and any optimal supergene tree yields an optimal coloring. The decision and recovery results use the graph-coloring construction from PR #238. [Original question](https://arxiv.org/pdf/1610.05068#page=11) · [Prior construction](https://github.com/vltanh/phylogenetics-open-questions/pull/238)

The pinned Lean build and default-kernel Comparator passed all three exact targets. The proof calls the concrete normalization, extraction and witness theorems from the repaired copy of the #238 library within this package. The [dependency manifest](lean/DEPENDENCY.tsv) records the original and verified Git blobs. The [manuscript](docs/paper.md) gives the polynomial reduction, explains how the cost matches Lafond et al., and establishes membership in NP. The shipped Comparator configuration also enables NanoDa.

```sh
python3 checks/check_window.py
cd lean
lake build
lake build Palomar
lake env lean scripts/Audit.lean
lake comparator --config=palomar/MinSGTDecision/comparator.json
```

[Source and verification audit](docs/selection-audit.md)
