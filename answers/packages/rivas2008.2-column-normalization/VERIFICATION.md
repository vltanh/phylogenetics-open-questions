# Verification and reproduction

The mathematical review covers the weighted-word partition, the actual erasure fibres, the finite-letter deletion marginal and the pure-insertion classification. The deletion-only counterexample applies to equations (25) through (29) of Rivas and Eddy and uses the geometric root law. The branching classification is for literal ordered words. [Rivas and Eddy, equations (12) and (20) through (29)](https://doi.org/10.1371/journal.pcbi.1000172)

The exact rational checks enumerate complete words, gap-run fibres, ordered deletion histories with letter kernels and finite leaf-column patterns. They compare the test for one active lineage with containment in a root-to-leaf path. The paper gives the analytical proofs, including the infinite sums.

Build the pinned Lean project and combine the package's axiom audit and Comparator with the reference checks.

```sh
python3 checks/verify.py
python3 checks/check_sources.py
python3 checks/package.py
cd lean
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/ColumnNormalization/comparator.json
```

The axiom audit includes the library and Solution. Comparator compares the complete theorem signatures of the Solution and Challenge. To regenerate their synchronized source and configuration, run `python3 lean/scripts/package_sources.py` from the package directory.

The PDF builds from [paper.tex](docs/paper.tex) using Tectonic or PDFLaTeX. The archive contains the paper, the reference checks and the pinned Lean project.
