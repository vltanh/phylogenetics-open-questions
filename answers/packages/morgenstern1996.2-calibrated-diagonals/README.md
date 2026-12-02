# Calibrated protein-diagonal scores from adjacent aligned residue pairs

[`morgenstern1996.2`](https://github.com/vltanh/phylogenetics-open-questions/blob/main/questions/morgenstern1996.2.json) asks for similarity matrices tied to protein segment comparisons. The draft fits the initial and transition distributions of contiguous aligned residue pairs, then scores a diagonal by the likelihood ratio relative to an independent Markov background for the two sequences. [Original formulation, §5.2](https://doi.org/10.1073/pnas.93.22.12098)

A finite maximal inequality gives a calibrated bound over every scanned length and start pair. The resulting nonnegative significance weights permit exact pairwise fragment chaining in \(O(mn)\) operations. Under a stationary homologous model, the expected log-score gain over the best independent-column model is the adjacent mutual information per transition. A binary example has two equal-count diagonals with odds \(9/8\) and \(1/8\). The result is conditional on the known null and the declared start set. Biological benchmark performance remains an empirical question. [Crooks et al., Fig. 4](https://doi.org/10.1093/bioinformatics/bti616)

- [Draft PDF](docs/paper.pdf) and [TeX source](docs/paper.tex).
- [Executable block estimator, scorer and pairwise chain](checks/verify.py) and [exact results](checks/results.json). Run `python checks/verify.py` from the package directory. The checks cover exhaustive binary inputs, a dependent background, nontrivial scan thresholds, and row normalization on all 400 protein pair states using synthetic training blocks.
- [Lean definitions](lean/DiagonalOdds/Defs.lean) and [ten draft statements](lean/DiagonalOdds/Main.lean). All ten proofs are explicitly unfinished. Lean and Comparator compilation were deferred.
- [Standalone Palomar source](palomar-source.zip) and [SHA-256](palomar-source.zip.sha256). The project pins Lean v4.37.0-rc1 and Mathlib `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`.

The-Anh Vu-Le directed the research. OpenAI Codex developed the normalized scoring and calibration, derived the exact optimization and information comparison, and prepared the manuscript, checker, and draft Lean statements.
