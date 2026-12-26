# Calibrated protein-diagonal scores from adjacent aligned residue pairs

[`morgenstern1996.2`](https://github.com/vltanh/phylogenetics-open-questions/blob/main/questions/morgenstern1996.2.json) asks for similarity matrices tied to protein segment comparisons. The draft fits the initial and transition distributions of contiguous aligned residue pairs, then scores a diagonal by the likelihood ratio relative to an independent Markov background for the two sequences. [Original formulation, §5.2](https://doi.org/10.1073/pnas.93.22.12098)

A finite maximal inequality gives a calibrated bound over every scanned length and start pair. The resulting nonnegative significance weights permit exact pairwise fragment chaining in \(O(mn)\) operations. Under a stationary homologous model, the expected log-score gain over the best independent-column model is the adjacent mutual information per transition. A binary example has two equal-count diagonals with odds \(9/8\) and \(1/8\). The result is conditional on the known null and the declared start set. Biological benchmark performance remains an empirical question. [Crooks et al., Fig. 4](https://doi.org/10.1093/bioinformatics/bti616)

The [manuscript](docs/paper.pdf) gives the model, proof and alignment recurrence. The [Lean proofs](lean/DiagonalOdds/Main.lean) cover model normalization, likelihood-ratio identities, full rectangular scan calibration, and the stationary information and binary calculations. The predeclared subset of starts, fragment-chain optimality and complexity, and empirical comparisons are presented in the manuscript. The executable checks exercise exact chain optimization, traceback and value-only row storage.

Run the exact arithmetic checks from the package directory.

```sh
python checks/verify.py
python checks/review.py
```

The [Comparator archive](palomar-source.zip) contains the manuscript, checks and pinned Lean source. The [checksum](palomar-source.zip.sha256) identifies its exact contents.
