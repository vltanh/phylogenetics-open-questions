# Fixed-length word counts under stationary substitution

For independent columns on a fixed finite alphabet and row set, overlapping whole-alignment word-count laws are mutually contiguous under any two strictly positive column laws with the same one-row marginals. Their total variation has a limit below one. A differing row marginal makes the distance tend to one. For four-state Jukes-Cantor trees with finite positive edge lengths, distinct leaf distance matrices give a strictly positive limit below one.

[Manuscript (PDF)](docs/paper.pdf) · [TeX](docs/paper.tex) · [Sources](docs/SOURCES.md) · [Lean scope](LEAN.md) · [Standalone archive](palomar-source.zip) · [SHA-256](palomar-source.zip.sha256)

The limit compares Gaussian count fluctuations weighted by the observable endpoint imbalance. In a ternary example with identical one- and two-row marginals, the covariance matrices agree and the endpoint imbalance gives limiting distance `4/81` for length-two words.

Run `python checks/verify.py` for the reconstruction, unit changes and quartet examples. Install `checks/requirements-limit.txt` in a Python environment and run `python checks/verify_limit.py` for the endpoint and covariance identities and finite-to-limit comparisons.
