# Null calibration of Goldman's likelihood discrepancy near zero branch length

The manuscript addresses [goldman1993.3](../../../questions/goldman1993.3.json). Goldman's comparison refits the phylogenetic and saturated likelihoods for each sample. The paper asks whether the resulting null statistic varies weakly with the fitted distribution. [Goldman 1993, Eqs. (7), (9), (11), and p. 196](https://doi.org/10.1007/BF00166252)

The SREQU clock model gives a counterexample. For one site on \(m\) tips, the null-law total variation diameter is at least \(1-4^{1-m}\). The two-tip null law has different limits at fixed positive time and at time of order \(1/N\). Along the latter sequence, the fitted-null bootstrap is inconsistent. For six sites at a finite positive separation, the exact fitted-null test at nominal 5% rejects with probability 0.0514305787. The paper gives an exact conditional test for the labelling component on any SREQU tree and an exact unconditional composite test for two tips.

- [Manuscript PDF](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Rational verifier](checks/verify.py) and [recorded results](checks/results.json). Run `python3 checks/verify.py` in the package. All checks are deterministic and use Python's standard library.
- [Lean definitions](lean/GoldmanBoundary/Defs.lean) and [proofs](lean/GoldmanBoundary/Main.lean) cover the one-site event under its likelihood bounds, the fitted-rate optimum, the exact binomial mixture, the six-site table arithmetic, the finite no-mismatch reduction and validity of the conditional and composite tails. The asymptotic limits and the full derivation of the rejection table are covered by the manuscript and exact checker.
- [Standalone Palomar source](palomar-source.zip) and [SHA-256](palomar-source.zip.sha256). The ZIP contains the manuscript, verifier, and standalone Lake project. Use the `lean/` subdirectory as the Lake project. It pins Lean `v4.37.0-rc1` and Mathlib `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`.

The boundary calculation concerns independent sites in Goldman's uniform-rate SREQU model. The conditional test checks nucleotide-label variation within equality classes. The shape information in class counts enters the unconditional two-tip calculation, which can require substantial exact enumeration. The draft leaves calibration of the historical primate examples to a separate data analysis.

The-Anh Vu-Le directed the research. The manuscript credits Goldman’s discrepancy and the published statistical methods.
