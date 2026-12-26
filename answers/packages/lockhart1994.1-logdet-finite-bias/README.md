# Finite-sample bias limits and corrections for LogDet distances

This draft addresses [lockhart1994.1](../../../questions/lockhart1994.1.json). Lockhart and coauthors ask for rate variation across sites, separate transition and transversion weighting, and an unbiased estimator for shorter alignments. [Lockhart et al., Eq. (1) and p. 610](https://doi.org/10.1093/oxfordjournals.molbev.a040136)

Any estimator using a fixed maximum number of sites has a polynomial expectation in the stationary Jukes–Cantor submodel. This rules out exact unbiasedness even on an interior retention interval. On a compact interval of positive retentions the draft bounds the best possible uniform bias from both sides and constructs a count estimator at the upper rate. The weighted Kimura extension inverts two eigenvalue components under a known common site-rate law. Its finite estimator implements the Rzhetsky–Nei factorial-moment correction through subset products and gives an exact bias for exponential rates and a tail bound for positive gamma shapes. [Rzhetsky and Nei, Eqs. (8)–(11)](https://doi.org/10.1007/BF00176091)

- [Draft paper (PDF)](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Exact rational computation](checks/verify.py) and [output](checks/results.json). Run the verifier in the package with Python 3. The checks include 1,368 moment and bias comparisons, 36 polynomial expectation comparisons, and 57 exact finite-risk designs.
- [Lean definitions](lean/LogDetBias/Defs.lean) and [11 draft targets](lean/LogDetBias/Main.lean). Each proof body is explicitly unfinished. Lean and Comparator compilation were deferred.
- [Standalone Palomar source](palomar-source.zip) and [SHA-256](palomar-source.zip.sha256). The Lake project specifies Lean v4.37.0-rc1 and Mathlib 31ce06eaadf4a200c0e1407c5f10953cf606b8f8.

The population construction assumes stationary uniform frequencies and a known scalar multiplier shared by all edges within a site. The finite-risk comparisons depend on the parameter and the chosen degree. Extending the result to nonstationary mixtures or establishing uniformly better short-sample risk remains open.

The-Anh Vu-Le directed the research. OpenAI Codex developed the quantitative bias arguments, ran the rational checks, and prepared the paper and Lean targets. The manuscript credits the primary population and bias-correction results.
