# Testing fixed profile-mixture weights and interpreting AIC and BIC

This package addresses [quang2008.1](../../../questions/quang2008.1.json).
It gives the exact AICc/BIC threshold comparison used in the source, a regular local-alternative power calculation, and a nuisance-free conditional test for the original Poisson profile model. A rank certificate proves weight identifiability from one pair of taxa for all six archived C10–C60 tables under that model. The manuscript treats coincident profiles, boundary weights and the effect of a Dirichlet prior on the Bayes penalty.

Sections 2.2, 3.2 and 4.2 of the original paper specify the profile process, the training and test fits, and the empirical disagreement. Its AIC uses a second-order correction and counts only the parameters specific to each candidate. The topology search is part of the test-fit workflow. The asymptotic full-likelihood results here assume regularity and localization, and the finite conditional pairwise result allows arbitrary topology and common tree/rate nuisance. [Le Si Quang, Gascuel and Lartillot (2008)](https://doi.org/10.1093/bioinformatics/btn445)

Baños, Susko and Roger give empirical and simulation evidence on fitting weights with fixed frequency classes and larger models. The original 57-alignments score comparison remains a separate empirical question. [Baños, Susko and Roger (2024)](https://doi.org/10.1093/sysbio/syad063)

- [Manuscript PDF](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Exact conditional test](checks/pair_test.py), [profile-rank certificate](checks/profile_certificate.py) and [finite checks](checks/verify.py)
- [Lean draft](lean/ProfileWeights/Results.lean), with twelve unfinished proofs
- [Standalone Palomar archive](submission/palomar-source.zip) and [SHA-256](submission/palomar-source.sha256)

From this package, run `python checks/verify.py`, `python checks/sync_palomar.py` and `python checks/package.py`. Run `python checks/profile_certificate.py PATH` to verify the C10–C60 minors from an independently obtained copy of the pinned IQ-TREE source. The script checks the source SHA-256 before extracting the profile tables. [Pinned IQ-TREE source](https://github.com/iqtree/iqtree3/blob/faff252cf7b2480d99d146d1af7a10524cd88967/model/modelmixture.cpp)

The Lean draft covers the deterministic algebra underlying the score, pairwise law, exact calibration, convex cone, prior exponent and local threshold comparison. The likelihood expansions, limiting distributions and posterior localization remain manuscript arguments. Lean and Comparator execution are deferred.

The question is due to Le Si Quang, Olivier Gascuel and Nicolas Lartillot. The-Anh Vu-Le directed the research. OpenAI Codex developed the results and prepared the package.
