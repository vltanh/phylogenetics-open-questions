# When duplication–loss approximates duplication–loss–coalescence

The draft addresses `akerborg2009.1`. It measures topology and finite alignment error with a shared locus process and bounds the probability of a sorting failure without discarding the daughter constraints. The small-population rate is linear after averaging over random locus dates and is sharp for a joint locus-labelled topology law. Exact dated genealogy distributions remain singular.

[Manuscript PDF](docs/paper.pdf) · [TeX](docs/paper.tex) · [Original question](https://doi.org/10.1073/pnas.0806251106)

Run `python checks/verify.py` for 36 exact count kernels, 148 bounded locus cases and 29 short-mother topology comparisons.

[Lean declarations](lean/DLCoalApprox/Main.lean) · [Standalone Palomar source archive](submission/palomar-submission.tar.gz)

Eight proofs are unfinished. Lean compilation and Comparator were deferred. OpenAI Codex wrote the draft, directed by The-Anh Vu-Le. The original question and the existing GSR and DLCoal models are credited in the manuscript.
