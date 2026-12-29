# Sampling a tree posterior after empirical augmentation

This draft advances [waddell2002.7](../../../questions/waddell2002.7.json). Equation (6) keeps the observed alignment and appends an empirical resample. On a fixed positive likelihood table, a cached categorical proposal and likelihood-range bounds give independent samples from that exact augmented law. The method may avoid rescoring all candidates for a resample, and uses an exact fallback when the bounds are loose.

Predictive calibration gives bounds on the distance from the ordinary model posterior. A positive-length quartet shows that augmentation can be farther from that posterior than either the resample-only Bayesian average or fixed-table RELL. A model-free accuracy guarantee and efficient computation with general continuous nuisance priors remain open.

- [Paper (PDF)](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Source and prior-work comparison](RESEARCH.md)
- [Rational checker](checks/verify.py)
- [Lean statement draft](lean/README.md) and [standalone Palomar archive](palomar-source.zip) with [SHA-256](palomar-source.zip.sha256)

The checker verifies 60 predictive cases, the exact distribution for 300 capped rejection problems, 2,190 coupled row bounds, and the two prior settings for the quartet. Run it with Python 3.10 or later using:

    python checks/verify.py

Peter J. Waddell, Hirohisa Kishino and Rissa Ota proposed the augmentation question. The-Anh Vu-Le directed the research. OpenAI Codex developed the proof, checks, Lean statements and Palomar package.
