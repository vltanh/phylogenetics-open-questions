# Weighting the SDM scale fit with independent repeats

The ordinary SDM fit multiplies measurement noise by the fitted
source scales. The draft gives the exact condition for its
population criterion to recover the noiseless scales. Cross-products
of independently repeated distance panels remove the noise term
from the expected criterion. A positive-definite tangent solve
gives the sample minimizer when its scales are positive.

- [Manuscript](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Source comparison](docs/SOURCES.md) and [Lean scope](docs/FORMALIZATION.md)
- [Exact rational implementation](checks/replicate.py)
- [Standalone Lean source](submission/palomar-source.zip) and [SHA-256](submission/palomar-source.sha256)

The correction uses independent panels with a common mean, a
fixed coverage pattern, finite second moments and a fixed
contrast precision. Identifiability of the noiseless scales is
required for recovery. The empirical loss can be indefinite.

```sh
python -B checks/verify.py
python -B checks/verify_independent.py
python -B checks/package.py
```
