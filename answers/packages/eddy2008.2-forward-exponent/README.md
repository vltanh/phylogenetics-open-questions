# A nonunit Forward tail exponent for probabilistic local alignment

The manuscript treats the exact Forward odds in Eddy's local generative model. Its two-match profile has logarithmic null tail slope $2\log z$ for base-$z$ scores as target length grows, with $\log L=o(s_L)$ and $s_L=o(L)$ for natural-log thresholds. The result applies to both hit modes, exact length conditioning and the stated growing padded queries. A length-feasible information condition yields slope $\log z$ for ungapped profiles.

- [Manuscript](docs/paper.pdf) and [TeX source](docs/paper.tex)
- [Exact reference](checks/verify.py) and [independent synthetic-word checks](checks/verify_independent.py)
- [Lean proof](lean/ForwardExponent/Main.lean) and [Palomar manifest](lean/palomar/ForwardExponent/comparator.json)
- [Standalone archive](submission/palomar-submission.tar.gz) and [checksum](submission/SHA256SUMS)

Lean proves the finite likelihood-ratio inequalities, the one-domain contribution bound, the normalized two-match domain law, and the product change of measure at exponent two. It also proves the positive tilted logarithmic drift and strict subcritical one-letter moments. The uniform full-Forward moment estimates and growing-length tail limits are manuscript arguments.

Sean R. Eddy posed the conjecture. The-Anh Vu-Le directed the research. [Primary source](https://doi.org/10.1371/journal.pcbi.1000069)
