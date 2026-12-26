# Cut-based stochastic sampling under multiple alignment scores

For `allison1994.6`, a cut-realignment sampler can reach every ordered multiple alignment exactly when its cuts separate each pair of nonempty rows. At fixed temperature, sampling the completions of the two retained projections with weight $2^{-\beta C}$ gives a reversible chain for any finite score $C$. A split-and-merge Metropolis alternative only needs score evaluations.

For all-pairs scores, the resulting law is the product of independently tempered pair laws conditioned on compatibility. For a supplied star center, the same pairwise product on full ordered matrices instead overweights branch tuples with more displays. A product of generalized Delannoy counts gives the exact number of displays and an inverse-count weight restores the independent fixed-center branch law.

- [Paper PDF](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Source comparison](docs/sources.md)
- [Checker](checks/verify.py)
- [Lean draft](lean/CutGibbs/Core.lean) and [pinned standalone Palomar archive](palomar-source.zip)
- [Credits](docs/CREDITS.md)

Run `python checks/verify.py`. It checks 278 cut families, 10,999 detailed-balance identities, 219 split-and-merge degrees and 289 star fibers. The one-letter example distinguishes the naive matrix probability $3/13$ from the independent branch probability $1/9$.

Eight Lean proofs remain unfinished. Lean and Comparator were deferred. The results concern stationary sampling and the cold limit of stationary laws. They leave mixing and cooling rates, empirical performance, and general latent-center inference open.
