# Posterior support versus bootstrap near a single short internal edge

For an unrooted binary tree under any symmetric equal-input model, fix all but one internal edge at arbitrary positive finite lengths. If the selected edge is sufficiently short and positive, both maximum likelihood and the maximum posterior choose the true topology almost surely for all sufficiently large alignments. Its posterior probability exceeds its theoretical nonparametric maximum-likelihood bootstrap support. The ratio of the two error probabilities grows at least exponentially. All edges are free in fitting and the prior gives positive mass to every topology and every interior neighborhood within it.

The proof finds the Bayesian error exponent and bounds the bootstrap error exponent from above with a multinomial type near the angular bisector of two likelihood tangent rays. The statement covers CFN and JC with arbitrary unequal background edge lengths and any taxon count. Several simultaneous short edges, arbitrary fixed internal lengths, and finite-replicate bootstrap estimates are outside the theorem.

Britton et al. pose the comparison in `7, p. 410. Their Gaussian/profile argument and the finite profile-to-marginal obstruction in the related catalogue package concern other comparisons. Known consistency results establish concentration of the posterior, while the present result compares the two support error rates. [Original question](https://doi.org/10.1093/imammb/dqm008) · [Steel](https://arxiv.org/abs/1001.2864) · [Kirichenko, Kelly and Koskela](https://doi.org/10.1080/01621459.2025.2485359)

- [Draft TeX](docs/paper.tex) and [PDF](docs/paper.pdf).
- `python3 checks/verify.py` checks exact Fisher projections and strict pairwise angles in 43 CFN and JC backgrounds on four and five taxa.
- [Lean model](lean/ShortEdgeSupport/Model.lean) includes the tree family, pattern laws, theoretical conditional bootstrap and prior integration. [Three draft theorem statements](lean/ShortEdgeSupport/Results.lean) include the strict exponent separation for sequences with convergent empirical frequencies. Their proofs remain unfinished.
- [Pinned standalone Palomar archive](submission/palomar-submission.tar.gz) and [SHA-256](submission/SHA256SUMS). Lean is pinned to v4.37.0-rc1 and Mathlib to `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. Lean compilation and Comparator were deferred.

Tom Britton, Bodil Svennblad, Per Erixon and Bengt Oxelman posed the question. The-Anh Vu-Le directed the investigation. OpenAI Codex developed the likelihood and bootstrap exponent argument and prepared the draft and checks.
