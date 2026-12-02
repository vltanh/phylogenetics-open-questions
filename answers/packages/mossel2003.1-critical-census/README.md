# Critical census non-reconstruction

On a regular $b$-ary tree with a finite irreducible channel, the maximum root-conditioned census distance is of order $n^{-1/2}$ at $b|\lambda_2|^2=1$, where $n$ is depth. The pairwise Gaussian approximation has error $O(\log n/n)$. The proof handles sparse channels and critical Jordan blocks.

The as-printed Theorem 1.5 lacks an explicit irreducibility hypothesis. A transient-state counterexample shows why this matters. Its transient census at equality is a supercritical binomial branching process and stays distinguishable from the absorbing-root census.

- [Draft paper](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Original formulation and primary literature](docs/sources.md)
- [Exact small-depth replay](checks/verify.py) and [recorded results](checks/results.json)
- [Pinned Lean draft](lean/CriticalCensus/Core.lean) and [standalone Palomar source](palomar-source.zip)

Run `python3 checks/verify.py` to replay the census law and covariance checks through depth three for a positive critical Jordan channel, a positive critical complex channel and a sparse channel with a proper census lattice. It also checks 471 late-power inequalities and verifies the reducible survival recurrence. The finite arithmetic uses exact fractions. Decimal total variation entries in the result file are display values.

The Lean draft has twelve unfinished proofs. It defines the exact census law, the normalized covariance and the common lattice, the conditional normal approximation and the pairwise profile. The canonical dropped-coordinate basis in the main statements gives the same Mahalanobis norm as the lattice coordinates used in the proof. Lean and Comparator compilation were deferred.

Elchanan Mossel and Yuval Peres posed the question and supplied the common-support and subtree reduction. Harry Kesten and Bernt P. Stigum developed the multitype central limit theory. OpenAI Codex developed the draft and computational checks under The-Anh Vu-Le's direction. A separate Codex review checked the mathematical proof.
