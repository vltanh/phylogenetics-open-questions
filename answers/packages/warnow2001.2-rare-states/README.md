# Rare states and absolute convergence of true-tree selection

Claimed negative answer to [warnow2001.2](../../../questions/warnow2001.2.json) under the original Definition 5. The [draft paper](docs/paper.pdf) and [TeX source](docs/paper.tex) give the model, proofs and prior work.

Two equal-input generating trees share a known uniform root and identical directed determinant lengths. When the three minor nucleotides have very small total mass, a late quartet can differ between the two trees while their one-site distributions remain exponentially close. No selector has the requested uniform polynomial sample bound under the published determinant-only General Markov hypotheses. The same argument applies to a fixed pair of candidates and an oracle giving the true transition matrix.

For the equal-input submodel with known uniform root and nondegenerate generating edge fidelities, exact continuous likelihood has a sample upper bound proportional to inverse total minor mass, with taxon-dependent polynomial and logarithmic factors. The estimator uses no fidelity or rare-mass bounds. This result and the two-candidate lower bound locate the inverse-polynomial minor-mass boundary for uniform polynomial guarantees in that family.

Run `python checks/verify.py` for exact enumeration of the paired tree distributions, exact quartet covariance checks and Hellinger event-discrepancy checks. The `palomar-source.zip` archive carries the same Lean statement types, pinned to `leanprover/lean4:v4.37.0-rc1` and Mathlib revision `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. Seven theorem bodies remain unfinished. Lean and Comparator compilation were deferred.

Warnow, Moret and St. John posed the question. The-Anh Vu-Le directed the work. OpenAI Codex assisted with mathematics, finite checks, and the formalization draft. The paper credits earlier short-quartet and likelihood convergence arguments.
