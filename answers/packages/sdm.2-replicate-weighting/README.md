# Weighting the SDM scale fit with independent repeats

**Question** `sdm.2`

The ordinary SDM fit scales measurement noise along with each source distance. Even if two sources have the same noiseless metric, unequal noise variances that are proportional to a common covariance move the population optimum for every fixed positive weighting. The manuscript characterizes exactly when that bias occurs. Its covariance-weighted fit multiplies residual contrasts from independent repeats and recovers the noiseless objective in expectation. It profiles the pair means and permitted taxon offsets, removes covariance wholly in their span, and gives a small linear solve with an explicit error and positivity condition.

- [Manuscript PDF](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Source and repository review](docs/SOURCES.md)
- [Exact scale fit](checks/replicate.py) and [synthetic checks](checks/verify.py)
- [Lean statement correspondence](docs/FORMALIZATION.md)
- [Standalone Palomar source](submission/palomar-source.zip) and [checksum](submission/palomar-source.sha256)

Run `python -B checks/verify.py` to check 144 single-panel noise outcomes, 20,736 repeat pairs, 144 simulations with mixed source coverage, profile invariance and three invalid solves. Run `python checks/package.py` to verify the source archive.

The expectation and consistency claims assume centered distance-panel errors and independent repeats with a common mean and fixed observed slots. They require noiseless scale identifiability. The numerical check does not model empirical alignment errors or assess tree topology accuracy. The Lean and Comparator runs are deferred.

Criscuolo, Berry, Douzery and Gascuel posed the source question. The-Anh Vu-Le directed the work, and OpenAI Codex developed the proofs, source review, code and Lean draft.
