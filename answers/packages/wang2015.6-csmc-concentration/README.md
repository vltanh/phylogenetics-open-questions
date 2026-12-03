# Finite-rank concentration and normal limits for combinatorial SMC

[wang2015.6](../../../questions/wang2015.6.json) asks for sharper convergence
results for combinatorial sequential Monte Carlo. The [manuscript](docs/paper.pdf)
proves finite-particle tail bounds, almost-sure convergence, and a Gaussian
limit with explicit variance for the unnormalized estimate and posterior
ratio. The setting is fixed rank, bounded corrected weights and multinomial
resampling at every rank. It allows multiple histories to reach one poset
state, continuous branch lengths, and extinction at finite particle counts.

Wang, Bouchard-Côté and Doucet define the forward proposal and the
Radon–Nikodym correction in §3.5. Proposition 2 imposes their absolute
continuity, rank support, and boundedness conditions. In the Appendix,
Lemma A.3 identifies the deterministic weighted propagation with the
rank targets. The present proof uses their conditional iid batch from
the Appendix, including the normalization before parent sampling.
[Original article](https://doi.org/10.1080/01621459.2015.1054487) ·
[Author manuscript](https://www.stats.ox.ac.uk/~doucet/wang_bouchardcote_doucet_BayesianphylogeneticscombinatorialSMC_JASA2015.pdf)

Chopin gave the general SMC central limit theorem for multinomial
resampling. Del Moral, Doucet and Jasra use a backward kernel to
construct the extended target. The draft makes the transfer to CSMC
directly using the weighted transition operator, retaining the randomness
of both ancestor selection and the forward proposal in each stage variance.
The dated repository, open and closed PR, and literature search found
no earlier package for this stable question ID.
[Chopin, Theorem 1](https://doi.org/10.1214/009053604000000698) ·
[Del Moral, Doucet and Jasra, §3.3](https://doi.org/10.1111/j.1467-9868.2006.00553.x)

The [TeX source](docs/paper.tex) contains both proofs. The check
`python checks/verify.py` enumerates the exact law of a two-stage sampler
for one through nine particles on a poset with merging histories.
It checks the mean, normalizer, variance decomposition and example tails,
including runs with extinct particles.

The [Palomar source archive](palomar-submission.zip) pins Lean
`v4.37.0-rc1` and Mathlib commit `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`.
Its conditional draws specify the joint pair law by its integrals of
products against every event in the past. The two draft theorem
proofs, `concentration` and `centralLimits`, remain unfinished.
The latter uses characteristic functions to express convergence in law.
The zero denominator convention agrees with division on reals in Lean.
Lean elaboration and Comparator were deferred.

The-Anh Vu-Le directed the research. OpenAI Codex derived the adaptation,
wrote the manuscript, and prepared the checks and draft Lean statements.
