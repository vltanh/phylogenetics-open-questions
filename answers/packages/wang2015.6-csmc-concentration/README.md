# Finite-rank concentration and normal limits for combinatorial SMC

[wang2015.6](../../../questions/wang2015.6.json) asks for sharper convergence
results for combinatorial sequential Monte Carlo. The [manuscript](docs/paper.pdf)
proves finite-particle tail bounds, almost-sure convergence, and a Gaussian
limit with explicit variance for the unnormalized estimate and posterior
ratio. The setting is fixed rank, bounded corrected weights and multinomial
resampling at every rank. It allows multiple histories to reach one poset
state, continuous branch lengths, and extinction at finite particle counts.

Wang, Bouchard-Côté and Doucet define the forward proposal and the
Radon–Nikodym correction in §3.5. Lemma A.3 identifies deterministic
weighted propagation with the rank targets. Their appendix gives the
conditional iid batch law and sampling from the normalized parent measure.
[Original article](https://doi.org/10.1080/01621459.2015.1054487) ·
[Author manuscript](https://www.stats.ox.ac.uk/~doucet/wang_bouchardcote_doucet_BayesianphylogeneticscombinatorialSMC_JASA2015.pdf)

Chopin gives a general SMC central limit theorem for multinomial
resampling. Del Moral, Doucet and Jasra use a backward kernel to
construct the extended target. The CSMC variance is computed directly
from the weighted transition operator and includes randomness from
both ancestor selection and the forward proposal.
[Chopin, Theorem 1](https://doi.org/10.1214/009053604000000698) ·
[Del Moral, Doucet and Jasra, §3.3](https://doi.org/10.1111/j.1467-9868.2006.00553.x)

The [TeX source](docs/paper.tex) contains the concentration and limit proofs.
Run `python3 checks/verify.py` to enumerate the exact particle law on
a poset with merging histories and check its mean, normalizer, extinction
probability, variance decomposition and example tails.

The [Lean proofs](lean/CSMCConcentration/Main.lean) cover propagation bounds,
particle masses, the rank telescope, the conditional marginal law, the
posterior tail decomposition, independent-batch variance and the concentration
bound from conditional sub-Gaussian increments. Lean derives almost-sure
convergence from summable tails. The manuscript proves the conditional
increment estimates, unbiasedness and Gaussian limits.

The [standalone archive](palomar-submission.zip) includes the
[Comparator](lean/palomar/CSMCConcentration/comparator.json) and
[metadata](lean/palomar/CSMCConcentration/formalization.yaml).
Run `sha256sum -c palomar-submission.zip.sha256` before extracting.
From `lean/`, run `lake build` and `lake env lean scripts/Audit.lean`.
