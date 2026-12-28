# Literature · Brownian tree likelihoods with a random variance rate

Cavalli-Sforza and Edwards asked how to estimate a tree when its Brownian variance rate changes over time, for example with random changes in population size. Later work developed likelihood methods for deterministic rate changes, penalized fitting of evolving rates, and inference under stochastic rate laws. This package gives joint ancestral-position and tip-only likelihoods for an exogenous clock, a globally bounded finite-bank weight fit, and conditions under which the clock law itself is identifiable. [Original question, pp. 552, 555 and 560–561](https://doi.org/10.1111/j.1558-5646.1967.tb03411.x) · [Revell](https://doi.org/10.7717/peerj.11997) · [Martin et al.](https://doi.org/10.1093/sysbio/syac068) · [Quintero](https://doi.org/10.1073/pnas.2425573122)

| Observations and clock assumptions | What the tip distribution determines |
| --- | --- |
| Two traits sharing a realized positive edge-clock vector, arbitrary dependence between edges | Rooted labelled topology and the whole joint law of the integrated edge variances, even without moments |
| One trait, unrestricted clock with three or more tips | Even a known topology admits distinct smooth compactly supported clock densities with the same tip law |
| One trait, independent edge clocks, or a finitely supported clock law | Rooted topology and all clock distributions |
| One trait, one common calendar rate, simultaneous tip sampling and distinct branching times | Ranked topology and the joint law of the positive epoch integrals |

Root states are deterministic and trait variance units are fixed. Identification is at the level of the observation law. Independent clock draws across whole-tree blocks justify multiplying the likelihoods used in fitting. Without external calibration, calendar durations and the within-epoch rate trajectories remain undetermined. [Manuscript PDF](docs/paper.pdf) · [Manuscript source](docs/paper.tex)

## Reproduction

Run `python3 checks/verify.py` with standard-library Python. A four-block, three-tip example gives mixing weights 0.379294900 and 0.620705100 and log likelihood −26.800344138. The program computes an upper bound on the optimization gap for the supplied component likelihoods. It also checks the geometric inverses, polynomial obstruction and tilted covariance. [Likelihood and inversion code](checks/clock.py) · [Checks](checks/verify.py)

## Formalization

The package contains **23 uncompiled Lean targets and 13 direct proof holes**. The manuscript gives the mathematical proofs. The standalone branch is `packages/cavallisforza1967.4`, the Lean project root is `lean`, and the Comparator directory is `palomar/ClockTree`. [Statement map and remaining obligations](docs/REPORT.md) · [Metadata](lean/palomar/ClockTree/formalization.yaml)
