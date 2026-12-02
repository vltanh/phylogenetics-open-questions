# Six slight synapomorphies and one complex character

The draft answers [colless1982.2](../../../questions/colless1982.2.json). Colless puts one inferred bristle-count synapomorphy and five others of comparable weight against a single synapomorphy in an elaborate structure. Descriptive complexity and the number of characters alone do not determine the preference. [Colless, closing question (2), p. 103](https://doi.org/10.2307/2413420).

For independent calibrated characters, the likelihood ratios multiply. When one latent weak pattern can be copied across several character positions, a common pairwise correlation and fixed marginal rates give an exact interval for the combined likelihood ratio. The interval takes quadratic arithmetic work in the number of weak positions. Comparing both endpoints with the opposing character's likelihood ratio determines whether either tree wins under every compatible block law. With six weak characters the draft gives opposite choices at the same pairwise correlation and a second example where the decision is robust.

Weighting appeared before the 1982 review. The Berkeley workshop report discusses decomposing characters, explicit and implicit weighting, and equal weights as a starting point when information about relative change probabilities was lacking. Farris treated fit-based weighting, and Felsenstein derived log weights for independent low-change characters with known probabilities. Later work directly discusses competing support and models dependencies. [Coombs, Donoghue and McGinley, pp. 363, 365, 370–371](https://donoghuelab.yale.edu/sites/default/files/003_coombs_systbot81.pdf), [Farris 1969](https://doi.org/10.2307/2412182), [Felsenstein 1981](https://doi.org/10.1111/j.1095-8312.1981.tb01847.x), [Sober 1986](https://doi.org/10.1111/j.1096-0031.1986.tb00440.x), [Goloboff 2026](https://doi.org/10.1093/sysbio/syaf051).

The source and all-state pull-request audit found no earlier answer to this exact ID. The comparison is between two specified trees with calibrated model inputs. The dependence results concern exchangeable copying blocks, while the published joint morphotype model allows other dependencies.

- [Paper PDF](docs/paper.pdf) and [TeX](docs/paper.tex).
- [Exact interval algorithm](checks/character_evidence.py) and [independent spin and profile checks](checks/verify.py), runnable with Python 3.10 or later.
- [Lean draft and proof inventory](LEAN.md) and [standalone Palomar source](palomar-source.zip) with [SHA-256](palomar-source.zip.sha256).

Donald H. Colless posed the problem. The-Anh Vu-Le directed the project research. OpenAI Codex drafted the formula, the dependence comparison, the checks and the Lean statements. The paper credits the historical and mathematical sources.
