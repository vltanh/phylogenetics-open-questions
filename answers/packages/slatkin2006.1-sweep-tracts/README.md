# The length of a concordant tract around an ancestral sweep

[Paper](docs/paper.pdf) · [TeX](docs/paper.tex) · [Formalization map](docs/FORMALIZATION.md) · [Verification](checks/VERIFICATION.md) · [Local checks](SUBMISSION.md)

**Claimed** for [slatkin2006.1](../../../questions/slatkin2006.1.json) in a haploid Wright–Fisher model with Poisson changes of parental donor. The question of [Slatkin and Pollack](https://doi.org/10.1534/genetics.105.049593) concerns a selective sweep in the population ancestral to the two sister species. One chromosome is sampled from each of three species.

The comparison uses a neutral marker conditioned on agreement at the center. One length is the distance to a fixed fraction of the initial excess agreement probability. The other is the mean width of the uninterrupted concordant component containing the center.

Let `N` be population size, `B` the duration of a window with a single sweep founder and `H` the number of generations along a sister path before entering the window backward. Under internal and terminal lengths at most proportional to `N`, the neutral threshold is at most of order `1/N` and the sweep threshold at least of order `1/B`. The neutral mean width is at most of order `log(N)/N`. The swept mean width is at least `exp(-1)/(B + sqrt(H B))`. Both neutral-to-swept ratios vanish if `B log(N)^2/N` tends to zero. These estimates allow the entering ancestors to change along the chromosome. They hold for any realized frequency path satisfying the founder condition.

For fixed relative fitness above one and binomial reproduction, fixation by a suitable logarithmic deadline has probability bounded away from zero. Conditional on fixation by that deadline the swept threshold has order `1/log(N)`. An exact example at population size two shows that a slow successful history can instead shorten both lengths. These results concern hard sweeps under the specified reproduction and donor laws.

A separate calculation gives exact formulas for independent exponential capture, including the mean change relative to an unconditioned neutral center and a conditional transform under a two-state Markov approximation. [Dutheil and colleagues](https://doi.org/10.1371/journal.pgen.1005451) study low-discordance regions by simulation and [Munch and colleagues](https://doi.org/10.1093/molbev/msw199) analyze genomic data. Their window statistics and the connected tract answer different questions.

The mathematical review is AI assisted. Lean, verified Con-Ron and NanoDa check the formal targets. The [proof map](docs/FORMALIZATION.md) distinguishes the kernels and analytic limits from the probabilistic construction in the manuscript.
