# Bayesian tree inference with a relaxed molecular clock

Rannala and Yang propose two ways to relax the clock in their MAP tree method, including independent rate parameters for the branches. Yang and Rannala's follow-up still assumes one rate among lineages in its conditional sequence likelihood. Both analyses use ranked labelled histories and average over node times. A clock-relaxed method that holds topology fixed would leave their tree comparison unanswered. [Rannala and Yang, p. 309](https://doi.org/10.1007/BF02338839) · [Yang and Rannala, pp. 717–719, Eq. (8)](https://www.rannala.org/reprints/1997/Yang1997.pdf#page=3)

Drummond, Ho, Phillips and Rambaut specify an uncorrelated lognormal or exponential distribution of branch rates, conditional on its hyperparameters. With time duration d and rate r, a branch contributes substitution length rd to the pruning likelihood. Equation (5) defines a posterior over the rooted time tree, substitution parameters and clock parameters, with rates integrated or sampled in its evaluation. MCMC moves can change topology as well as ages and rates. The paper explicitly allows speciation priors and exhibits joint tree and rate inference. [Drummond et al., pp. 706–708, in particular Eq. (5)](https://doi.org/10.1371/journal.pbio.0040088)

For the original MAP target, each sampled time tree determines a topology and, almost surely under continuous times, an ordering of its internal node ages. Integrating the joint posterior on the set with a given ordering and tree gives the probability of that labelled history. Summing these probabilities over orders gives a topology probability. Sampling frequencies estimate these discrete probabilities. Maximizing a density in all continuous parameters would answer a different statistical question. Absolute dates and a free absolute rate require calibration or scale normalization, as discussed on pp. 708–709. The published independent branch-rate alternative suffices for both source requests.

## Repository history and credit

The catalogue relationships, package map, earlier ID-to-PR ledger, and titles, branches and descriptions of open and closed PRs through #729 yielded no earlier answer to these specific requests. The inherited answer to rannala1996.3 concerns sensitivity to a Yule prior.

Alexei Drummond, Simon Ho, Matthew Phillips and Andrew Rambaut published the relaxed-clock inference method. OpenAI Codex compared the sources and prepared this catalogue record for the Formal Phylogenetics project. The proposed relationships await independent assessment.
