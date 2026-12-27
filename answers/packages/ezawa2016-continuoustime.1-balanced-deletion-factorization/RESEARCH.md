# Conditional pairwise factorization

[Ezawa (2016)](https://doi.org/10.1186/s12859-016-1105-7), Section R3, permits rates depending on the current sequence. The construction uses length and position. There are no substitutions, insertions or hidden excursions. A pairwise alignment records the surviving ancestral sites.

Section R6 takes the initial sequence as given. Its Eq. (R6.3) divides an isolated history probability by the no-event probability. Equations (R6.7) and (R6.8) multiply the no-event term by the factors for regions separated by preserved sites. The [erratum](https://doi.org/10.1186/s12859-016-1282-4) corrects the parentheses in Eq. (R6.4).

The two-region process changes the left rate after a right deletion, while the local flanks and mutable sites on the left stay fixed. Every event reduces total exit by one. The opposite perturbations cancel in the endpoint probability separately for each pair of deletion lengths, as required for the observed alignment.

For conditional pairwise alignment probabilities in Ezawa R6, the conjunction of conditions (i) and (ii) is sufficient but unnecessary. The counterexample violates (i) and retains (ii). The factors are evaluated on each actual ancestor. This does not establish invariance of isolated factors across different ancestors or address marginal likelihoods on trees.

[Norris, Markov Chains](https://doi.org/10.1017/CBO9780511810633), Chapter 2, gives the finite-state Markov chain interpretation of the forward equations. [Holmes (2017)](https://doi.org/10.1186/s12859-017-1665-1) surveys indel master equations.
