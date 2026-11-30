# Source and priority audit

## Exact source question

`questions.tsv`, row `britton2007.2`, identifies approximation (A), Section 5.1,
page 406, of Tom Britton, Bodil Svennblad, Per Erixon and Bengt Oxelman,
*Bayesian support is larger than bootstrap support in phylogenetic inference:
a mathematical argument*, Mathematical Medicine and Biology 24 (2007), 401–411,
[doi:10.1093/imammb/dqm008](https://doi.org/10.1093/imammb/dqm008).

The [author-hosted publication PDF](https://staff.math.su.se/tom.britton/papers/dqm008v1.pdf)
was retrieved in full. It defines nonparametric resampling from empirical site
patterns, profiles branch lengths within topology, and proposes that bootstrap
support resembles the largest normalized profile likelihood. The authors
explicitly say the mathematical case for this particular step is weak.
Their broader comparison concerns Bayesian posterior support; this package does
not claim to settle that comparison.

## Prior results that must not be claimed as new

The full [author-hosted PDF](https://staff.math.su.se/tom.britton/papers/s9.pdf) of
Svennblad et al., *Fundamental differences between the methods of maximum
likelihood and maximum posterior probability in phylogenetics*, Systematic
Biology 55 (2006), 116–121,
[doi:10.1080/10635150500481648](https://doi.org/10.1080/10635150500481648),
was also retrieved. It already distinguishes maximum likelihood from maximum
posterior topology and explains why Bayesian and bootstrap support need not
agree. Its single-pattern Jukes–Cantor example and prior discussion are credited
background, not results of this package.

The nonparametric phylogenetic bootstrap itself is classical:
Felsenstein (1985),
[doi:10.1111/j.1558-5646.1985.tb00420.x](https://doi.org/10.1111/j.1558-5646.1985.tb00420.x).
The two-state transition kernel, multinomial resampling law, binomial theorem,
logarithmic tangent bound and central-binomial maximization are standard
mathematics. No novelty is attached to these ingredients.

## Targeted later-work search

Searches used the exact article title, “maximized relative profile likelihood,”
“Britton bootstrap profile likelihood approximation,” and “CFN bootstrap equal
pendant likelihood,” with both available search engines. Retrieved relevant
primary material included the 2007 source and its 2006 predecessor. The search
did not find the exact all-pattern clipped-profile/selector result, the cubic
count-state bootstrap computation, or the stated all-length and exponential
discrepancy families for this constrained CFN model.

This is a targeted check, not proof of novelty. A specialist literature review
remains necessary. Main-directory and prior-PR screening found no previous
`britton2007.*` package in the repository at selection time.

## Interpretation

The paper gives a partial advance with explicit limitations:

1. Pendant fidelity is common and known; only the internal branch is profiled.
2. The witnesses concern uniform conditional approximation, not high-probability
   typical samples from a fixed generating tree.
3. The sharp `2/3` result is for `BS − RP`, not its absolute value.
4. The stronger deficit bound compares exactly the same finite iid bootstrap
   definition with the normalized profiled likelihood; the binomial formula is
   derived from its recursion in Lean source.
5. The general Bayesian-versus-bootstrap claim remains open here.

No catalogue row should be marked solved on the basis of this package.
