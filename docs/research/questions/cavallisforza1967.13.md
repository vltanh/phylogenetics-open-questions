# How tree selection affects standard deviations

`cavallisforza1967.13` · [Cavalli-Sforza and Edwards, p. 566](https://doi.org/10.1111/j.1558-5646.1967.tb03411.x) · [Question](../../../questions/cavallisforza1967.13.json)

A node can disappear when an estimate changes tree form. The [draft](../../../answers/packages/cavallisforza1967.13-quartet-bootstrap/docs/paper.pdf) matches nodes by their descendant sets. On each displacement it refits every rooted form and selects a feasible candidate. It reports the frequency of each dimension and the standard deviation conditional on its presence. For lengths, recording zero on absence also measures the effect of losing the branch.

## Rooted example

Move one uniformly chosen tip coordinate by $+0.02$ or $-0.02$ with equal probabilities in the published Cartesian frame. With the ordered starting times and equation (2) ranking, the root time has SD $0.02617$. The selected central split of the original tree has length SD $0.02304$ when present and $0.17410$ with zero on absence. These estimates are sensitive to the perturbation law and the starting times. They measure the effect of moving the recorded points.

[The additive bootstrap](../../../answers/packages/cavallisforza1967.13-quartet-bootstrap/checks/results.json) resamples whole blood-group systems and uses the unrooted least-squares fit. It addresses a different source of uncertainty. Neither experiment measures variation from sampling people within populations.

[Methods and checks](../../../answers/packages/cavallisforza1967.13-quartet-bootstrap/README.md) · [Historical tables and comparison](../../../answers/packages/cavallisforza1967.13-quartet-bootstrap/docs/sources.md) · [Scope](../../../relationships/cavallisforza1967.13--answer--cavallisforza1967.13-quartet-bootstrap.json)
