# Normalized network priors across allopolyploid origin counts

[Paper](docs/paper.pdf) · [Lean proof map](docs/FORMALIZATION.md) · [Verification](VERIFICATION.md)

**Claimed for `jones2013.3` and `jones2017-bayesian.1`.** For any nonempty labelled sample of diploid and allotetraploid taxa, the ranked paired-leg model admits a normalized density across hybridization counts. The absolute-age score of a marked history with $m$ events integrates to its discrete weight divided by $m!$. A finite recurrence computes the normalizer for any positive count weight, including the AlloppNET topology and time factors when diploids are sampled. Forgetting donor marks multiplies a common lift density by $2^{H-s}$ for $H$ origins and $s$ sibling pairs.

The reference measure counts ranked histories and uses Lebesgue measure on their chronological gaps. A waiting-time prior with a sampled diploid gives the classical Ewens count distribution. Neither density specifies extinction or incomplete sampling. Biological selection of a MUL-tree prior is separate. The broader prior-choice question `jones2013.4` has a partial answer.

## Scoring a history

The [absolute-age scorer](checks/absolute.py) takes strictly increasing event ages. A hybrid origin introduces both donor feet at the same age. Each ordinary merger has an unordered child pair. With count weights $v(h)$, the normalizer is a sum of $v(h)/m!$ over marked histories, computed by grouping the possible first events. To get the probability of a count, divide its restricted normalizer by the full normalizer.

```python
from checks.absolute import normalizer
from fractions import Fraction
assert normalizer(0, 1, [0, 1]) == Fraction(1, 2)
```

Use unit weights to avoid tuning the count factor. The function `beast_weights` evaluates the count factor in the [BEAST source](https://github.com/beast-dev/beast-mcmc/tree/1d463b07feb41afcb722aa1edcb8b3c0beb8026d/src/dr/evomodel/alloppnet/speciation) for positive diploid counts. The [waiting-time scorer](checks/prior.py) takes successive gaps and allows an explicit target law on origin counts. The optional unmarked score in each routine sums over donor orientations.

Lean verifies legality and enumeration, the dimensions, support, direct iterated integrals, weighted recurrence, prior ratios, count laws, orientation fibres and recalibration. The chart bijection with graphs, the age-coordinate Jacobian and arithmetic costs are in the paper. The proofs concern the mathematical score on this chart. The BEAST sampler is outside the formalization.

The [2013 paper](https://doi.org/10.1093/sysbio/syt012) and [2017 preprint](https://doi.org/10.1101/129361) discuss allopolyploid networks. The count law in the waiting-time construction follows [Ewens](https://doi.org/10.1016/0040-5809(72)90035-4).
