# Exact inversion on the site-count grid

The sample has 24 informative sites and 12 support the target. At most three other categories have positive counts. A response of 37/64 at scale 3 leaves more than one possible frequency vector.

```python
from fractions import Fraction as F
from exact_bootstrap import compatible_counts, responses

observed = {3: (F(37, 64), F(37, 64))}
possible = list(compatible_counts(24, 12, observed, max_rivals=3))
assert possible == [(6, 3, 3), (5, 5, 2)]
fourth = [responses([F(x, 24) for x in (12, *parts)], 4)[0][3] for parts in possible]
assert fourth[0] - fourth[1] == F(1, 1152)
observed[4] = (fourth[1], fourth[1])
assert list(compatible_counts(24, 12, observed, 3)) == [(5, 5, 2)]
```

Run the example from `checks/`. The function accepts closed rational intervals and returns the compatible positive rival counts in nonincreasing order. Use outward rounding for uncertain inputs. The cost depends on the number of integer partitions of the rival total. The conditional coverage argument in the [paper](docs/paper.pdf) requires a fixed set of scales and independent resamples within each scale.

Lean verifies the count-vector recurrence, transition bound, low-scale identities, conditional inversions and positive collision. The general identification theorem, dimension obstruction and finite-grid inverse are manuscript results. The rational implementation has independent enumeration tests.
