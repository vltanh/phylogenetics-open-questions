# A sharp confidence cutoff for nonbinary QDC

**Claimed** for [rhodes2020.6](../../../questions/rhodes2020.6.json).
The [manuscript](docs/paper.pdf) uses the quartet metrization of
[Rhodes, Theorem 2](https://doi.org/10.1109/TCBB.2019.2917204).
A star separates every pair in its quartet. The additive decoder
preserves multifurcations.

For a quartet observed in m independent loci and a family of Q quartets,
use the cutoff

`1/3 + b + sqrt(log(3Q/δ)/(2m))`.

Here b bounds the bias in each mean frequency in the direction that
could cause an incorrect decision. Zero bias applies to the usual true
gene trees under the multispecies coalescent with the whole taxon
deletion pattern independent of the genealogies. Only a strict excess
over the cutoff gives a resolution. A quartet with no observations
cannot be scored.

With probability at least `1 − δ`, every reported resolution is correct.
To recover the whole table, each resolved quartet needs a population
gap greater than three times the radius above one third. The factor
three is sharp for deterministic coordinate errors. The midpoint
between a star and a resolution belongs to both closed error balls at
equality. An unresolved call alone cannot establish a hard polytomy.

## Usage

```python
from fractions import Fraction
from algorithm.qdc import infer_from_counts

labels = ("A", "B", "C", "D")
counts = {labels: (400, 300, 300)}
result = infer_from_counts(labels, counts, delta=Fraction(1, 20))
assert result["splits"] == (("C", "D"),)
```

Supply sorted quartet keys and counts in the order AB|CD, AC|BD,
AD|BC for sorted labels A,B,C,D. The optional `bias` argument maps the
same keys to bounds in the unit interval. Use rational inputs for
exact comparisons. The implemented radius rounds upward, so the gap
condition uses the radius in `result["radii"]`. Tied calls for
different resolutions and nonadditive distances raise errors.

The [proof map](docs/FORMALIZATION.md) and
[checks](VERIFICATION.md) give the formal and numerical scope.
The [source archive](submission.zip) includes the pinned Lean project
and the [local verification instructions](SUBMISSION.md).
