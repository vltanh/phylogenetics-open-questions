# Calibrating constrained deep-coalescence gaps from saved genealogy banks

[Paper](docs/paper.pdf) · [Source audit](SOURCE_AUDIT.md) · [Formalization map](docs/FORMALIZATION.md) · [Local verification](SUBMISSION.md)

For each draw of a genealogy per locus, the paired score is the extra minimum deep-coalescence cost of imposing the constraint. The [histogram](src/gap.py) computes its distribution given the banks. Its mean or a prespecified exceedance fraction can serve as evidence. The null probability of that evidence requires assumptions about the observation process.

| Information about the null | Calibration |
|---|---|
| Exchangeable complete replicates | Inclusive rank among the observed and simulated scores |
| Marginal law of one resampled tuple | Sharp positive-part bound for arbitrary conditional probability rows |
| Uniform analysis prior on a rooted triple and correct posterior marginals under a shared data likelihood | Binomial mismatch bound for independent locus draws |
| Independent triple reports with monotone equivariant conditional count law | Whole-bank permutation, exact or Monte Carlo |
| Independent MSC loci and known finite rational reporting channels | [Polynomial tails](src/msc.py) with a certified branch-length grid correction |
| Completely unrestricted reports | No uniformly valid test has power above its size bound |

The posterior bound concerns the distribution of a randomly selected saved draw averaged over observation and sampling. Its validity depends on the specified posterior identity. The sharp bound allows unrestricted rows on tuples. Product or finite-bank restrictions can reduce the attainable tail.

## Exact example

The triple rows below use the constrained label first. Each row describes one saved alternative genealogy. The balanced reference requires each marginal alternative probability to be at most one third under the null. The retention reference only requires a probability of at least one third for the null label. Both examples require independent marginal draws across loci.

```sh
PYTHONPATH=src python3 -B - <<'PY'
from fractions import Fraction as Q
from gap import posterior_mean_p, triple_exact_p

rows = [(0, 1, 0)] * 4
assert posterior_mean_p(rows) == Q(16, 81)
assert posterior_mean_p(rows, balanced=True) == Q(2, 81)
assert triple_exact_p(rows) == Q(2, 81)
PY
python3 -B checks/verify.py
```

The permutation result in the example assumes the conditional orbit model. Choose the reference before observing the data. For general searches supply one bank of integer loss vectors per locus to `gap_counts`, using a common candidate order and the indices of the constrained candidates. Repeated vectors retain their multiplicity. See [verification](checks/VERIFICATION.md) for exact examples of finite coalescent channels.
