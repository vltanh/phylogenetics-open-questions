# Principal lines under the coalescent near a star and a majority threshold

Partial result for [nye2011.4](../../../questions/nye2011.4.json).

On a rooted coalescent triple, the optimized parallel score with a consensus anchor has a two-atom limit at $T_c=\log(4/3)$. Recentering yields pointwise bootstrap validity for all fixed $T\ge0$. A local Gaussian minimum describes score and line selection near a star. No estimator based on the internal edge and topology can learn the resulting sampling law uniformly there. Topology frequencies give simultaneous finite-sample bounds for population scores and optimal lines across induced triples.

## Reading the results

At the strict majority threshold the estimated anchor switches between the origin and a positive concordant radius. The limiting score jumps by $\log(4/3)+1/4$. For the recentred score the projected sample mean removes the anchor. At a local internode $T=h/\sqrt n$ the residual limit is $\min(Z_0+2h,Z_1,Z_2)$ for the star Gaussian vector $Z$.

The [manuscript](docs/paper.pdf) separates estimation of this sampling distribution from confidence sets for population scores. Write $p$ for the largest topology probability. The recentred population score is $1+p$ and the internal residual is $1-p$. The native score has a piecewise formula with a jump at $p=1/2$.

## Computing intervals

From `checks/`, pass one topology label per independent locus. For a family of prespecified rooted triples, set `triples` to the family size in each call. The reported intervals cover the family simultaneously with probability at least `1 - alpha` under the model.

```python
from model import score_intervals

bounds = score_intervals([2] * 90 + [0] * 5 + [1] * 5)
print(bounds["W"], bounds["r"], bounds["lines"])
```

The [reference code](checks/model.py) uses rational scores for positive radii, rounds the confidence radius upward and returns candidate optimal lines. `fit` uses a strict majority and the conditional mean length. `local_star` evaluates a Gaussian draw. `limit_parameters` returns floating-point population and variance formulas away from the native transition.

## Reproduction

See [sources](docs/SOURCES.md), [formal scope](docs/FORMAL_SCOPE.md) and [checks](docs/VERIFICATION.md). Install PyYAML and jsonschema for the source audit. Run the following commands in the package directory.

```sh
python3 checks/verify.py
python3 checks/package.py --check
sha256sum -c SHA256SUMS
sha256sum -c ARCHIVE_SHA256
cd lean
lake build
lake env lean scripts/Audit.lean
lake comparator --config=palomar/CoalescentPCA/comparator.json
```
