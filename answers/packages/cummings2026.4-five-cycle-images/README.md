# Exact stochastic images and root separation for labeled quintet five-cycles

For [cummings2026.4](../../../questions/cummings2026.4.json), the [manuscript](docs/paper.pdf) gives necessary and sufficient polynomial conditions for each labeled rooted five-cycle image. The model uses independent inheritance, one sample per taxon, positive finite lengths in coalescent units and interior inheritance probabilities.

On the entire strict domain, exact quartet marginals identify the hybrid and cyclic order up to reversal. Strict polynomial signs identify the root and separate the observation from the closure of all competing rooted five-cycle images. The full tests recover the unique visible parameters and reject every face of the model's visible cube. Arbitrary lengths absent from the map remain unidentifiable. Other network types, the classification of boundary intersections and bias in estimated gene trees remain open here.

Read the [TeX](docs/paper.tex), [source and verification record](docs/RESEARCH.md), [proof map](docs/FORMALIZATION.md), [Lean guide](lean/README.md) and [bundle information](SUBMISSION.md).

## Exact recovery

Use [recover_labeled](src/labeled.py) for a vector of exact rational probabilities in Cummings et al. Table 1 order on labels `ABCDE`. It returns the canonical order starting at the hybrid, the archive root index in that order, and the visible parameters. An input outside all strict images returns `None`. [recover](src/images.py) accepts an archive index and an ordered probability vector for a specified model.

For example, with `src` on the Python import path, this vector gives a pendant root at B.

```python
from fractions import Fraction

from labeled import recover_labeled

numerators = (178863, 35503, 35503, 62788, 2735, 2735, 30020, 15023,
              35503, 62788, 47791, 166575, 80559, 15023, 15023)
probs = [Fraction(n, 786432) for n in numerators]
order, root, params = recover_labeled(probs)
assert (order, root) == ("ABCDE", 0)
assert all(value == Fraction(1, 2) for value in params.values())
```

## Frequencies with a known error bound

[certify_topology](src/certify.py) accepts rational frequencies and a nonnegative rational bound on the error of each coordinate. It returns the canonical order and root index if certified, or `None` if inconclusive. It assumes a true strict five-cycle. With independent observed gene trees the manuscript gives a choice of radius that bounds the unconditional probability of a wrong call.

```python
from certify import certify_topology

assert certify_topology(probs, Fraction(1, 100000)) == ("ABCDE", 0)
assert certify_topology(probs, 1) is None
```

## Verification

Install the dependencies pinned in [requirements.txt](checks/requirements.txt), then run the following from the package directory.

```sh
python3 -B checks/verify.py
python3 -B checks/sync_palomar.py
cd lean
lake build
lake env lean -DwarningAsError=true scripts/Audit.lean
```

The mathematical checks include independent enumeration of coalescent mergers, the affine inverse matrices used by Lean, agreement with the [archived polynomials](upstream/fiveCycleParams.m2), full label permutations, edge cases and positive nonphysical vectors.
