# Length-specific evolutionary distances from signed inversion moments

The model addresses [linder2005.23](../../../questions/linder2005.23.json) on circular signed permutations of distinct labels. Each inversion starts uniformly given its length. Nonnegative rates can vary by length and by edge. The maximum length \(L\) is known and the circle has \(n\ge 2L\) positions.

The [paper](docs/paper.pdf) gives a probability-weighted edit metric on reachable orders. For inference, signed position moments identify the expected number of events per start of each length along a tree path. These exposures add over edges. Direct cosine inversion estimates the total separately from the length classes. Its variance analysis allows \(L=o(n)\) when the expected sum of inversion lengths per start stays bounded. Quartet inequalities give recovery conditions for unrooted binary trees. On edges with total exposure bounded away from zero, normalizing estimates for a growing range of lengths gives consistent conditional length probabilities.

The minimum edit cost also gives a direct tree estimator. Fix \(L\) and a common positive length distribution \(\pi\), which may favor short inversions. On edge \(e\) use expected counts per start \(s_n\sigma_e\pi_\ell\), with fixed \(\sigma_e>0\). If \(s_n\to0\) and \(ns_n\to\infty\), the minimum cost over arbitrary endpoint readings divided by \(ns_n\log n\) converges in mean absolute error to the sum of \(\sigma_e\) on the path. This gives consistent tree recovery for a fixed unrooted binary tree. Finding the minimum efficiently is outside the guarantee.

The moment model leaves start-dependent probabilities, uncertain labels and other rearrangements outside its scope. The bounds use the true path exposures. Only the products of edge times and rates are identifiable.

[TeX](docs/paper.tex) · [Verification guide](docs/REPORT.md) · [Source guide](docs/RESEARCH.md) · [Credits](docs/CREDITS.md)

## Synthetic permutations

The [reference implementation](src/exposure.py) takes tuples of signed integers with the same distinct nonzero absolute values. The sign of the least absolute label breaks ties in relative orientation. The moment estimators are invariant under rotations and signed reflections in exact arithmetic.

| Function | Output |
|---|---|
| `model_costs(n, exposures)` | Negative log costs of individual starts by length, with infinity for forbidden lengths. A zero total permits no moves and raises `ValueError`. |
| `length_distribution(estimates, cutoff)` | Length probabilities obtained by clipping and normalizing the prefix through the cutoff. If the clipped prefix has zero mass, the program uses a uniform distribution on the prefix. |
| `estimate(first, second, max_length)` | Nonnegative class estimates from a square linear system. A small pivot raises `ArithmeticError`. |
| `spectral_estimate(first, second, max_length)` | Class estimates and a separately clipped total from the full frequency range. The total can differ from the sum of the clipped classes. |

The estimators use floating-point arithmetic. The optional log floor defaults to \(10^{-12}\). Small moment magnitudes can make the estimates sensitive to that choice.

## Reproduction

Use standard-library Python 3.10 or later and the [pinned Lean toolchain](lean/lean-toolchain). Run from the package directory.

```sh
sha256sum -c MANIFEST.sha256
python3 -B checks/package.py
python3 -B checks/verify.py
python3 -B lean/scripts/sync.py --check
(cd lean && lake build && lake env lean scripts/Audit.lean)
python3 -B checks/comparator.py
```

The [Challenge](lean/palomar/InversionMoments/Challenge.lean) contains statement placeholders. The [Solution](lean/palomar/InversionMoments/Solution.lean) supplies their proofs. The [Comparator configuration](lean/palomar/InversionMoments/comparator.json) and [alignment](lean/palomar/InversionMoments/formalization.yaml) identify the formal targets. The [distribution guide](SUBMISSION.md) covers archive checks and reproduction.
