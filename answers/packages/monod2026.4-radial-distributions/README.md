# Radial laws on the ultrametric fan

For the projective ultrametric trees of [Monod and coauthors, Section 6](https://doi.org/10.1007/s10013-026-00795-w),
each ranked chart has ordinary Lebesgue measure in its ordered height coordinates.
Set $d=n-2$ and $H_n=n!(n-1)!/2^{n-1}$ for $n\ge3$ leaves. The kernel is
$\exp[-(r/\sigma)^p]$ for tropical distance $r$ and $p,\sigma>0$.

The star normalizer is $H_n\sigma^d\Gamma(1+d/p)/d!$. Along a ray through
a fully resolved center with distinct distance levels, the normalizer tends
to $(d+1)\sigma^d\Gamma(1+d/p)$. Their ratio is $n!/2^{n-1}$. The
[paper](docs/paper.pdf) relates this dependence to the chamber volumes.
Non-clock trees, general center formulas and central limit theorems remain open here.

## Independent sampling

Choose a uniform pair of current clusters at each merger. Independently draw
$Q$ with Gamma shape $d/p$ and rate 1, and draw uniform simplex spacings $W$
from the Dirichlet law with unit parameters. Use gaps $\sigma Q^{1/p}W$.
Assign each leaf pair its merger level. The implementation uses floating-point arithmetic.

```sh
python3 code/radial_trees.py --leaves 8 --p 2 --sigma 1 --samples 3 --seed 42
```

## Related results

| Primary source | Existing result credited | Scope of this package |
| --- | --- | --- |
| [Ardila–Klivans 2006](https://doi.org/10.1016/j.jctb.2005.06.004) | Ultrametric fan and partition-lattice ranked cones | Uses the classical atlas; proves the finite-coordinate geometry and lattice-volume calculations |
| [Gavryushkin–Drummond 2016](https://arxiv.org/abs/1410.3544) | Ranked height and interval coordinates; equal ranked-cone weighting | Does not claim a new ranking or cone parameterization |
| [Yoshida 2021](https://doi.org/10.3390/math9070779) | Star-ball geometry, tropical convexity, small within-orthant examples | Explicit lattice-volume coefficients and all-taxa normalization ratio |
| [Aliatimis et al. 2024](https://doi.org/10.1007/s11538-024-01327-8) | Ambient tropical normalizers and generic radial Gamma laws | Computes the intrinsic ultrametric-fan constants and center dependence |
| [Yoshida et al. 2024](https://doi.org/10.1109/TCBB.2024.3420815) | Tropical Laplace KDE and numerical normalization | Exact formula for the stated unbounded lattice-height measure; comparisons require matching measures and bounds |
| [Sidrow et al. 2025](https://proceedings.mlr.press/v267/sidrow25a.html) | Explicit variational ultrametric densities and direct simulation | No claim to the first explicit or directly sampled tree distribution |
| [Kingman 1982](https://doi.org/10.1016/0304-4149(82)90011-4) | Uniform pair-merger jump chain | Reuses its topology law with a different radial/gap law |

Novelty is confined to the stated fan normalization and quantitative center-dependence result, with its sampler. Literature screening is not a guarantee that no prior equivalent formulation exists.

## Paper and exact formal coverage

The full argument is in `docs/paper.tex` and `docs/paper.pdf`. The formal library uses arbitrary finite families of distinct surjective ordered coordinate patterns; this includes the classical ultrametric atlas and is stronger than a fixed-topology statement.

| Module | Content |
| --- | --- |
| `Geometry.lean` | Tropical distance, within-cone identity, star radius, and rank rigidity |
| `Cubes.lean` | Involutive unimodular cube maps and actual Lebesgue variation-ball volume |
| `Chambers.lean` | Null coordinate ties, permutation symmetry, and actual ordered-chamber volume |
| `Atlas.lean` | Actual finite sums of star/deep ball measures and a uniform bound |
| `Radial.lean` | Gamma integrals, star normalizer, scale conversion, and Gamma sampler component |
| `Histories.lean` | Pair-merger count recurrence, factorial ratio, and strict center difference |
| `Center.lean` | Measurability, domination, and the actual finite-atlas resolved-center limit |

The Challenge imports only Mathlib. Induction proves that its recursive
history count agrees with the library recurrence. The proof audit checks
the library and Solution separately from the Challenge.

- The classical identification of all ultrametrics with the partition-lattice atlas is external. Lean proves the new statements for the generic atlas and proves the history-count recurrence identity.
- `fanNormalizer` uses the standard nonnegative layer-cake representation of the kernel integral. The paper supplies its Tonelli derivation. Lean computes from actual chart-ball measures rather than assuming their volume or defining them by a formula.
- Standard Gamma–Dirichlet disintegration and product independence justify the full generative sampler. Lean checks the Gamma density/probability component and coordinate/radius bridge; it does not formalize the random-number implementation.

## Reproduction

The geometry and sampler checks use NumPy and SciPy. The [package guide](SUBMISSION.md)
lists the archive and Lean commands.

```sh
python3 checks/verify.py
python3 checks/source_audit.py
```
