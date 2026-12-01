# monod2026.4 — Exact radial tree distributions and center-dependent normalization

**Status: Partial.** This package gives an explicit star-centered probability family and an independent sampler on the projective ultrametric fan, for every number of taxa. It also proves a quantitative obstruction to using the same normalizer at arbitrary centers.

**Proof status:** source-reviewed, uncompiled Lean draft. No Lean elaboration, kernel verification, executable axiom audit, Comparator run, or Palomar submission has occurred.

## Main result

Fix (n\geq3) labeled leaves, put (d=n-2), and let

\[
H_n=\prod_{k=2}^n\binom{k}{2}=\frac{n!(n-1)!}{2^{n-1}}.
\]

The reference measure assigns ordinary lattice-height Lebesgue measure to each maximal ranked cone of the projective ultrametric fan. Its normalization matters: this is not Euclidean volume in the repeated pair-distance coordinates.

For (p,\sigma>0), the kernel (\exp[-(d_{\mathrm{tr}}(a,u)/\sigma)^p]) has star-centered normalizer

\[
Z_{p,\sigma}(0)=\frac{H_n}{d!}\,\sigma^d\Gamma(1+d/p).
\]

For every fully resolved ultrametric (u) with distinct distance levels,

\[
\lim_{t\to\infty}Z_{p,\sigma}(tu)
=(d+1)\sigma^d\Gamma(1+d/p),\qquad
\frac{Z_{p,\sigma}(0)}{\lim_{t\to\infty}Z_{p,\sigma}(tu)}
=\frac{n!}{2^{n-1}}>1.
\]

The ratios are (3/2,3,15/2,45/2) for three, four, five, and six leaves. The center-dependence theorem follows from actual ball volumes, not numerical integration: the star ball has volume (H_n r^d/d!), while a sufficiently small ball about a strictly ranked resolved point has volume ((d+1)r^d).

### Independent sampler

1. Choose a uniform pair of current clusters at each merger. This gives a uniform ranked history without enumerating the (H_n) histories.
2. Draw (Q\sim\mathrm{Gamma}(d/p,\mathrm{rate}=1)), and put (R=\sigma Q^{1/p}).
3. Independently draw (W\sim\mathrm{Dirichlet}(1,\ldots,1)); use gaps (RW).
4. Assign each leaf pair its merger level. Add a common positive offset to obtain ordinary positive leaf distances.

For (p=1), the gaps can instead be independent exponentials of mean (sigma). The topology law is the classical uniform ranked Kingman law; its waiting-time law is generally different. Materializing the distance matrix requires (O(n^2)) work and storage. The mathematical algorithm is exact given ideal random primitives. The included Python implementation uses floating-point primitives and makes no exact-real arithmetic claim.

```bash
python3 code/radial_trees.py --leaves 8 --p 2 --sigma 1 --samples 3 --seed 42
```

## Source question and selection

The catalogue asks for explicit parametric probability distributions on palm tree space and their use in classical probability-based statistics, including possible central limit theorems. The source is [Monod–Lin–Yoshida–Kang, Section 6](https://doi.org/10.1007/s10013-026-00795-w); the exact row is saved in `source-question.json`.

Screening on **29 November 2026** found no earlier directory or pull request for `monod2026.4`. The alternative sampling question `bhatt2026.2` overlaps this direction but is not claimed by this package. Older tractable candidates were considered first in the wider research batch; this untouched entry was selected because an all-taxa normalizer, direct sampler, and center-dependence theorem provide a coherent practical result.

The broader palm tree space includes non-clock trees. This package addresses only its projective ultrametric subspace. Arbitrary-center closed forms and a tree-space central limit theorem remain open here. A separate package on exchangeable-law Fréchet means is not imported or assumed.

## What is new, and what is credited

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

There are **26 independent Palomar targets** with literally matching Challenge/Solution signatures. Independent definitions are copied into the challenge namespace; the Challenge does not import the solution library. Only the Challenge has intentional target holes. The library and Solution contain no source holes or added axioms.

The formal boundaries are explicit in the paper and metadata:

- The classical identification of all ultrametrics with the partition-lattice atlas is external. Lean proves the new statements for the generic atlas and proves the history-count recurrence identity.
- `fanNormalizer` uses the standard nonnegative layer-cake representation of the kernel integral. The paper supplies its Tonelli derivation. Lean computes from actual chart-ball measures rather than assuming their volume or defining them by a formula.
- Standard Gamma–Dirichlet disintegration and product independence justify the full generative sampler. Lean checks the Gamma density/probability component and coordinate/radius bridge; it does not formalize the random-number implementation.

The coordinating agent independently reviewed the geometry, Gamma reduction, and dominated-convergence argument against the pinned Mathlib source. This is source review only. Lean and Comparator execution remain pending by instruction.

## Reproduction and evidence

Python 3 runs the sampler without third-party packages. The independent checks use NumPy and SciPy.

```bash
python3 checks/verify.py
python3 lean/scripts/sync_submission.py
python3 checks/source_audit.py
```

The recorded checks in `checks/results.json` cover:

- All 2,901 ranked histories for three through six leaves, distinct rank maps, and ultrametric triangle constraints.
- 768 cubical vertices, exact rational determinant checks, and small-dimensional convex-hull volume checks.
- Twelve direct rational tropical-ball length/area fixtures, plus two three-ray boundary fixtures; both half-space intersections and angular ordering use rational arithmetic.
- Twelve independent one-dimensional tripod kernel quadratures.
- 20,000 sampler draws, checking radius identities, tree geometry, and Gamma first moments.

These finite and numerical checks are independent evidence, not proofs of the all-taxa statements or Lean validity. See `SUBMISSION.md` for the Palomar entry points and pending verification commands.

## Remaining work

The next mathematical targets are arbitrary-center normalizers, extensions beyond ultrametrics, and inferential limit theory suited to singular tree space. The current theorem already rules out transferring a center-independent ambient normalizer to this reference measure without correction. Formal follow-up would elaborate the draft, run its axiom and Comparator audits, and internalize the classical atlas, Tonelli, and Gamma–Dirichlet interfaces.
