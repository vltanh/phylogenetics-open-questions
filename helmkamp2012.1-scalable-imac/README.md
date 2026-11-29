# Scalable iMAC approximation with an explicit error budget

**Question:** `helmkamp2012.1` (2012): approximate the iMAC correction for arbitrary numbers of sampled alleles without factorial gene-tree enumeration.

**Status:** partial research advance; paper and source-reviewed Lean drafts. **No Lean compilation, kernel checking, or Palomar comparator replay was run.** The proof library and Solution contain no admitted proofs. The Challenge's deliberate theorem placeholders are separate.

## Result

The program samples the actual within-locus dependence using a pair of descendant masses on each ancestral lineage. A locus with `n` and `m` alleles takes exactly `n+m−1` successful merges. No enumeration of possible gene-tree topologies is required.

For MAC excess `Z = min_locus(mean_cross_pair_coalescence_time − tau)`, the unit-rate equal-population-size model gives `E[Z²] ≤ 2`, uniformly over the numbers of alleles and loci. With

- `r = ceil(16/epsilon²)` independent replicates in each block;
- `2q+1` mutually independent blocks, where `2^(−q−1) ≤ delta`;
- the median of the block averages;

the bias estimate has additive error at most `epsilon` with probability at least `1−delta`. The work is

`O(epsilon^(−2) log(1/delta) sum_locus(n_locus+m_locus))`

arithmetic operations and ideal random draws. The confidence statement is for computation of the bias; it is not a confidence interval for the biological divergence time.

An inverse mode returns a conservative cover of **all** nonnegative roots of `tau+b(tau)=observed`. It uses a finite grid and simultaneous bias confidence bounds. No inverse monotonicity, uniqueness, or parameter-error guarantee is assumed.

The [paper source](docs/paper.tex) and [rendered PDF](docs/paper.pdf) give proofs and the exact model boundaries.

## Exact moment specialization

For one locus with `n,m ≥ 1` and `x=exp(−tau)`, write

`u = 2−2x/3`, `v = 2−4x/3+5x²/9`.

Then the locus-mean second moment is

`[2+(n+m−2)u+(n−1)(m−1)v]/(nm)`.

At zero divergence its variance is exactly

`2/9 + (n+m+5)/(9nm)`.

These formulas are a specialization/rederivation of established covariance theory, including [Guerra–Nielsen (2022)](https://doi.org/10.1098/rstb.2020.0415) and its [STCov implementation](https://github.com/gaguerra/STCov). They are not presented as a new general covariance result. The original iMAC request is [Helmkamp–Jewett–Rosenberg (2012)](https://doi.org/10.1089/cmb.2012.0042); median-of-means is classical, as reviewed by [Lugosi–Mendelson (2019)](https://doi.org/10.1007/s10208-019-09427-x).

## What the Lean drafts establish

| Paper | Lean declarations |
|---|---|
| Theorem 1: actual genealogy pair counts, compressed evaluator, event count | `pairTimes_length`, `compressed_sum`, `linear_event_count`, `merge_mass_identity`, `compressed_mean` |
| Lemma 2: all-count first-jump recurrences, including unrelated lineages | `tagged_first_exact`, `tagged_second_exact`, `tagged_shared_exact`, `tagged_disjoint_exact` |
| Theorem 3: moment table, finite pair counting, actual integral and variance bridges | `shared_moment_formula`, `disjoint_moment_formula`, `pair_kernel_sum`, `locus_expectation_bridge`, `locus_variance_bridge`, `locus_second_le_two`, `zero_divergence_variance` |
| Theorem 4: minimum domination, actual block variance/Chebyshev inequality, independent Bernoulli tail, median event implication | `minimum_second_moment`, `block_variance`, `block_failure`, `independent_bad_block_tail`, `median_bad_count` |
| Proposition 5: finite coupling and exponential no-jump bounds | `finite_coupling_bound`, `jump_mixture_bound` |
| Theorem 6: root range, residual transfer, grid cover, exclusion | `inverse_root_range`, `residual_transfer`, `grid_root_cover`, `exclude_grid_point` |

The actual integral and variance bridges explicitly assume square-integrability, the displayed pair-product integrals, and (for variance) unit pair means. The paper derives their Kingman interpretation by first-jump calculations. **The complete continuous-time probability-space construction and identification with these interfaces are not formalized.** The finite all-count recurrences are stronger than a bare assumed constant table, but they do not themselves construct that probability space.

The prototype's waiting-time reward loop is mathematically equivalent to the genealogy evaluator; its array implementation has not been formally refined to the Lean datatype. Its pseudorandom generator and floating-point arithmetic are not certified. Novelty and independent human review remain unestablished.

## Use

```sh
python prototype/imac.py bias --design 8x12,8x12,4x9 \
  --tau 0.3 --epsilon 0.2 --delta 0.05
python prototype/imac.py inverse --design 2x2,2x2 \
  --observed 0.8 --cells 11 --epsilon 0.2 --delta 0.05
```

The design lists the two allele counts at each locus. The bias interval is clipped to `[0,1]`. Inverse mode reports retained grid cells and each midpoint's computational uncertainty; the original iMAC zero-censoring convention is separate.

## Checks performed

```sh
python checks/verify.py
python lean/scripts/check_alignment.py
```

The first command passes **100 exact rational pre/post-divergence moment laws**, using a separate Markov reward recursion across **1,444 coloured-mass states**; it also checks eight Bernoulli laws and twelve structural simulator cases. The second verifies copied definitions, exact Challenge/Solution/library theorem headers, target lists, and absence of admitted proofs outside Challenge. These are not compilation results.

The exact check solves pre-divergence mass-partition forward equations as sums of exponential terms, then uses the unresolved-pair reward recursion. It does not reuse the pair-product formula being checked.

## Palomar package

`lean/palomar/IMAC/` contains a standalone Mathlib-only Challenge, matching Solution, `comparator.json`, and v0.4 `formalization.yaml`. There are **25 targets**. The project path is `helmkamp2012.1-scalable-imac/lean`; Lean and Mathlib are pinned at `v4.37.0-rc1` with the reference manifest. No registry submission was made.

Future machine verification commands, **not run in this batch**, are:

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/IMAC/comparator.json
```

The expected permitted axioms are the standard `propext`, `Quot.sound`, and `Classical.choice`; their actual dependency audit is pending.

## Remaining work

Compile and repair the drafts as needed; formalize the continuous-time model and its moment/coupling interfaces; refine and numerically certify the executable if needed. A deterministic approximation of comparable complexity and stronger inverse stability are open. The moment specialization, generic coalescent simulation, and median-of-means principle are credited background; the proposed research contribution is their explicit iMAC approximation and inversion package.

## Submission archive

[submission.zip](submission.zip) contains the manuscript source and PDF, the pinned
Lean project, Palomar Challenge/Solution and metadata, executable prototype,
checks, license, and a SHA-256 manifest. [checks/verification.json](checks/verification.json)
records the checks performed and those still pending.

To rebuild and byte-check the archive from this directory:

```sh
python checks/package.py
sha256sum -c submission.sha256
```

The archive is prepared for submission review; compilation and comparator
validation remain pending. No external submission has been made.
