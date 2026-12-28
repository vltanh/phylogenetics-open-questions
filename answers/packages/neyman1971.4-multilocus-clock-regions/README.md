# Joint inference for lineage and split times across heterogeneous molecules

For finite observations and totally bounded structural spaces, uniformly shrinking confidence regions exist exactly when the maximum Hellinger affinity between the closed convex hulls of laws over any separated parameter sets tends to zero. For the symmetric clock, linear projection gives joint coverage for common lineage and split times at arbitrary positive molecular rates with known alphabet sizes. For the triplet class including the binary uniform-root model, let rates vary freely by molecule over a fixed nondegenerate compact interval of positive values. Uniformly shrinking regions for pair ages exist if and only if the longest alignment length tends to infinity. The upper bound permits unknown alphabet sizes with comparable labels within each molecule and a uniform reference leaf.

[Question](../../../questions/neyman1971.4.json) · [Neyman, Section 3](https://doi.org/10.1016/B978-0-12-307550-5.50005-8) · [Manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [Credits](docs/CREDITS.md)

## Identifying the shared structure

For a fixed topology, pair ages are coordinates of the internal age vector. Inverting agreement intervals bounds each rate times each pair age. Comparing all lower and upper rate bounds gives linear constraints, including on the zero-age boundary. The marginal coverage guarantees suffice even for dependent molecules.

A long alignment permits precision through a direct estimate of the agreement curve. With bounded alignment lengths, different triplet ages admit coincident mixtures over deterministic assignments of rates. The example at ages 1/4 and 1/5 equates every binary triplet word probability through length two. The general obstruction uses a moment matrix with Vandermonde rows.

## Reproduction

Run `python3 checks/verify.py` for interval and coverage tests and to reproduce the quartet examples. Run `python3 checks/examples.py` for the exact mixture calculation. The Python scripts use the standard library.

From `lean/` run `lake build` and `lake env lean scripts/Audit.lean`. The [comparator](lean/palomar/ClockRegions/comparator.json) checks the solution against the statement templates in the Challenge. The [standalone archive](submission.zip) uses its root as the Lake project directory. Check its [checksum](submission.sha256) and contents with `python3 checks/package.py --check` from the catalogue package root.

## Proof map

Lean proves projection and coverage from marginal bounds, the metric criterion for finite experiments, the affinity product bound and attainment for compact convex marginal families, the long-alignment error and width bounds, and the bounded-block obstruction for affine likelihood factors. The paper supplies tree and sampling interpretations, the binomial interval choice, the marginal convexification argument and the asymptotic application of the finite clock bounds. The rational examples are checked separately.

See the [formal scope](docs/REPORT.md) for the assumptions of the [tree charts](lean/ClockRegions/Defs.lean) and [general experiment](lean/ClockRegions/Problem.lean). The public names below belong to `ClockRegionsChallenge`.

| Theorem | Implementation | Manuscript |
| :--- | :--- | :--- |
| `inverse_iff` | [Inverse](lean/ClockRegions/Inverse.lean) | Proposition 1, inverse bounds |
| `inverse_valid` | [Inverse](lean/ClockRegions/Inverse.lean) | Proposition 1, inverse bounds |
| `eliminate_rate` | [Rate](lean/ClockRegions/Rate.lean) | Theorem 2, linear inequalities |
| `coverage_bound` | [Coverage](lean/ClockRegions/Coverage.lean) | Theorem 3, union bound |
| `joint_membership` | [Main](lean/ClockRegions/Main.lean) | Theorems 2 and 3, membership and coverage |
| `joint_coverage` | [Main](lean/ClockRegions/Main.lean) | Theorems 2 and 3, membership and coverage |
| `affinity_test` | [Lower](lean/ClockRegions/Lower.lean) | Proposition 4, necessary bound |
| `necessary` | [Lower](lean/ClockRegions/Lower.lean) | Proposition 4, necessary bound |
| `direction` | [Direction](lean/ClockRegions/Direction.lean) | Proposition 4, segment derivative |
| `perturbation` | [Noise](lean/ClockRegions/Noise.lean) | Proposition 4, positive perturbation |
| `small_noise` | [Noise](lean/ClockRegions/Noise.lean) | Proposition 4, positive perturbation |
| `positive_shift` | [OptimalPair](lean/ClockRegions/OptimalPair.lean) | Proposition 4, maximizing vectors and comparison |
| `maximize` | [OptimalPair](lean/ClockRegions/OptimalPair.lean) | Proposition 4, maximizing vectors and comparison |
| `reverse_affinity` | [OptimalPair](lean/ClockRegions/OptimalPair.lean) | Proposition 4, maximizing vectors and comparison |
| `weight_bound` | [OptimalPair](lean/ClockRegions/OptimalPair.lean) | Proposition 4, maximizing vectors and comparison |
| `compare_weights` | [OptimalPair](lean/ClockRegions/OptimalPair.lean) | Proposition 4, maximizing vectors and comparison |
| `support_one` | [Testing](lean/ClockRegions/Testing.lean) | Proposition 4, deterministic test |
| `certificates` | [Testing](lean/ClockRegions/Testing.lean) | Proposition 4, deterministic test |
| `sufficient` | [Testing](lean/ClockRegions/Testing.lean) | Proposition 4, deterministic test |
| `separate` | [Testing](lean/ClockRegions/Testing.lean) | Proposition 4, deterministic test |
| `monotone_mass` | [Region](lean/ClockRegions/Region.lean) | Theorem 5, finite cover |
| `finite_union` | [Region](lean/ClockRegions/Region.lean) | Theorem 5, finite cover |
| `necessary_regions` | [Region](lean/ClockRegions/Region.lean) | Theorem 5, finite cover |
| `build_regions` | [Region](lean/ClockRegions/Region.lean) | Theorem 5, finite cover |
| `criterion` | [Region](lean/ClockRegions/Region.lean) | Theorem 5, finite cover |
| `diameter` | [Region](lean/ClockRegions/Region.lean) | Theorem 5, finite cover |
| `extend_expect` | [Product](lean/ClockRegions/Product.lean) | Section 4, closed hulls and independent experiments |
| `extend_event` | [Product](lean/ClockRegions/Product.lean) | Section 4, uniform error over the hull |
| `dual_bound` | [Product](lean/ClockRegions/Product.lean) | Section 4, closed hulls and independent experiments |
| `tensor_expect` | [Product](lean/ClockRegions/Product.lean) | Section 4, closed hulls and independent experiments |
| `tensor_affinity` | [Product](lean/ClockRegions/Product.lean) | Section 4, closed hulls and independent experiments |
| `product_support` | [Factor](lean/ClockRegions/Factor.lean) | Section 4, maximal affinity of products |
| `factor` | [Factor](lean/ClockRegions/Factor.lean) | Section 4, maximal affinity of products |
| `attain_product` | [Factor](lean/ClockRegions/Factor.lean) | Section 4, maximal affinity of products |
| `pool_family` | [MetricSpaceLaw](lean/ClockRegions/MetricSpaceLaw.lean) | Section 4, patch hulls |
| `shrinking_necessary` | [MetricSpaceLaw](lean/ClockRegions/MetricSpaceLaw.lean) | Theorem 5, uniform inference |
| `metric_criterion` | [MetricSpaceLaw](lean/ClockRegions/MetricSpaceLaw.lean) | Theorem 5, uniform inference |
| `entry_control` | [Control](lean/ClockRegions/Control.lean) | Theorem 6, control of rates and ages |
| `age_control` | [Control](lean/ClockRegions/Control.lean) | Theorem 6, control of rates and ages |
| `clip_bound` | [Precision](lean/ClockRegions/Precision.lean) | Theorem 6, long alignment |
| `shift` | [Precision](lean/ClockRegions/Precision.lean) | Theorem 6, long alignment |
| `include_true` | [Precision](lean/ClockRegions/Precision.lean) | Theorem 6, long alignment |
| `narrow` | [Precision](lean/ClockRegions/Precision.lean) | Theorem 6, long alignment |
| `chebyshev` | [Precision](lean/ClockRegions/Precision.lean) | Theorem 6, long alignment |
| `simultaneous` | [Precision](lean/ClockRegions/Precision.lean) | Theorem 6, long alignment |
| `bernoulli_variance` | [Precision](lean/ClockRegions/Precision.lean) | Theorem 6, long alignment |
| `uniform_collision` | [Precision](lean/ClockRegions/Precision.lean) | Theorem 6, long alignment |
| `long_coverage` | [Precision](lean/ClockRegions/Precision.lean) | Theorem 6, long alignment |
| `grid_entry` | [Grid](lean/ClockRegions/Grid.lean) | Theorem 6, moment grid |
| `grid_moment` | [Grid](lean/ClockRegions/Grid.lean) | Theorem 6, moment grid |
| `distinct` | [Grid](lean/ClockRegions/Grid.lean) | Theorem 6, moment grid |
| `continuous_basis` | [Grid](lean/ClockRegions/Grid.lean) | Theorem 6, moment grid |
| `distinct_degrees` | [Grid](lean/ClockRegions/Grid.lean) | Theorem 6, moment grid |
| `sites` | [Grid](lean/ClockRegions/Grid.lean) | Theorem 6, binary sign formula |
| `moving_basis` | [Moving](lean/ClockRegions/Moving.lean) | Theorem 6, continuous solution |
| `block_match` | [Block](lean/ClockRegions/Block.lean) | Theorem 6, matching likelihoods |
| `nearby` | [Mimic](lean/ClockRegions/Mimic.lean) | Theorem 6, changing the age |
| `indistinguishable` | [Mimic](lean/ClockRegions/Mimic.lean) | Theorem 6, changing the age |
| `ambiguity` | [Mimic](lean/ClockRegions/Mimic.lean) | Theorem 6, changing the age |
| `common_law` | [Obstruction](lean/ClockRegions/Obstruction.lean) | Proposition 4, intersecting hulls |
| `overlap` | [Obstruction](lean/ClockRegions/Obstruction.lean) | Section 4, unit affinity |
| `mix_product` | [Obstruction](lean/ClockRegions/Obstruction.lean) | Theorem 6, identical mixture laws |
| `bounded_blocks` | [Obstruction](lean/ClockRegions/Obstruction.lean) | Theorem 6, identical mixture laws |
