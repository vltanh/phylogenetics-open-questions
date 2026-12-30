# Facets and size bounds for CFN star mixtures

**Claimed** for [matsen2008.2](../../../questions/matsen2008.2.json) in the closed CFN model. **AI reviewed and Lean verified.**

The [paper](docs/paper.pdf) answers the [question of Matsen, Mossel and Steel](https://doi.org/10.1007/s11538-007-9293-y) by distinguishing a uniform rule from the size of its output. The root is uniform, leaves are conditionally independent, and component fidelities lie in the closed unit interval.

## Full criterion

Take nonnegative weights on the subsets of the leaves, summing to one. In each odd set, its even and odd subsets must carry equal total weight. Keep the inclusion-minimal supports. Each support determines a unique such weight.

The Fourier profile must have empty coordinate one and all odd coordinates zero. For each retained weight, form a linear test. At an even set the coefficient is the total weight of its even subsets minus that of its odd subsets. Require the resulting form to be nonnegative. These are precisely the facets, up to positive scaling on the affine space.

The [generator](checks/full_star.py) processes odd sets by pairing opposite signs and testing support unions. The [quintet table](checks/quintet_orbits.tsv) gives representatives up to permutations of the leaves. Each column names a Fourier coordinate and the first column gives the orbit size.

## Minimum size of direct descriptions

For `n ≥ 3`, let `F` be the size of the full facet list and put `h = 2^(n−1)`. The exact minimum number of affine inequalities depends on what is given about the input.

| Input | Minimum | Tests |
|---|---|---|
| Unit mass and zero odd Fourier coordinates | `F` | All facets |
| Strictly positive probability law invariant under sign reversal | `F − h + 1` | Omit the nonnegativity tests for nonconstant patterns |
| Strictly positive probability law | `F + 2` | Include the inequalities enforcing sign symmetry |

A nonconstant pattern up to global reversal gives a facet which enforces its nonnegativity. Every other facet can be violated in isolation by a strictly positive symmetric law. To enforce symmetry itself with inequalities, require each odd coordinate to be nonnegative and their sum to be nonpositive.

The minima on normalized profiles and on positive symmetric laws hold for every system of tests with midpoint-closed rejection sets. This means that a test rejecting two inputs must reject their average.

Even with strict positivity and symmetry, a direct list requires at least `2^binom(8d−2,4d−1)` tests for every integer `d ≥ 1` with `n ≥ 8d`. Here `binom(a,b)` is the binomial coefficient. At 16 leaves the lower bound is `2^3432`. As the number of leaves grows, `log₂(log₂ F) / n` tends to one. The bounds concern the original coordinates. Endpoint weights give a formulation with auxiliary variables.

## Exact computation

From this directory, use Python 3.11 or later. The default command reports the size of the generated family. Each list option prints integer normals in Fourier coordinates. A test passes when the dot product with the profile is nonnegative. Use `--facets` on normalized profiles, `--positive-facets` on positive symmetric laws or `--positive-tests` on positive laws with symmetry unknown. The positive-input options require `n ≥ 3`.

```sh
python3 -B checks/full_star.py 5
python3 -B checks/full_star.py 5 --facets
python3 -B checks/full_star.py 5 --positive-facets
python3 -B checks/full_star.py 5 --positive-tests
```

Use `--profile FILE` or `--table FILE` to test a JSON array of length `2^n`. Entries can be integers or quoted fractions. Index the array by increasing binary mask, with the low bit representing the first leaf. For tables use the mask of negative signs. For profiles use the mask of the Fourier subset. For example, at two leaves the Fourier vector `[1, 0, 0, "1/2"]` corresponds to the table `["3/8", "1/8", "1/8", "3/8"]`.

A feasible result supplies nonnegative endpoint weights indexed by active-set masks. On failure the output identifies a failed equality or gives a Fourier normal and its negative residual. The generator stores intermediate families for reconstruction. Its intended use is small exact examples.

## Projected moments and marginal tests

The projection onto the averaged pair and fourth coordinates admits a linear scan. These commands test a rejected point and a feasible point on the quintet polygon.

```sh
python3 -B checks/star_moments.py 5 2/5 0
python3 -B checks/star_moments.py 5 3/5 1/5
```

For a flat profile with all pair coordinates equal to `x` and zero higher moments, full membership at `n ≥ 4` is equivalent to `0 ≤ n(n−1)x ≤ 6`. At every order from five onward, a strictly positive law exceeds this threshold while every proper marginal admits a star representation.

## Proof and verification

The [formalization map](docs/FORMALIZATION.md) connects the [source manuscript](docs/paper.tex) to the declarations. See the [verification record](checks/VERIFICATION.md) and [local instructions](SUBMISSION.md) to reproduce the checks.
