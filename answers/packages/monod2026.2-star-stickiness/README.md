# Tropical Fréchet means on phylogenetic trees

[Paper](docs/paper.pdf) · [TeX](docs/paper.tex) · [Proof map](docs/FORMALIZATION.md) · [Research context](RESEARCH_NOTE.md) · [Verification](VERIFICATION.md)

The loss is the square of the tropical distance, the range of the coordinate differences. Adding a constant to all pair coordinates of a tree leaves its projective class unchanged.

For [monod2026.2](../../../questions/monod2026.2.json), directional scores and a variance inequality give statistical tests on palm tree space. They use slopes along feasible directions and require no choice of geodesic to an observation. The sampling bound controls all empirical minimizers simultaneously.

For [monod2026.5](../../../questions/monod2026.5.json), finite contact systems compute the entire mean set. The point criteria decide when a specified tree, including a partially resolved tree, is eventually a mean or the unique mean under iid sampling. A separate criterion characterizes persistence under contamination. These tests apply to probability laws of finite second moment. On the full four-point space, no law has a Wasserstein or total variation neighborhood where all means stay at one fixed tree. The population criteria use integrals and cone minima. The exact program takes rational finite samples.

## Run the solver

Use Python 3.11 or later. The solver uses the standard library.

```bash
python3 -B code/solve.py examples/three-cherries.json --unique
python3 -B code/solve.py examples/flat-partition.json --unique
python3 -B code/solve.py examples/dominant-cherry.json --space rooted --certificates
python3 -B code/solve.py examples/distinct-means.json --certificates
python3 -B code/solve.py examples/sharp-quartet.json
python3 -B code/solve.py examples/vanishing-pull.json
python3 -B code/solve.py examples/local-mean.json
```

An input consists of `leaves` (an integer at least 3), `observations`, and optional `space` and `candidate` fields. Each observation has `coordinates` and an optional `weight` defaulting to 1. Coordinates and weights are integers or rational strings such as `"3/5"`. Weights must be nonnegative and have positive total. The loss uses the supplied weights. Resampling uses the normalized weights.

Use lexicographic order on pairs of distinct leaves indexed from zero. For four leaves this gives `01, 02, 03, 12, 13, 23`. The candidate is an array in the same order. The option `--space` overrides the JSON setting.

| Space | Data and calculation |
| --- | --- |
| `star` | Clock data. Test the equidistant star, reporting a descending partition if it loses. With `--unique`, test uniqueness of an optimal star and report a flat partition if one exists. This is the default without a candidate. |
| `rooted` | Clock data. Test the candidate or compute a mean by projecting an ambient optimum. A maximum flow and implication closures decide optimality, uniqueness and iid persistence at a fixed candidate in polynomial time. This is the default with a candidate. |
| `palm` | Four-point data. Enumerate the quartet cones, compute the complete set of means and test the candidate. Without a candidate, test the representative of the first winning cone. The search is exponential and intended for small instances. |

## Read the output

In the rooted and palm modes, `is_mean` tests the candidate. The flags `iid_eventually_mean` and `iid_eventually_unique` ask whether that point has the stated property for all sufficiently long prefixes almost surely. In palm mode `perturbation_sticky` tests uniqueness under every sufficiently small point contamination, with the allowed mass depending on the contaminating tree. The `unique_mean` flag tests global uniqueness irrespective of the candidate.

In palm mode, each entry of `cells` describes the minimizers on a winning cone. Intersect that cone with the constraints that each distance is at most the corresponding entry of `radii`. The union of these intersections is the full mean set. The field `support` indexes the positive-weight rows of the input from zero. The field `point` gives a representative with first coordinate zero. Each `choices` entry selects the possibly smaller sum on a quartet $i<j<k<l$ in lexicographic order. Indices 0, 1 and 2 select $ij+kl$, $ik+jl$ and $il+jk$, respectively. The other sums are equal.

For example, [distinct-means](examples/distinct-means.json) has cone minima $124/3,38,38$. The winning cones have different radius vectors. Their representatives each have strict local growth and neither is eventually a mean almost surely under uniform resampling. In [vanishing-pull](examples/vanishing-pull.json), an atom at the star gives eventual uniqueness despite a zero score. [Local-mean](examples/local-mean.json) has a strict local minimum with loss 28 and global minimum 26.

## Inspect the certificates

With `--certificates`, rooted mode supplies a balanced allocation at an optimum. Palm mode returns an optimum and nonzero dual multipliers for every cone. The multipliers use the gradient of half the loss, with inequalities written as $A x\le b$. Row indices begin at zero. For each quartet take the selected sum $L$, then the other sums $H,K$ in cyclic order. The cone rows are $L-H,H-K,K-H$ with right side zero. Next, for each positive-weight row $i$ and each ordered pair of different coordinates $e,f$ in lexicographic order, use
$$
z_e-z_f-r_i\le y_{i,e}-y_{i,f}.
$$
The rational checker reconstructs the constraints and verifies feasibility, dual signs, complementary slackness and gradient balance. See the [source archive](palomar-source.zip) and its [checksum](palomar-source.sha256).
