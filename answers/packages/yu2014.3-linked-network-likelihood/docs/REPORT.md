# Reproducible checks

Run `python -B checks/verify.py` from the package root. The [tests](../checks/verify.py) use Python integers and fractions. Only the numerical display in the [example](../code/example.py) converts to floating point.

## Independent evaluations

- A labeled implementation proposes every ordered token pair, breakpoint, letter and dummy. Its induced transitions to compatible states agree exactly with [the evaluator](../code/linked.py) on all partitions and pending masks of the fixture with tokens from sites $0,1,0,2$. It checks both a common ancestral place and restricted population tags.
- For two chromosomes and two sites, the conditional probability of a specified ordered pair at one site is $(1+c e^{-2\mu T})/16$ with $c=3$ for equal letters and $c=-1$ otherwise. The resulting joint formula is $(1+(c+d)M+cdJ)/256$ using the [paper](paper.pdf) notation. At gap rate $1$ and refresh rate $1/2$, exact record elimination agrees with this formula on every nucleotide assignment and sums to one. Other rates check the equality patterns and monotonicity on constant alignments.
- At refresh rate $1/2$ the one-site probability of `AAA` across three chromosomes is $15/128$. For rows `A?A` and `A?A` with successive gap rates $1/4$ and $3/4$ the constant pattern has probability $229/8704$. Observing `C` at the middle site of the first row multiplies it by $1/4$.
- Direct rational Poisson sums and proposal iteration check the integer denominator arithmetic on finite edges and at the root. Alternating-series bounds for $e^{-1/4}$ check a separate one-site calculation on a species tree.
- The grid tests cover corner interpolation, varying inheritance and simultaneous variation in positive times and refresh. They check cell widths against the common mesh bound and an independent set of point evaluations against the grid upper bound.

## Topology comparison

The [example](../code/example.py) uses the rows `AA` and `AC`. Sample vertices $0,1$ reach $2,3$ after time $1/5$. Vertex $2$ has instantaneous routes to $3$ or $4$, each at time $1/2$ below root $5$. The refresh rate is $1/2$. The single-parent hypotheses use $3$ or $4$ exclusively. The pulse uses equal probabilities.

| Gap rate | Parent 3 | Parent 4 | Pulse | Absolute truncation bound |
| --- | --- | --- | --- | --- |
| $0$ | 0.004485979324 | 0.004882766953 | 0.004684373138 | $2.15\cdot10^{-29}$ |
| $4$ | 0.005074041960 | 0.005113108587 | 0.005134855567 | $1.57\cdot10^{-11}$ |

Entries are rounded finite-edge scores at horizon $65$ with exact ancestral elimination. Bounds apply before display rounding. Zero crossover gives the parental average exactly. At rate four, a split before the pulse allows the sites to choose different parents. Exact endpoint comparisons check the equivalence of deterministic parental choices with the corresponding single-parent networks.

At gap rate four a continuous box for each hypothesis allows each positive duration, the refresh rate, the gap rate and any interior inheritance probability to increase independently by $10^{-10}$. The left corners use the finite score with horizons $65,1400$. The pulse corner's lower bound exceeds both single-parent box upper bounds, and its deficit bound over their union with the pulse box is less than $7.3\cdot10^{-8}$. These narrow boxes illustrate numerical certification for synthetic data. They give no comparison with arbitrary tree lengths outside those intervals.

## Implementation scope

The evaluator represents each chromosome by the mask of all its descendant tokens. Only observation obligations are removed when a refresh succeeds. At a site with pending tokens, incompatible demands on the same refresh contribute zero. A consistent demand gets weight $1/4$, and an empty demand accepts every letter. Fully resolved successful records have value one. This aggregation preserves probability mass for the fixed observation without enumerating rejected letters or carrying their histories.

These executable comparisons supplement the [Lean results](FORMALIZATION.md). The Python implementation and resource costs are outside the formal proof.
