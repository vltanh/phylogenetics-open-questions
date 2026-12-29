# Uniform priors on network topologies and branch lengths

The two notions of a uniform prior in the source, catalogue question vaniersel2026-metropolishastings.3, correspond to different sampling experiments. To give a finite collection of topologies equal prior probabilities, draw a topology uniformly and then draw its lengths from a normalized conditional law. To give equal density per unit of distinct metric space, first specify a reference measure on branch lengths and a convention for ties. The topology masses are then proportional to the reference mass of one representative per orbit. [Draft paper](paper.pdf) · [TeX source](paper.tex) · [Original question in §4.1](https://arxiv.org/abs/2608.12430)

If a topology has automorphism group of order *g* and the named parameter chart has mass *V*, the distinct mass is *V/g* for an almost-surely free action. For the two-taxon, two-reticulation example in the source, the symmetric topology gets probability **1/18 under a topology-uniform prior and 1/35 under a uniform distinct-volume prior**, with equal chart masses and generic continuous lengths. With two equiprobable lengths per edge the latter probability becomes 9/281. The original paper already identifies the generic volume factor.

With atoms or deterministic length ties, the distinct mass is the average, over automorphisms, of the reference mass of the fixed parameter vectors. The draft derives the corresponding densities on fully labelled copies for Metropolis–Hastings targets, an exact fixed-point rejection sampler, and a sharp network-specific expansion. For iid lengths, *c* denotes the probability that two independent lengths agree. With unit chart mass, the formula is

$$gZ = 1+t c^3+u c^4+R,\qquad 0\le R\le(g-1-t-u)c^5.$$

Here *t* counts pairs of internal vertices with identical parents and children, and *u* counts pairs of such pairs joined by all four arcs of a directed $K_{2,2}$. Each of the cubic, quartic and fifth-order terms is attained by an explicit binary network. A figure in the paper shows all three examples. The comparison assumes that distinct topologies are separate parameter strata. Cross-topology identifications obtained by contracting edges require a new quotient specification.

## Verify

The Lake project pins Lean and Mathlib to v4.37.0-rc1. From this directory run the following commands. The short checker uses the Python standard library. The larger census uses NetworkX and the network generator of the adjacent package [vaniersel2026-metropolishastings.1-network-symmetry-counting](../vaniersel2026-metropolishastings.1-network-symmetry-counting).

```sh
lake exe cache get
lake build
python verify.py
uv run --no-project --with networkx==3.6.1 python census.py
pdflatex -halt-on-error paper.tex
pdflatex -halt-on-error paper.tex
```

The [prior routines](priors.py) evaluate exact fixed-set probabilities for iid lengths with a discrete and an atomless component, compute quotient masses, and implement the rejection sampler with a user-supplied chart proposal. [Exact finite checks](verify.py) compare exhaustive metric orbits, selector and rejection masses, and fully labelled lifts with rational arithmetic. The [independent census](census.py) tests all 6,396 topologically numbered networks through ten vertices. Over these numbered networks, their nonidentity automorphisms include 116 cubic, 11 quartic and two quintic cases. The census also tests 200 seeded networks and larger examples.

## Formal scope

All declarations below are in the `LengthPriors` namespace.

| Result | File and principal declaration |
| --- | --- |
| Selector integral, weighted Burnside formula and pushforward for invariant measures, including atoms | [QuotientMeasure.lean](QuotientMeasure.lean), `integrate_selector`, `burnside_measure`, `push_selector` |
| Per-copy density proportional to stabilizer size recovers one selector integral across fully labelled copies | [QuotientMeasure.lean](QuotientMeasure.lean), `labelled_copy_lift` |
| Almost-sure injectivity of unrestricted absolutely continuous lengths, generic freeness for faithful coordinate actions, and quotient mass | [LengthPriors.lean](LengthPriors.lean), `ae_injective_lengths`, `continuous_chart_volume` |
| Cardinality of the fixed assignments of an arc permutation and the actual finite-grid orbit count | [LengthPriors.lean](LengthPriors.lean), `grid_fixed_card`; [GridOrbits.lean](GridOrbits.lean), `grid_orbit_formula` |
| No nonidentity below defect three; equality holds precisely when one pair is transposed | [GridDefect.lean](GridDefect.lean), `cubic_lower`, `cubic_only_pair`, `pair_is_cubic` |
| Defect four is equivalent to the oriented rectangle on two transposed pairs, and the full incoming and outgoing neighborhoods coincide within each pair | [QuarticDefect.lean](QuarticDefect.lean), `quartic_iff_rectangle`, `quartic_directed_twins` |
| Even support for a finite 2-group action, and moment bounds for arbitrary summable atom masses | [EvenSupport.lean](EvenSupport.lean), `support_six_eight_or_ten`; [AtomicBounds.lean](AtomicBounds.lean), `atomic_cycle_bound_ten` |
| Complete mixed-law cycle sum with the two coefficients grouped by support size and nonnegative fifth-order remainder | [CycleExpansion.lean](CycleExpansion.lean), `mixed_cycle_expansion` |

The measure theorem takes a measurable selector as input. The paper constructs one for the specified standard Borel charts. The graph theorems assume simple directed arcs with a topological rank and degree three at every moved vertex. The expansion takes a faithful finite 2-group action; Batle supplies the 2-group result for the source's binary networks. The paper identifies the coefficients counted by support with the unlabelled vertex configurations. It also derives iid fixed-set probabilities from independence, treats posterior and proposal conventions, and verifies the sharp examples. The exact orbit census checks these identifications independently.
