# Statement and proof correspondence

Lean proves the exact split and feasibility criteria, recursive identification up to child swaps, placement and error inequalities, clipped JC69 inversion and simultaneous error control from marginal concentration bounds. The manuscript supplies the additive path geometry, centroid and sparse algorithms, cost analysis, likelihood interpretation and application of Hoeffding's inequality. The Python implementation is tested separately.

| Paper | Library | Declaration |
|---|---|---|
| Lemma 1 | [Criteria](../lean/FragmentRefinement/Criteria.lean) | `characterize_root_split` |
| Theorem 2 | [Color](../lean/FragmentRefinement/Color.lean) | `threshold_coloring` |
| Theorem 1 | [Color](../lean/FragmentRefinement/Color.lean) | `unique_root_split` |
| Theorem 2 | [Feasible](../lean/FragmentRefinement/Feasible.lean) | `feasible_iff` |
| Section 2 | [Examples](../lean/FragmentRefinement/Examples.lean) | `anchor_geometry` |
| Section 3 | [Examples](../lean/FragmentRefinement/Examples.lean) | `shallow_anchor_recovers` |
| Section 3 | [Examples](../lean/FragmentRefinement/Examples.lean) | `deeper_anchor_ambiguous` |
| Theorem 1 | [Recursive](../lean/FragmentRefinement/Recursive.lean) | `recursive_uniqueness` |
| Theorem 4 | [Noise](../lean/FragmentRefinement/Noise.lean) | `jc_distance_error` |
| Theorem 4 | [Noise](../lean/FragmentRefinement/Noise.lean) | `level_comparison` |
| Theorem 4 | [Noise](../lean/FragmentRefinement/Noise.lean) | `jc_uniform_tail` |
| Theorem 4 | [Placement](../lean/FragmentRefinement/Placement.lean) | `anchor_error` |
| Theorem 4 | [Placement](../lean/FragmentRefinement/Placement.lean) | `pair_error` |
| Theorem 4 | [Placement](../lean/FragmentRefinement/Placement.lean) | `probe_error` |
| Theorem 4 | [Placement](../lean/FragmentRefinement/Placement.lean) | `centroid_choice` |

## Exact recovery

`Tree` projects realizations to children. `Restriction` proves restriction to a nonempty subset, retiming with fixed observations, and joining disjoint realizations. `Criteria` proves the split characterization. `Unique` analyzes the component count and `Color` supplies the required coloring. `Recursive` shows that all realizing trees agree up to child exchanges exactly when the splits are forced recursively. The root criterion requires at least two leaves. The leaf case in the recursion accepts the sole possible shape.

`Feasible` applies to arbitrary partial depth matrices. `Clear` bounds the parent by every fixed depth and `BelowTips` bounds observed ancestor depths strictly by both tips. `ConsistentColors` gives the threshold formulation in Theorem 2. A shallowest isolated tip supplies an early split when no observed minimum lies below all tips. The manuscript gives the cycle formulation, the disjoint-set construction and the work and storage bounds.

## Sampling

`Placement` uses the path residuals derived in Section 2 and their separation on the correct search path. `Noise` bounds the clipped inverse and propagates per-pair mismatch tails to simultaneous control. For error tolerance $\varepsilon$, apply `level_comparison` with its parameter set to $\varepsilon/2$ to allow errors up to $2\varepsilon$. The adaptive path induction, the marginal Hoeffding premise, and equality in law for each fixed mask are justified in Section 5.

## Related work

The [source question](https://doi.org/10.1093/sysbio/syaa058) concerns the cost of refining a placement tree. [APPLES](https://doi.org/10.1093/sysbio/syz063) treats individual query placement. [Huber and Popescu](https://arxiv.org/abs/1208.5594) consider equidistant lassos and [Kettleborough et al.](https://doi.org/10.1093/molbev/msv027) develop a reconstruction heuristic. [Dovgoshey and Petrov](https://arxiv.org/abs/1110.6802) study numerical pseudoultrametric completion. The repeated maximum test permits a triangle of equal levels that is impossible for binary resolution. The [maximum likelihood consistency theorem](https://doi.org/10.1093/sysbio/syv089) assumes growing pair coverage. The present model allows pairs with no overlapping sites.
