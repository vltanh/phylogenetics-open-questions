# Compatible split scores between Buneman's index and ball clusters

A draft constructs compatible asymmetric split scores on symmetric dissimilarities. The fixed points are the four-point dissimilarities at the symmetric endpoint and the ultrametrics at the ball endpoint. In the interior they are precisely the ultrametrics with all positive distances equal. A strict quartet metric exhibits a split only in the interior. Sorting by ordered anchors gives an $O(n^3\log n)$ algorithm.

[Question](../../../questions/buneman1971.1.json) · [Buneman, p. 394](https://homepages.inf.ed.ac.uk/opb/homepagefiles/phylogeny-scans/manuscripts.pdf#page=8) · [Source comparison](docs/sources.md) · [Manuscript](docs/paper.pdf) · [TeX](docs/paper.tex)

## A split confined to intermediate parameters

For the strict metric of Proposition 5 the endpoints have different internal splits. The remaining split occurs exactly for $1/4<t<1/3$ under the local rule. Its margin is greatest at $t=2/7$. The example shows what the intermediate setting can select. Using that selection on observed data calls for an external objective.

## Reproduction

Run `python3 -B checks/verify.py` to compare prefix sorting, staged insertion and exhaustive scores with rational arithmetic. The checker uses integer masks. The asymptotic bound in Theorem 7 uses persistent trees and integer names for equal subtrees.

From `lean/` run `lake build` followed by `lake env lean scripts/Audit.lean`. The audit checks the solution separately from the statement templates. The [comparator](lean/palomar/SidedSplits/comparator.json) lists the public theorems. The [standalone archive](palomar-source.zip) includes these sources, the manuscript and the independent checks. Run `python3 checks/package.py --check` from the package root to check the archive and its [checksum](palomar-source.zip.sha256).

## Proof map

Lean proves support compatibility, continuity, additive output in the compatible cut representation, the endpoint and intermediate fixed point tests, the quartet switch, stability, the restriction and table identities, and the sorted prefix and record-count criteria. The interpretation as a tree, representation of subset names, operation counts and comparison with the literature are arguments in the paper.

[Definitions](lean/SidedSplits/Core.lean) · [Gaps between levels](lean/SidedSplits/Layers.lean) · [Oriented sums](lean/SidedSplits/Distance.lean) · [Three-label bounds](lean/SidedSplits/Triple.lean) · [Cut representation](lean/SidedSplits/Cuts.lean) · [Four-point inequality](lean/SidedSplits/Tree.lean)

The public names below belong to `SidedSplitsChallenge`.

| Theorem | Implementation | Manuscript |
| :--- | :--- | :--- |
| `global_gap_compatibility` | [Orientation](lean/SidedSplits/Orientation.lean) | Section 2, global gap version |
| `positive_compatible` | [Orientation](lean/SidedSplits/Orientation.lean) | Theorem 1, support and endpoint scores |
| `symmetric_score` | [Orientation](lean/SidedSplits/Orientation.lean) | Theorem 1, support and endpoint scores |
| `one_sided_score` | [Orientation](lean/SidedSplits/Orientation.lean) | Theorem 1, support and endpoint scores |
| `positive_parameters` | [Orientation](lean/SidedSplits/Orientation.lean) | Section 2, positive intervals |
| `compatible_reconstruction` | [Fixed](lean/SidedSplits/Fixed.lean) | Theorem 2, compatible cut representation |
| `intermediate` | [Fixed](lean/SidedSplits/Fixed.lean) | Theorem 4, local fixed point criterion |
| `reconstruction_continuous` | [Continuity](lean/SidedSplits/Continuity.lean) | Theorem 2 and Section 2, finite extrema |
| `gapReconstruction_continuous` | [Continuity](lean/SidedSplits/Continuity.lean) | Theorem 2 and Section 2, finite extrema |
| `symmetric_endpoint` | [Endpoints](lean/SidedSplits/Endpoints.lean) | Theorem 2, fixed points of the endpoint maps |
| `ultrametric_endpoint` | [Endpoints](lean/SidedSplits/Endpoints.lean) | Theorem 2, fixed points of the endpoint maps |
| `global_gap_endpoints` | [Endpoints](lean/SidedSplits/Endpoints.lean) | Section 2, global gap endpoint characterization |
| `weighted_star_example` | [Examples](lean/SidedSplits/Examples.lean) | Proposition 3, star and equilateral examples |
| `overlapping_sides_example` | [Examples](lean/SidedSplits/Examples.lean) | Proposition 3, star and equilateral examples |
| `score_stable` | [Tables](lean/SidedSplits/Tables.lean) | Section 2, perturbation bound |
| `gapWeight_stable` | [Tables](lean/SidedSplits/Tables.lean) | Section 2, global gap stability |
| `positive_restricts` | [Tables](lean/SidedSplits/Tables.lean) | Theorem 6, staged insertion |
| `gapWeight_restrict` | [Tables](lean/SidedSplits/Tables.lean) | Theorem 6, staged insertion |
| `separated_score` | [Tables](lean/SidedSplits/Tables.lean) | Theorem 6, staged insertion |
| `table_updates` | [Tables](lean/SidedSplits/Tables.lean) | Theorem 6, staged insertion |
| `prefix_iff` | [Sorted](lean/SidedSplits/Sorted.lean) | Theorem 7, prefix scores and record counts |
| `gap_test` | [Sorted](lean/SidedSplits/Sorted.lean) | Theorem 7, prefix scores and record counts |
| `gap_score` | [Sorted](lean/SidedSplits/Sorted.lean) | Theorem 7, prefix scores and record counts |
| `unanimous` | [Sorted](lean/SidedSplits/Sorted.lean) | Theorem 7, prefix scores and record counts |
| `sample_metric` | [Switch](lean/SidedSplits/Switch.lean) | Proposition 5, strict quartet and parameter interval |
| `swing` | [Switch](lean/SidedSplits/Switch.lean) | Proposition 5, strict quartet and parameter interval |
| `ends_differ` | [Switch](lean/SidedSplits/Switch.lean) | Proposition 5, strict quartet and parameter interval |
| `interior_support` | [Switch](lean/SidedSplits/Switch.lean) | Proposition 5, strict quartet and parameter interval |
