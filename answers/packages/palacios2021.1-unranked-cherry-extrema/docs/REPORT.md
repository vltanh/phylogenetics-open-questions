# Source and theorem correspondence

Palacios, Bhaskar, Disanto and Rosenberg define compatible unranked, unlabeled shapes by disjoint fringes of the prescribed counts and a refinement condition. Proposition 7 counts the compatible shapes of each cherry. If the two weights differ, the sizes determine which root subtree serves which tip. If the weights agree, root-child exchange makes the choice an unordered pair with repetition. Proposition 8 gives the corresponding accounting for the overlap at a split in a binary perfect phylogeny. Section 5 asks which cherries maximize the count in this tree space. [Palacios et al., Definition 6, Propositions 7 and 8 and Section 5](https://doi.org/10.1007/s00285-022-01748-w)

On a fully binary skeleton, collapsing the disjoint witnessing fringes yields the prescribed shape. The Lean definition `realizations` expresses this by substituting a compatible shape at each weighted tip and removing duplicate joined shapes. The manuscript proves the connection to the source's refinement relation.

| Result | Lean declaration |
| --- | --- |
| Published fixed-cherry count | `CherryExtrema.source_cherry` |
| Maximum and all cherry ties | `CherryExtrema.cherry_extremum` |
| Sharp shifted product inequality | `CherryExtrema.graft_inequality` |
| Maximum and all weights on a fixed binary skeleton | `CherryExtrema.skeleton_extremum` |
| Attainment at each sample size on the same unweighted skeleton | `CherryExtrema.attained` |

The Lean proof of the shifted product inequality plants a nontrivial shape at a deepest leaf. Each grafted branch is strictly taller than its sibling along the graft path. Following uniquely tallest children until the prescribed size recovers the planted subtree, and replacing it by a leaf recovers the original shape. The strictness witnesses either tie for greatest child height before that size or contain no fringe of the required size. The manuscript describes recovery by the equivalent deepest selected-size fringe.

The weighted-skeleton proof uses the product bound at each fork. When one side has no excess, joining its single fixed realization to the other side preserves the other side's count. Two singleton excesses are the remaining equality case. The attainment construction places all excess at a single tip.

The standalone Solution proves every declaration listed above. The definition bridge to the perfect-phylogeny refinement relation is in the manuscript.
