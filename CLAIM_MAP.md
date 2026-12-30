# Splitting rules and group elimination

[Section 6](docs/paper.pdf) uses $Q_{ij}$ for the weight of a specified root partition. Its formal index is `W.q (i-1) (j-1)` for $i,j>0$. The normalizer $Z_n$ is `scale W (n-2)`. A `Pattern` fixes the two label sets at each fork and can leave a whole block unspecified. The formal `mass`, `joint` and `clade` are the corresponding pattern probability, joint probability with a clade, and clade marginal. These functions use leaf counts. A block indexed by $n$ represents $n+1$ leaves.

The declarations below are in [GroupEliminationChallenge](lean/palomar/GroupElimination/Solution.lean). The [Challenge](lean/palomar/GroupElimination/Challenge.lean) defines the same objects without importing the proof library.

| Mathematical content | Declarations |
| --- | --- |
| Normalized splitting rule and Pascal weights | `normalized_representation`, `pascal_representation` |
| Survivor pattern identities and root tests | `elimination_iff_root`, `pair_contrasts_iff` |
| Pair comparisons restricting the labelled quartet | `pair_contrast_trichotomy` |
| All sizes under pair elimination | `pair_classification` |
| Agreement and group elimination through $N=n+2$, for $n\ge6$ | `pair_prefix_classification`, `pair_prefix_elimination_iff` |
| Positive weights, all tests through seven, nonclassical quartet, failure at eight | `pair_seven_leaf_obstruction` |
| Named examples and all sizes under group elimination | `model_examples`, `classification` |
| Quartet equation and uniqueness using arbitrary group sizes | `quartet_equation`, `determined_by_four`, `four_tests_trichotomy` |
| Obstruction for arbitrary group sizes | `seven_leaf_obstruction` |
| Mixtures restricted to the classical splitting models | `mixture_classification` |

The proof of the pair classification uses [PairProbe](lean/GroupElimination/PairProbe.lean), [PairFinite](lean/GroupElimination/PairFinite.lean) and [PairClassification](lean/GroupElimination/PairClassification.lean). The contrast at a survivor split compares the split with the singleton split by cross multiplication, so a vanishing split probability causes no division. Real polynomial identities exclude the exceptional cubic. [ThresholdLaw](lean/GroupElimination/ThresholdLaw.lean) and [ThresholdTable](lean/GroupElimination/ThresholdTable.lean) realize the exceptional initial moments by a positive splitting table.

The [labelled proof guide](https://github.com/vltanh/phylogenetics-open-questions/blob/main/answers/packages/aldous1996.2-two-comb-counterexample/CLAIM_MAP.md) describes the probability space, the bridge from root splits to conditional laws, the classification for a common child law, and the mixture result of Section 8. The splitting library by itself concerns the recursion for prescribed patterns. The modular certificate in the text and the interpretation of the constructions in continuum trees are outside the formal claims.
