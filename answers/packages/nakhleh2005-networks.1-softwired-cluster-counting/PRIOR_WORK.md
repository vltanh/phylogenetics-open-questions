# Counting conventions and related work

[Nakhleh and Wang (2005)](https://doi.org/10.1007/11567752_6) ask for the numbers of induced trees and clusters in Section 7. An inheritance profile chooses a parent at each reticulation. The rooted tree is reduced and preserves the taxon labels. Section 2.2 uses edge-induced clusters. For a suppressed tree with no root stem, these are the nonempty proper descendant sets. A convention that includes the root adds the full set.

## Trees

[Linz, St. John and Semple (2013)](https://doi.org/10.1137/12089394X) give a counting reduction on general binary inputs. The proof of Theorem 1.1 uses a switching as a certificate for a proposed tree. Distinct certificates may describe the same tree. The unrestricted upper bound used here counts canonical hierarchies with an existential certificate. [Pons Viver (2026)](https://arxiv.org/abs/2612.19452) gives a counting hardness result for binary tree-child networks. The polynomial tree containment test on that class permits one guess per canonical hierarchy. The additional temporal hypothesis in the [paper](docs/paper.pdf) forces competing parents to be incomparable. Each switching is then distinguishable from its leaf sets.

## Clusters

[Van Iersel, Semple and Steel (2010)](https://doi.org/10.1016/j.ipl.2010.07.027) discuss cluster containment on tree-child inputs in Section 4. [Gambette, Huber and Kelk (2017)](https://doi.org/10.1007/s00285-016-1068-3) count clusters in level-one networks. The temporal normal construction here has bounded reticulation depth and permits unbounded level. The [independent-set reduction](lean/SoftwiredCounting/Reduction.lean) uses the classical counting problem of [Valiant](https://doi.org/10.1137/0208032) and [Vadhan](https://doi.org/10.1137/S0097539797321602).

For a general binary input we allow loss of unlabelled dead ends under switching. Each input of the projected construction can supply several gate ports. Distinct extensions of a visible assignment contribute the same unrestricted lamp outputs when all gates are mixed. The [trace decoder](lean/SoftwiredCounting/Trace.lean) handles all possible ordinary descendant sets below the marker spines. The binary realization in the paper can have tree vertices whose children are both reticulations.
