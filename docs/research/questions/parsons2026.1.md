# ASTRAL-Pro with correct rooting and tagging

[Parsons, Liu, Dua, Markin and Molloy, Conjecture 1](https://www.biorxiv.org/content/10.64898/2026.01.20.700722v2) ask whether exact maximization recovers the species tree under DLCoal when the gene trees have their true roots and correct tags. For the per-locus score, accepted choices on the same species set with the same anchor LCA count once per family.

## Why correct tags can remove the signal

Consider $((A,B),(C,D))$ with cherries $A,C$ and singletons $B,D$. A mother copy of an unchosen sister can force a duplication tag at a fork tested by the selected copies. Duplications in the two cherries interact. On quartets of representatives this favors grouping $AC\mid BD$. If the cherry stems have length $t$, the pendant edges within cherries have length $t^3$ and each root branch has length $2t^3$, the wrong tree wins almost surely for sufficiently many independent families. The tree is fixed before taking the sample limit. All branches can have the same population size.

## Recovery

At fixed rates and number of species, a sufficiently short tree of height $H$ is recovered if every unrooted internal edge has duration at least $CH^2$. A single duplication cannot produce an adverse term of first order. Along the example, the winner changes exactly once as the common root branch length increases through $(0,t]$. Combining choices by anchor gives a lower critical length than counting every accepted choice. These results concern the objective with supplied roots and tags. The behavior of the rooting heuristic at common population size remains open.

[Hexagon preprint](https://hexagonmath.org/abs/2612.12525v1) · [Preprint source and Lean proofs](https://hexagonmath.org/src/2612.12525v1) · [Paper](../../../answers/packages/parsons2026.1-full-astral-inconsistency/docs/paper.pdf) · [Source and checks](../../../answers/packages/parsons2026.1-full-astral-inconsistency/README.md) · [Prior work](../../../answers/packages/parsons2026.1-full-astral-inconsistency/SOURCE_AUDIT.md) · [Lean statements](../../../answers/packages/parsons2026.1-full-astral-inconsistency/CLAIM_MAP.md)

## Standalone Lean project

The [Comparator configuration](https://github.com/vltanh/phylogenetics-open-questions/blob/1b28ee626e0efdc051f0d2a0beaa891ded322bf7/lean/palomar/LocusQuartets/comparator.json) is pinned to the checked standalone commit. The project path is `lean`. The Challenge, Solution and formalization metadata are beside the configuration.
