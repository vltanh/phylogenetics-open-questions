# NJMerge and quartet compatibility

[Molloy and Warnow](https://pmc.ncbi.nlm.nih.gov/articles/PMC6642500/) specify a sibling test and a pairwise compatibility heuristic in the NJMerge section. Their conclusions ask whether an exact check can scale. The reachability argument concerns the pairwise version. A test jointly rooting all constraints that contain the new label has different acceptance semantics.

[Steel](https://doi.org/10.1007/BF02618470) gives the NP-completeness result for arbitrary quartet compatibility. The pair check and a fixed incompatible profile allow the reduction to start with unrestricted instances. The promised next-proposal argument is an adaptive oracle reduction.

[Haws, Hodge and Yoshida](https://arxiv.org/abs/1004.2073) establish realizability of neighbor-joining orders. The reverse construction in the paper gives explicit bit bounds and is combined with the occurrence identifications.

[Bryant and Steel](https://doi.org/10.1006/jagm.2000.1133) study optimal trees from weighted quartets with allowed splits. The exact rule here asks for simultaneous display and admits every split.

[TreeMerge](https://doi.org/10.1093/bioinformatics/btz344) gives an always-successful pairwise merging strategy, NJMerge-2. The profile rule in this package tests each proposed contraction for global compatibility.
