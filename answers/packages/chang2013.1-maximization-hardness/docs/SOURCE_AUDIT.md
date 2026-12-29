# Sources and model

[Chang, Górecki and Eulenstein (2013)](https://doi.org/10.1142/S0219720013420055) pose the maximization conjecture in Section 5, p. 1342005-13. The [paper](paper.pdf) addresses optimal scores and recovery of species trees. Their counting variant is a separate problem.

## Cost conventions

* Section 2, pp. 1342005-4 to 1342005-6, defines rooted binary species trees on the taxon union and permits repeated labels in gene trees. A fork duplicates if its least common ancestor image equals a child's image. Deep coalescence sums distances in edges between the two child images. Loss adds twice the duplication count and subtracts twice the number of gene forks. The duplication-loss cost adds duplication to loss.
* The RF distance in Section 2 compares single-copy trees on the same leaf set by the unnormalized symmetric difference of their cluster sets. Section 3.2, p. 1342005-8, describes the maximization variant. On a common leaf set the sum reduces to an internal cluster price problem. The sparse recurrence solves it in polynomial time.
* Section 3.3, p. 1342005-9, applies the minus method to incomplete genes, including RF. Intersecting clusters with the retained taxa and discarding empty and duplicate sets gives the restricted tree. [Bansal et al.](https://doi.org/10.1186/1748-7188-5-18) describe the rooted RF supertree convention. Restriction preserves the duplication test for triplets. It can shorten paths, so the unpruned loss and coalescence reductions use the full species tree.
* [Bonizzoni, Della Vedova and Dondi](https://doi.org/10.1016/j.tcs.2005.05.016) and [Górecki and Eulenstein](https://doi.org/10.1186/1471-2105-13-S10-S14) give related LCA duplication models. [Than and Rosenberg](https://doi.org/10.1109/TCBB.2012.133) study extremal deep coalescence with one fixed tree. The profile reductions compare multiple complete gene trees to a single candidate.

## Complexity premises

| Source | Role |
| --- | --- |
| [Byrka, Gawrychowski, Huber and Kelk](https://arxiv.org/pdf/0710.3258), Theorem 1 and Observation 1 with its appendix | MaxRTC approximation and APX-hardness. The arc observations have the form $ux\mid v$. One common label occurs in every source cherry, including the construction for a fixed rooted caterpillar shape. Displayed arcs order the branching points on the path to the common label. |
| [Byrka, Guillemot and Jansson](https://dflund.se/~jj/Publications/MaxRTC6_DAM_2010.pdf), Section 2 and Theorem 5 | NP-hardness on minimally dense profiles and the separate dense approximation regime. The complementary block on each triple determines its omitted resolution. |
| [Garey, Johnson and Stockmeyer](https://doi.org/10.1016/0304-3975(76)90059-1) | Simple Max Cut gives the source decision problem for unpruned pairs and complete duplication. |
| [Feige, Lovász and Tetali](https://tetali.math.gatech.edu/PUBLIS/mssc_final.pdf), Theorem 14 | Minimum sum vertex cover is NP-hard. Each edge contributes its earlier endpoint position with indices starting at one. The guard construction uses a threshold equivalence. Its large constant terms preclude inferring an approximation gap from the score identity alone. |

The [formalization map](FORMALIZATION.md) identifies the formal reductions and arithmetic bounds. The original hardness results and machine-level running time claims are outside the Lean library.
