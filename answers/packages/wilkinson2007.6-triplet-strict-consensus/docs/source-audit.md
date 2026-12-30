# Source conventions and scope

[Wilkinson, Cotton, Lapointe and Pisani (2007)](https://doi.org/10.1080/10635150701245370), Appendix p. 337, ask whether triplet fit and its strict-consensus version satisfy co-Pareto and sub-Pareto on triplets. The [page text](https://paperity.org/p/93529611/alarm-bells-for-the-molecular-clock-no-support-for-ho-et-al-s-model-of-time-dependent) appears at the head of the adjacent article in the indexed scan. In the consensus setting each occurrence of an input contributes one vote for each rooted triple it displays.

A co-Pareto method excludes every triple absent from the inputs. A sub-Pareto method excludes a triple contradicted by all inputs. The conditions coincide for the binary inputs here. The voters need not agree on a particular alternative. The starred output is given by intersecting the maximizing **cluster** families. A single tied violating optimum need not produce a starred violation.

[When triplet fit reverses a unanimous resolution](https://github.com/vltanh/phylogenetics-open-questions/tree/main/answers/packages/wilkinson2007.3-triplet-pareto) gives a strict violation on five taxa with four voters and studies the stronger requirement of unanimous contrary votes. The three-voter bound here isolates a different threshold. The [quartet result of Lafond and Scornavacca](https://doi.org/10.4230/LIPIcs.CPM.2017.28) concerns unrooted trees. No quartet optimality hypothesis enters the rooted proof.

The examples answer a deterministic question about a finite voting rule. They give no probability of these profiles in biological data. The proofs assume complete input trees on the same labels.

## Unrooted comparison

[Figure 2 in the quartet paper](https://d-nb.info/1365715159/34#page=17) gives a profile with unanimous `ab|cd`. Its maximum score of 180 is attained by nine binary trees. Each has the split `acef|bdgh`, which forces `ac|bd`. The best binary score without that split is 176. The Pareto counterexample and its strict-consensus consequence therefore hold despite the tie.

Run `python3 checks/quartets.py` from the package directory. Attaching leaf `h` at the root of a binary tree on the remaining labels enumerates every unrooted binary topology uniquely. Refinement preserves every displayed quartet and cannot reduce the score. Hence every unresolved optimum contracts a binary optimum. The check scores each such contraction and tests for the common split at equality. This finite enumeration concerns the literature entry for quartet fit. The Lean statements in this package concern rooted triplet fit.
