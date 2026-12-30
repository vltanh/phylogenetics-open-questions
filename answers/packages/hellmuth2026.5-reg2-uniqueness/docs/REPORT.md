# Scope and sources

[Hellmuth, Lindeberg and Moulton, Definition 7.1 and Section 8](https://arxiv.org/pdf/2606.16963v1) retain ancestor comparisons of defined doubleton LCAs sharing one leaf. The question on page 15 asks when these observations and the labelled leaf set determine the 2-regularization. Their Definition 4.2 and Theorem 4.5 relate regularization to the Hasse DAG of clusters of singleton and defined pair LCAs. The singleton vertices carry their leaf labels. See their [paper on regularization](https://arxiv.org/abs/2605.21725) for related constructions.

Proposition 7.6 reconstructs the full relation under a promise that all pairs are defined. In the [present problem](paper.pdf) the alternatives include DAGs with undefined LCAs. With two leaves a cherry and isolated leaves have the same empty sparse relation. The class of alternatives matters even if the original DAG has every pair defined.

[Lindeberg and coauthors](https://doi.org/10.1016/j.tcs.2026.116114) give canonical realization and closure of required LCA comparisons in Theorems 31 and 44. Lemma 43 uses competing minimal common ancestors for a missing pair. The [realization proof](../lean/Regularization/Realization.lean) uses duplicate vertices with identical two-leaf sets to implement that construction for any closed table. Their Theorem 53 concerns prescribed incomparabilities of defined LCAs. An omitted comparison in the exact sparse projection permits an undefined pair or a reverse strict comparison.

## Independent checks

The [test program](../checks/verify.py) groups closed tables on small label sets by exact sparse relation. Within each group it compares the set of supports to all subsets of the optional pairs. It checks the intersection and union of row memberships against the reported required and possible leaves, and distinguishes unique cluster families from ambiguous ones. For explicit realizing DAGs it extracts LCAs from descendant sets, compares the full relation including singleton labels and tests the Hasse edges of the regularization.

Malformed input tests enforce the label and pair conventions. The consistency test covers every sparse input on three leaves. Independent random DAGs exercise rooted witnesses and undefined LCAs. The [formalization guide](FORMALIZATION.md) separates these checks from the general results in Lean.
