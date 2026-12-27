# Source and proof scope

Valdez-Cabrera and Willis conjecture almost-sure geodesic uniqueness in Discussion, p. 27, and describe absolutely continuous sampling with full support on the whole Towering space. Definitions 5 through 9 give legal pruning and Euclidean merging of edge lengths, and Definitions 10 and 11 specify the quotient and its distance. Theorems 2 through 4 concern shortest routes and representatives for prescribed level changes. [Valdez-Cabrera and Willis](https://doi.org/10.1016/j.aam.2026.103091)

The construction changes one split of the retained tree by an NNI. Each of the two central edges of an upper lift restricts to the internal split in the corresponding lower tree. The pendant coordinate and grouped Euclidean norm give a sharp product bound for all chains that retain the original labels. The strict pendant threshold gives a separate lower bound for chains that remove any retained label. Distinct sprout directions differ at positive pendant lengths, which gives distinct quotient paths.

The reference measure is the pushforward of the sum of orthant Lebesgue measures over all leaf-set levels. The open set lies in the product of adjacent levels, and positive densities on those levels give the claimed positive probability. Almost-sure uniqueness for distributions concentrated on the full leaf-set level remains open. Geodesics within a single BHV level with the intrinsic BHV metric are unique. [Billera, Holmes and Vogtmann](https://doi.org/10.1006/aama.2001.0759)

The exact executable checks split compatibility, grouped lengths, pendant threshold, segment speeds and inequivalent rational sprout directions. Lean verifies the local inequalities and length identities. The manuscript proves the quotient and measure statements.
