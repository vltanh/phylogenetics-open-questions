# Minimum contemporaneous replacements without a species ranking

An endpoint order test recognizes strictly contemporaneous replacement histories on unranked rooted binary trees with one gene per sampled species. The induced clades are invariant across compatible rankings. The finite search returns the minimum and allows a separate optimization over unsampled lineages at zero tip cost. In a history with k useful events, at most k witness tips suffice. The display graph has treewidth at most k + 3 for a positive instance. Monadic second order model checking gives fixed-parameter linear decision time.

Claimed for Maddison’s transfer-only problem on rooted binary trees with a shared set of sampled labels, one gene copy per sampled species and a common chronology within each history. Replacements are contemporaneous. The extension permits arbitrary extra tips at zero cost. The reference algorithm enumerates branch choices. The fixed-parameter bound uses MSO model checking.

[Paper](../../../answers/packages/maddison1997.1-strict-transfer/docs/paper.pdf) · [Proof map](../../../answers/packages/maddison1997.1-strict-transfer/docs/FORMALIZATION.md)
