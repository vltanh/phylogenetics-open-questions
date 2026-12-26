# Faster level-two reconstruction from dense triplets

The published level-two construction runs in $O(n^8)$ time. Van Iersel's thesis gives the high-or-low arc search and the specified pair of reticulation leaves needed when one maximal SN-set splits. [Published bounds](../../../answers/packages/vaniersel2009.4-published-reconstruction-scopes/README.md) · [Thesis](https://ir.cwi.nl/pub/17418/17418B.pdf)

The draft shares the work of testing parent position pairs, which gives a worst-case $O(n^5)$ level-two constructor on positive dense input. The same score routine yields a faster theoretical algorithm for Habib and To's simple-network construction question. Lean verifies the switching and scoring identities. The applicability evidence covers synthetic test cases. [Draft](../../../answers/packages/vaniersel2009.4-dense-attachment-pairs/README.md) · [Claim map](../../../answers/packages/vaniersel2009.4-dense-attachment-pairs/CLAIM_MAP.md)
